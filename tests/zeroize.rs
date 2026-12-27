//! Key constructors wipe the borrowed secret input in place, and a signing key wipes its secret
//! seeds and its signature buffers before it frees their memory.
//!
//! The test runs under an allocator that hands out zeroed blocks and, while the test thread
//! watches, inspects byte buffers it frees. Stack copies are out of a test's reach; review covers
//! them.
#![cfg(feature = "sign")]
use std::alloc::{GlobalAlloc, Layout, System};
use std::cell::Cell;
use std::hint::black_box;
use zpq_blake2_160::{KeyMode, SigningKey, SIGNATURE_BYTES};

/// The secret, its two halves and the derived seeds of the regular `vectors/kat.json` case whose
/// secret counts up from zero.
const SECRET: [u8; 40] = counting(0x00);
const K1: [u8; 20] = counting(0x00);
const K2: [u8; 20] = counting(0x14);
const PK_SEED: [u8; 20] = counting(0x28);
const SK_SEED: [u8; 20] =
    *b"\x13\xe8\xb1\xb5\xc1\x16\x67\x05\x60\x3e\x06\x4c\xbb\x49\x32\x0c\x65\xde\x30\x2d";
const SK_PRF: [u8; 20] =
    *b"\xe3\x65\x96\x10\x52\x7b\x0f\xb9\xf6\x98\xa4\x66\x19\xc0\xda\xc0\x07\x2c\x08\x6c";
const SECRETS: [[u8; 20]; 4] = [K1, K2, SK_SEED, SK_PRF];

/// The same for Bonsai Lite: the halves of the 36-byte secret that counts up from zero, then
/// the two seeds each mode derives from it, regular first.
#[cfg(feature = "lite")]
const LITE_SECRETS: [[u8; 18]; 6] = [
    counting(0x00),
    counting(0x12),
    *b"\x60\x51\x40\xe7\x51\xcc\xbd\xb9\x5a\x71\xe0\xb8\x4b\xf2\x0f\x13\x30\x64",
    *b"\x02\x3d\xdd\xcd\x1e\x08\x36\x08\x4a\x9e\x96\x45\xaa\x62\xeb\x52\xba\xd0",
    *b"\x30\x2b\x38\x99\x2a\xd5\x3c\xc7\x81\xdd\x0b\xf1\x55\xc6\xd6\x93\x43\x74",
    *b"\x0e\x18\x74\x35\x52\x59\x21\x08\x0e\x6d\x25\x9e\x42\xf6\x84\x6f\x36\xec",
];

const fn counting<const L: usize>(start: u8) -> [u8; L] {
    let mut bytes = [0; L];
    let mut i = 0;
    while i < L {
        bytes[i] = start + i as u8;
        i += 1;
    }
    bytes
}

thread_local! {
    static WATCHING: Cell<bool> = const { Cell::new(false) };
    static FREED: Cell<[usize; 4]> = const { Cell::new([0; 4]) };
}

struct Watch;

// SAFETY: every call goes to the system allocator with the same arguments.
unsafe impl GlobalAlloc for Watch {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        // Zeroed blocks keep every byte initialized, so `dealloc` may read the whole block.
        unsafe { System.alloc_zeroed(layout) }
    }

    unsafe fn dealloc(&self, ptr: *mut u8, layout: Layout) {
        if layout.align() == 1 && WATCHING.try_with(Cell::get).unwrap_or(false) {
            // SAFETY: the watched signer's byte-aligned allocations contain only bytes
            // or arrays of bytes. Unused capacity starts zeroed. The outer tree vectors
            // contain pointers and are excluded by the alignment check.
            let block = unsafe { std::slice::from_raw_parts(ptr, layout.size()) };
            let signature_buffer = block.len() == SIGNATURE_BYTES;
            #[cfg(feature = "lite")]
            let signature_buffer =
                signature_buffer || block.len() == zpq_blake2_160::lite::SIGNATURE_BYTES;
            let holds_secret = block
                .windows(20)
                .any(|window| SECRETS.iter().any(|s| s == window));
            #[cfg(feature = "lite")]
            let holds_secret = holds_secret
                || block
                    .windows(18)
                    .any(|window| LITE_SECRETS.iter().any(|s| s == window));
            let counts = [
                matches!(block.len(), 18 | 20) && block.iter().all(|&byte| byte == 0),
                holds_secret,
                signature_buffer,
                signature_buffer && block.iter().any(|&byte| byte != 0),
            ];
            FREED.with(|freed| {
                let mut totals = freed.get();
                for (count, add) in totals.iter_mut().zip(counts) {
                    *count += usize::from(add);
                }
                freed.set(totals);
            });
        }
        unsafe { System.dealloc(ptr, layout) }
    }
}

#[global_allocator]
static ALLOCATOR: Watch = Watch;

/// Count wiped seed boxes, blocks containing secrets, signature buffers and dirty signatures.
fn watch(f: impl FnOnce()) -> [usize; 4] {
    struct StopWatching;
    impl Drop for StopWatching {
        fn drop(&mut self) {
            WATCHING.set(false);
        }
    }
    FREED.set([0; 4]);
    WATCHING.set(true);
    let guard = StopWatching;
    f();
    drop(guard);
    FREED.get()
}

#[test]
fn a_key_frees_no_memory_that_holds_a_secret_or_a_signature() {
    // The test looks for the seeds that the vectors record for these inputs. Stale seeds would
    // let it pass without checking them.
    let vectors = include_str!("../vectors/kat.json");
    for (field, seed) in [("derived_sk_seed", SK_SEED), ("derived_sk_prf", SK_PRF)] {
        let hex: String = seed.iter().map(|byte| format!("{byte:02x}")).collect();
        assert!(
            vectors.contains(&format!("\"{field}\": \"{hex}\"")),
            "{field}"
        );
    }

    // The inspection finds a seed and a signature in blocks freed without a wipe, and tells a
    // wiped seed box apart.
    // `black_box` keeps the compiler from removing the allocations.
    assert_eq!(watch(|| drop(black_box(Box::new(SK_SEED)))), [0, 1, 0, 0]);
    assert_eq!(watch(|| drop(black_box(Box::new([0u8; 20])))), [1, 0, 0, 0]);
    assert_eq!(
        watch(|| drop(black_box(vec![1u8; SIGNATURE_BYTES]))),
        [0, 0, 1, 1]
    );

    let mut secret = SECRET;
    let [wiped_seed_boxes, with_secret, signature_buffers, with_signature] = watch(|| {
        let key = SigningKey::from_seed(KeyMode::Regular, &mut secret, PK_SEED);
        black_box(key.sign(b"use the key once", &[]).unwrap());
        drop(key);
    });
    assert_eq!(secret, [0; 40], "from_seed must wipe the caller's secret");
    assert_eq!(with_secret, 0, "a freed block held a secret seed");
    // Without these counts the test could pass without ever observing the buffers.
    assert_eq!(wiped_seed_boxes, 2, "both seed boxes must be wiped");
    assert_eq!(signature_buffers, 1);
    assert_eq!(
        with_signature, 0,
        "a freed signature buffer held signature bytes"
    );
}

#[cfg(feature = "trace")]
#[test]
fn unwinding_wipes_partial_and_completed_signatures() {
    let key = SigningKey::from_seed(KeyMode::Regular, &mut { SECRET }, PK_SEED);
    let message = b"interrupt signing";
    let mut reads = 0;
    let _ = key.sign_traced(message, &[], &mut || {
        reads += 1;
        reads
    });

    // The third read follows the FORS proof. The final read follows the last
    // authentication path, before the completed signature leaves the buffer.
    for stop in [3, reads] {
        let counts = watch(|| {
            let mut current = 0;
            let result = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
                key.sign_traced(message, &[], &mut || {
                    current += 1;
                    if current == stop {
                        std::panic::resume_unwind(Box::new(()));
                    }
                    current
                })
            }));
            assert!(result.is_err());
        });
        assert_eq!(counts, [0, 0, 1, 0]);
    }
}

#[cfg(feature = "trace")]
#[test]
fn from_seed_traced_wipes_the_secret_on_return_and_unwind() {
    let mut secret = SECRET;
    let mut ticks = 0;
    let (key, _) =
        SigningKey::from_seed_traced(KeyMode::Regular, &mut secret, PK_SEED, &mut || {
            ticks += 1;
            ticks
        });
    assert_eq!(
        secret, [0; 40],
        "from_seed_traced must wipe the caller's secret"
    );
    drop(key);

    let mut secret = SECRET;
    let result = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        let _ = SigningKey::from_seed_traced(KeyMode::Regular, &mut secret, PK_SEED, &mut || {
            std::panic::resume_unwind(Box::new(()));
        });
    }));
    assert!(result.is_err());
    assert_eq!(
        secret, [0; 40],
        "from_seed_traced must wipe the caller's secret on unwind"
    );
}

#[cfg(feature = "lite")]
#[test]
fn lite_wipes_both_seed_boxes_and_the_signature_buffer() {
    use zpq_blake2_160::lite;
    // The unit tests pin the derived seeds to the signer. Stale seeds here would let this test
    // pass without checking them.
    let pinned = include_str!("../crates/core/src/lite/tests.rs");
    for derived in &LITE_SECRETS[2..] {
        let hex: String = derived.iter().map(|byte| format!("{byte:02x}")).collect();
        assert!(pinned.contains(&hex), "{hex}");
    }
    for secret in LITE_SECRETS {
        assert_eq!(watch(|| drop(black_box(Box::new(secret)))), [0, 1, 0, 0]);
    }
    for mode in [KeyMode::Regular, KeyMode::Custody] {
        let mut secret = counting(0x00);
        let counts = watch(|| {
            let key = lite::SigningKey::from_seed(mode, &mut secret, counting(0x47 + mode as u8));
            black_box(key.sign(b"wipe", b"test").unwrap());
            drop(key);
        });
        assert_eq!(secret, [0; 36]);
        assert_eq!(counts, [2, 0, 1, 0]);
    }
}
