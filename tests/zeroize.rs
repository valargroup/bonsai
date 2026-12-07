//! A signing key wipes its secret seeds and its signature buffers before it frees their memory.
//!
//! The test runs under an allocator that hands out zeroed blocks and, while the test thread
//! watches, inspects every block it frees. Stack copies are out of a test's reach; review covers
//! them.
#![cfg(feature = "sign")]
use std::alloc::{GlobalAlloc, Layout, System};
use std::cell::Cell;
use std::hint::black_box;
use std::sync::atomic::{AtomicUsize, Ordering};
use zpq_blake2_160::{KeyMode, SigningKey, SIGNATURE_BYTES};

/// The inputs and derived seeds of the regular `vectors/kat.json` case whose secret inputs count
/// up from zero.
const K1: [u8; 20] = counting(0x00);
const K2: [u8; 20] = counting(0x14);
const PK_SEED: [u8; 20] = counting(0x28);
const SK_SEED: [u8; 20] =
    *b"\xda\x2d\x1a\x12\x2e\xc7\xb4\x30\xeb\xcc\x31\x7c\xbd\xe8\x74\xd4\x7a\x58\xd6\x68";
const SK_PRF: [u8; 20] =
    *b"\x96\xfa\x1c\x7d\x38\x25\x9d\x03\x9d\x97\xfe\x62\x23\x48\x57\x8a\xfd\xb7\x47\x7e";
const SECRETS: [[u8; 20]; 4] = [K1, K2, SK_SEED, SK_PRF];

const fn counting(start: u8) -> [u8; 20] {
    let mut bytes = [0; 20];
    let mut i = 0;
    while i < 20 {
        bytes[i] = start + i as u8;
        i += 1;
    }
    bytes
}

thread_local! {
    static WATCHING: Cell<bool> = const { Cell::new(false) };
}
/// Blocks freed while watching: seed-sized blocks that read as zeros, blocks that held a
/// secret, signature buffers, and signature buffers that still held a nonzero byte.
static FREED: [AtomicUsize; 4] = [const { AtomicUsize::new(0) }; 4];

struct Watch;

// SAFETY: every call goes to the system allocator with the same arguments.
unsafe impl GlobalAlloc for Watch {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        // Zeroed blocks keep every byte initialized, so `dealloc` may read the whole block.
        unsafe { System.alloc_zeroed(layout) }
    }

    unsafe fn dealloc(&self, ptr: *mut u8, layout: Layout) {
        if WATCHING.try_with(Cell::get).unwrap_or(false) {
            // SAFETY: the block is still allocated, `layout.size()` bytes long and initialized.
            // While watching, the test thread frees only buffers of bytes and nodes, which have
            // no padding.
            let block = unsafe { std::slice::from_raw_parts(ptr, layout.size()) };
            let signature_buffer = block.len() == SIGNATURE_BYTES;
            let counts = [
                block.len() == 20 && block.iter().all(|&byte| byte == 0),
                block
                    .windows(20)
                    .any(|window| SECRETS.iter().any(|s| s == window)),
                signature_buffer,
                signature_buffer && block.iter().any(|&byte| byte != 0),
            ];
            for (count, add) in FREED.iter().zip(counts) {
                count.fetch_add(usize::from(add), Ordering::Relaxed);
            }
        }
        unsafe { System.dealloc(ptr, layout) }
    }
}

#[global_allocator]
static ALLOCATOR: Watch = Watch;

/// Runs `f` with the allocator watching, and returns the counts of [`FREED`].
fn watch(f: impl FnOnce()) -> [usize; 4] {
    for count in &FREED {
        count.store(0, Ordering::Relaxed);
    }
    WATCHING.with(|w| w.set(true));
    f();
    WATCHING.with(|w| w.set(false));
    FREED.each_ref().map(|count| count.load(Ordering::Relaxed))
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

    let [wiped_seed_boxes, with_secret, signature_buffers, with_signature] = watch(|| {
        let key = SigningKey::from_seeds(KeyMode::Regular, K1, K2, PK_SEED).unwrap();
        key.sign(b"use the key once").unwrap();
        drop(key);
    });
    assert_eq!(with_secret, 0, "a freed block held a secret seed");
    // A key keeps each seed in a heap box of its own. `from_seeds` builds the key twice and drops
    // the second build, and the test drops the first. Without the boxes the seeds would sit where
    // this test cannot see them, and it would pass for nothing.
    assert_eq!(
        wiped_seed_boxes, 4,
        "the four seed boxes of the two builds were freed and read as zeros"
    );
    // The two computations in `sign`.
    assert_eq!(signature_buffers, 2);
    assert_eq!(
        with_signature, 0,
        "a freed signature buffer held signature bytes"
    );
}
