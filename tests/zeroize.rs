//! A signing key wipes its secret seeds before it frees their memory.
//!
//! The test runs under an allocator that hands out zeroed blocks and, while the test thread
//! watches, searches every block it frees for a secret input or a derived secret seed. Stack
//! copies are out of a test's reach; review covers them.
#![cfg(feature = "sign")]
use std::alloc::{GlobalAlloc, Layout, System};
use std::cell::Cell;
use std::sync::atomic::{AtomicUsize, Ordering};
use zpq_sha2_160::{KeyMode, SigningKey};

/// The inputs and derived seeds of the regular `vectors/kat.json` case whose secret inputs count
/// up from zero.
const K1: [u8; 20] = counting(0x00);
const K2: [u8; 20] = counting(0x14);
const PK_SEED: [u8; 20] = counting(0x28);
const SK_SEED: [u8; 20] =
    *b"\x1f\xd6\x6e\x4c\x7d\x37\x49\xc5\x17\x4c\x0f\x12\x2b\x62\xd9\xaf\xbe\xba\x93\x82";
const SK_PRF: [u8; 20] =
    *b"\x0c\x5b\xce\x7d\x2e\xa7\xab\x18\xbf\xee\xc0\xa5\xa2\xb6\x35\xeb\x97\x6c\x25\x01";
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
/// Blocks freed while watching, and how many of them held a secret.
static FREED: AtomicUsize = AtomicUsize::new(0);
static FREED_WITH_SECRET: AtomicUsize = AtomicUsize::new(0);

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
            FREED.fetch_add(1, Ordering::Relaxed);
            if block
                .windows(20)
                .any(|window| SECRETS.iter().any(|s| s == window))
            {
                FREED_WITH_SECRET.fetch_add(1, Ordering::Relaxed);
            }
        }
        unsafe { System.dealloc(ptr, layout) }
    }
}

#[global_allocator]
static ALLOCATOR: Watch = Watch;

/// Runs `f` with the allocator watching, and returns how many blocks it freed and how many of
/// them held a secret.
fn watch(f: impl FnOnce()) -> (usize, usize) {
    FREED.store(0, Ordering::Relaxed);
    FREED_WITH_SECRET.store(0, Ordering::Relaxed);
    WATCHING.with(|w| w.set(true));
    f();
    WATCHING.with(|w| w.set(false));
    (
        FREED.load(Ordering::Relaxed),
        FREED_WITH_SECRET.load(Ordering::Relaxed),
    )
}

#[test]
fn a_key_frees_no_memory_that_holds_a_secret_seed() {
    // The search finds a seed in a block freed without a wipe.
    assert_eq!(watch(|| drop(Box::new(SK_SEED))), (1, 1));

    let (freed, with_secret) = watch(|| {
        let key = SigningKey::from_seeds(KeyMode::Regular, K1, K2, PK_SEED);
        let message = b"use the key once";
        assert!(key.sign_checked(message).unwrap() == key.sign(message));
        drop(key);
    });
    assert!(freed > 2, "the key's seeds and buffers are freed");
    assert_eq!(with_secret, 0, "a freed block held a secret seed");
}
