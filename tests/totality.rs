//! scheme-testing-24: `verify` returns false without panicking or allocating for every input
//! shape. CI runs this file in the `--no-default-features` builds, which have no signer.
use std::alloc::{GlobalAlloc, Layout, System};
use std::cell::Cell;
use zpq_blake2_160::{verify, PUBLIC_KEY_BYTES, SIGNATURE_BYTES};

/// Counts allocations on threads that asked to be watched.
struct Counting;

thread_local! {
    static WATCHED: Cell<bool> = const { Cell::new(false) };
    static ALLOCATIONS: Cell<usize> = const { Cell::new(0) };
}

unsafe impl GlobalAlloc for Counting {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        if WATCHED.with(Cell::get) {
            ALLOCATIONS.with(|count| count.set(count.get() + 1));
        }
        unsafe { System.alloc(layout) }
    }

    unsafe fn dealloc(&self, pointer: *mut u8, layout: Layout) {
        unsafe { System.dealloc(pointer, layout) }
    }
}

#[global_allocator]
static ALLOCATOR: Counting = Counting;

/// Verifies with allocation counting on, and asserts a rejection without any allocation.
fn rejects_without_allocating(key: &[u8], message: &[u8], signature: &[u8], what: &str) {
    ALLOCATIONS.with(|count| count.set(0));
    WATCHED.with(|watched| watched.set(true));
    let accepted = verify(key, message, signature);
    WATCHED.with(|watched| watched.set(false));
    assert!(!accepted, "{what}");
    assert_eq!(ALLOCATIONS.with(Cell::get), 0, "{what} allocated");
}

/// Deterministic bytes from a xorshift generator.
fn noise(seed: u64, length: usize) -> Vec<u8> {
    let mut state = seed | 1;
    (0..length)
        .map(|_| {
            state ^= state << 13;
            state ^= state >> 7;
            state ^= state << 17;
            state as u8
        })
        .collect()
}

#[test]
fn wrong_lengths_reject_without_allocating() {
    let signature = noise(1, SIGNATURE_BYTES);
    for length in 0..=96 {
        if length != PUBLIC_KEY_BYTES {
            let key = noise(2, length);
            rejects_without_allocating(&key, b"m", &signature, &format!("key of {length} bytes"));
        }
    }
    let key = noise(3, PUBLIC_KEY_BYTES);
    let mut lengths: Vec<usize> = (0..=8200).step_by(37).collect();
    lengths.extend([1, 19, 20, 21, 3979, 3980, 7811, 7813, 8200]);
    for length in lengths {
        let signature = noise(4, length);
        rejects_without_allocating(
            &key,
            b"m",
            &signature,
            &format!("signature of {length} bytes"),
        );
    }
}

#[test]
fn random_and_constant_inputs_reject_without_allocating() {
    for seed in 0..64 {
        let key = noise(seed, PUBLIC_KEY_BYTES);
        let signature = noise(seed + 1000, SIGNATURE_BYTES);
        let message = noise(seed + 2000, seed as usize * 3);
        rejects_without_allocating(&key, &message, &signature, &format!("random inputs {seed}"));
    }
    for fill in [0x00, 0x01, 0x7F, 0x80, 0xFF] {
        let key = [fill; PUBLIC_KEY_BYTES];
        let signature = [fill; SIGNATURE_BYTES];
        rejects_without_allocating(&key, &[fill; 32], &signature, &format!("fill {fill:#x}"));
    }
    let message = noise(7, 1 << 20);
    let key = noise(8, PUBLIC_KEY_BYTES);
    let signature = noise(9, SIGNATURE_BYTES);
    rejects_without_allocating(&key, &message, &signature, "1 MiB message");
}
