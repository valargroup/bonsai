//! scheme-testing-38: dropping a key frees every allocation it made, and each signature and
//! verification returns the live heap to its starting size. One test, so no other test's
//! allocations land in the count.
#![cfg(feature = "sign")]
use std::alloc::{GlobalAlloc, Layout, System};
use std::sync::atomic::{AtomicIsize, Ordering::SeqCst};
use zpq_blake2_160::{verify, KeyMode, SigningKey};

struct Live;

static LIVE: AtomicIsize = AtomicIsize::new(0);

unsafe impl GlobalAlloc for Live {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        LIVE.fetch_add(layout.size() as isize, SeqCst);
        unsafe { System.alloc(layout) }
    }

    unsafe fn dealloc(&self, pointer: *mut u8, layout: Layout) {
        LIVE.fetch_sub(layout.size() as isize, SeqCst);
        unsafe { System.dealloc(pointer, layout) }
    }

    unsafe fn realloc(&self, pointer: *mut u8, layout: Layout, size: usize) -> *mut u8 {
        LIVE.fetch_add(size as isize - layout.size() as isize, SeqCst);
        unsafe { System.realloc(pointer, layout, size) }
    }
}

#[global_allocator]
static ALLOCATOR: Live = Live;

#[test]
fn keys_signatures_and_verifications_leave_no_live_heap() {
    // The first key build starts the thread machinery; later builds reuse it.
    drop(SigningKey::from_seed(KeyMode::Regular, [9; 40], [9; 20]));
    for mode in [KeyMode::Regular, KeyMode::Custody] {
        let before = LIVE.load(SeqCst);
        let key = SigningKey::from_seed(mode, [7; 40], [3; 20]);
        let held = LIVE.load(SeqCst);
        for message in [&b""[..], b"heap", &[0x42; 300]] {
            let signature = key.sign(message);
            assert_eq!(LIVE.load(SeqCst), held, "{mode:?} sign");
            assert!(verify(&key.public_key(), message, &signature));
            assert_eq!(LIVE.load(SeqCst), held, "{mode:?} verify");
        }
        drop(key);
        assert_eq!(LIVE.load(SeqCst), before, "{mode:?} drop");
    }
}
