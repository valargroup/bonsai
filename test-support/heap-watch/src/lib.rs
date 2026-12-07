//! A global allocator for the signer's unit tests that inspects each byte buffer the watching
//! thread frees.
//!
//! The signer crate forbids unsafe code, so its unit tests cannot define an allocator. They
//! link this crate as a dev-dependency instead. Linking it installs the allocator for the whole
//! test binary; only the thread inside [`watch`] has its frees inspected.
//!
//! The allocator hands out zeroed blocks, so every byte of a freed block is initialized and
//! unused capacity reads as zero.
use std::alloc::{GlobalAlloc, Layout, System};
use std::cell::{Cell, RefCell};

/// What the watching thread freed.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Freed {
    /// Byte buffers that held one of the needles.
    pub with_needle: usize,
    /// Byte buffers exactly as long as a signature.
    pub signature_buffers: usize,
    /// Signature-sized byte buffers that held a nonzero byte.
    pub dirty_signature_buffers: usize,
}

thread_local! {
    static WATCHING: Cell<bool> = const { Cell::new(false) };
    static NEEDLES: RefCell<Vec<Vec<u8>>> = const { RefCell::new(Vec::new()) };
    static SIGNATURE_BYTES: Cell<usize> = const { Cell::new(0) };
    static FREED: Cell<Freed> = const {
        Cell::new(Freed {
            with_needle: 0,
            signature_buffers: 0,
            dirty_signature_buffers: 0,
        })
    };
}

struct Watch;

// SAFETY: every call goes to the system allocator with the same arguments.
unsafe impl GlobalAlloc for Watch {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        unsafe { System.alloc_zeroed(layout) }
    }

    unsafe fn dealloc(&self, ptr: *mut u8, layout: Layout) {
        // Byte buffers and arrays of byte arrays have alignment 1. Vectors of vectors hold
        // pointers and are excluded.
        if layout.align() == 1 && WATCHING.try_with(Cell::get).unwrap_or(false) {
            // SAFETY: the block came from `alloc_zeroed`, so all its bytes are initialized.
            let block = unsafe { std::slice::from_raw_parts(ptr, layout.size()) };
            inspect(block);
        }
        unsafe { System.dealloc(ptr, layout) }
    }
}

/// Counts `block` while not watching, so the inspection's own frees stay out of the counts.
fn inspect(block: &[u8]) {
    WATCHING.set(false);
    let with_needle = NEEDLES.with_borrow(|needles| {
        needles.iter().any(|needle| {
            block
                .windows(needle.len())
                .any(|window| window == &needle[..])
        })
    });
    let signature_buffer = block.len() == SIGNATURE_BYTES.get();
    let mut freed = FREED.get();
    freed.with_needle += usize::from(with_needle);
    freed.signature_buffers += usize::from(signature_buffer);
    freed.dirty_signature_buffers +=
        usize::from(signature_buffer && block.iter().any(|&byte| byte != 0));
    FREED.set(freed);
    WATCHING.set(true);
}

#[global_allocator]
static ALLOCATOR: Watch = Watch;

/// Runs `run` on this thread and reports what it freed: blocks that held one of `needles`, and
/// buffers of `signature_bytes` bytes, dirty or wiped.
pub fn watch<R>(needles: &[&[u8]], signature_bytes: usize, run: impl FnOnce() -> R) -> (R, Freed) {
    struct StopWatching;
    impl Drop for StopWatching {
        fn drop(&mut self) {
            WATCHING.set(false);
        }
    }
    NEEDLES.set(needles.iter().map(|needle| needle.to_vec()).collect());
    SIGNATURE_BYTES.set(signature_bytes);
    FREED.set(Freed::default());
    WATCHING.set(true);
    let guard = StopWatching;
    let result = run();
    drop(guard);
    (result, FREED.get())
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::hint::black_box;

    #[test]
    fn finds_needles_and_tells_wiped_from_dirty_signature_buffers() {
        let needle = [7u8; 20];
        assert_eq!(
            watch(&[&needle], 64, || drop(black_box(vec![7u8; 30])))
                .1
                .with_needle,
            1
        );
        assert_eq!(
            watch(&[&needle], 64, || drop(black_box(vec![7u8; 19])))
                .1
                .with_needle,
            0
        );
        let dirty = watch(&[&needle], 64, || drop(black_box(vec![1u8; 64]))).1;
        assert_eq!(
            (dirty.signature_buffers, dirty.dirty_signature_buffers),
            (1, 1)
        );
        let wiped = watch(&[&needle], 64, || drop(black_box(vec![0u8; 64]))).1;
        assert_eq!(
            (wiped.signature_buffers, wiped.dirty_signature_buffers),
            (1, 0)
        );
    }
}
