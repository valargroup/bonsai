//! device-testing-27: the crate signer's heap high-water mark during key setup and signing stays
//! under the device's heap budget.
//!
//! Built with the `sign` feature only, so key setup runs on one worker as on a device. The bounds
//! come from Keystone, the device that runs this signer (keystone3-firmware `cb55636a9`):
//! - Regular keys: Keystone's Rust allocator (`RustMalloc` in `src/ram/user_memory.c`) draws from
//!   the on-chip FreeRTOS heap, `configTOTAL_HEAP_SIZE` = 424 KiB
//!   (`external/FreeRTOS/FreeRTOSConfig.h`).
//! - Custody keys: Keystone's PQ benchmark places the scheme's allocations in PSRAM, whose heap is
//!   `PSRAM_HEAP_SIZE` = 8 MiB - 4 KiB (`src/ram/psram_heap_4.h`).
//!
//! The run also checks that signing and verification leave no allocation behind and that dropping
//! the key frees every byte of its setup.
use std::alloc::{GlobalAlloc, Layout, System};
use std::process::ExitCode;
use std::sync::atomic::{AtomicUsize, Ordering::Relaxed};
use zpq_blake2_160::{verify, KeyMode, SigningKey};

const REGULAR_BOUND: usize = 424 * 1024;
const CUSTODY_BOUND: usize = 8 * 1024 * 1024 - 4 * 1024;

struct Meter;
static LIVE: AtomicUsize = AtomicUsize::new(0);
static PEAK: AtomicUsize = AtomicUsize::new(0);

fn grow(size: usize) {
    let live = LIVE.fetch_add(size, Relaxed) + size;
    PEAK.fetch_max(live, Relaxed);
}

unsafe impl GlobalAlloc for Meter {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        let ptr = unsafe { System.alloc(layout) };
        if !ptr.is_null() {
            grow(layout.size());
        }
        ptr
    }

    unsafe fn dealloc(&self, ptr: *mut u8, layout: Layout) {
        LIVE.fetch_sub(layout.size(), Relaxed);
        unsafe { System.dealloc(ptr, layout) };
    }

    unsafe fn realloc(&self, ptr: *mut u8, old: Layout, new: usize) -> *mut u8 {
        let result = unsafe { System.realloc(ptr, old, new) };
        if !result.is_null() {
            if new >= old.size() {
                grow(new - old.size());
            } else {
                LIVE.fetch_sub(old.size() - new, Relaxed);
            }
        }
        result
    }
}

#[global_allocator]
static ALLOCATOR: Meter = Meter;

/// Starts a measurement at the current live bytes and returns them.
fn begin() -> usize {
    let live = LIVE.load(Relaxed);
    PEAK.store(live, Relaxed);
    live
}

fn measure(mode: KeyMode, name: &str, bound: usize, failures: &mut Vec<String>) {
    let base = begin();
    let key = SigningKey::from_seed(mode, [1; 40], [3; 20]);
    let setup = PEAK.load(Relaxed) - base;
    let retained = LIVE.load(Relaxed) - base;
    let public_key = key.public_key();
    let mut signing = 0;
    for message in [b"".as_slice(), &[0x55; 55], &[0xaa; 4096]] {
        begin();
        let signature = key.sign(message);
        signing = signing.max(PEAK.load(Relaxed) - base);
        if LIVE.load(Relaxed) != base + retained {
            failures.push(format!("{name}: signing left an allocation"));
        }
        let before = begin();
        if !verify(&public_key, message, &signature) {
            failures.push(format!("{name}: own signature rejected"));
        }
        if PEAK.load(Relaxed) != before {
            failures.push(format!("{name}: the verifier allocated"));
        }
    }
    drop(key);
    if LIVE.load(Relaxed) != base {
        failures.push(format!("{name}: the dropped key left an allocation"));
    }
    println!("{name}: setup peak {setup} B, retained {retained} B, signing peak {signing} B, bound {bound} B");
    for (phase, peak) in [("setup", setup), ("signing", signing)] {
        if peak > bound {
            failures.push(format!("{name}: {phase} peak {peak} B exceeds {bound} B"));
        }
    }
}

fn main() -> ExitCode {
    let mut failures = Vec::new();
    measure(KeyMode::Regular, "regular", REGULAR_BOUND, &mut failures);
    measure(KeyMode::Custody, "custody", CUSTODY_BOUND, &mut failures);
    if failures.is_empty() {
        println!("device-testing-27: every peak is within its bound");
        ExitCode::SUCCESS
    } else {
        eprintln!("device-testing-27: {failures:#?}");
        ExitCode::FAILURE
    }
}
