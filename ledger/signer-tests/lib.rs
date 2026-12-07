//! The Ledger signer's modules, built for the host so that their tests can compare them with the
//! reference signer. The firmware itself builds only in the Ledger image (`ledger/build.sh`).
//! Run the tests from the repository root, so that the firmware's toolchain and build settings
//! in `ledger/` do not apply: `cargo test --manifest-path ledger/signer-tests/Cargo.toml`.
#![cfg_attr(not(test), no_std)]

#[path = "../src"]
mod firmware {
    pub mod address;
    pub mod fixture;
    pub mod scheme;
    pub mod sign;
}
pub use firmware::{address, fixture, scheme, sign};

// `sign.rs` calls `ledger_device_sdk::random::rand_bytes`. The SDK builds only for devices, so
// on the host this crate stands in for it.
extern crate self as ledger_device_sdk;

/// The device's random source, replaced by a counter so that tests repeat.
pub mod random {
    use core::sync::atomic::{AtomicU8, Ordering};

    static NEXT: AtomicU8 = AtomicU8::new(1);

    pub fn rand_bytes(out: &mut [u8]) {
        let start = NEXT.fetch_add(1, Ordering::Relaxed);
        for (i, byte) in out.iter_mut().enumerate() {
            *byte = start.wrapping_add(i as u8);
        }
    }
}
