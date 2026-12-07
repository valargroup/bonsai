//! The Ledger app's own source, built for the host so that tests can drive its command handler
//! and its signer and compare them with the reference signer. `build.rs` copies `ledger/src` and
//! lists the few edits a host build needs; `sdk/` stands in for the device SDK.
//!
//! Run from the repository root, so that the app's toolchain and build settings in `ledger/` do
//! not apply: `cargo test --manifest-path ledger/host-test/Cargo.toml`.

include!(concat!(env!("OUT_DIR"), "/firmware.rs"));

pub mod hooks;
mod rounds;
// The bench build signs with other fixture keys; only its own tests run there.
#[cfg(all(test, not(feature = "bench")))]
mod support;
