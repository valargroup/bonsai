//! Shared implementation for the Bonsai signature crates.
//! Applications select a profile through zpq-blake2-160 or zpq-blake2-144.
#![cfg(any(feature = "standard", feature = "lite"))]
#![no_std]
#![forbid(unsafe_code)]
#![cfg_attr(
    all(feature = "standard", feature = "lite"),
    expect(
        clippy::duplicate_mod,
        reason = "Each profile specializes the shared modules with its own fixed array sizes and distinct key types on stable Rust."
    )
)]

#[cfg(feature = "sign")]
extern crate alloc;
#[cfg(any(test, feature = "std"))]
extern crate std;

// Compile the shared modules separately so each profile uses its own fixed
// array sizes, key types and trace counters.
#[cfg(all(feature = "standard", feature = "sign"))]
#[path = "common/backend.rs"]
mod backend;
mod blake2_core;
#[cfg(feature = "standard")]
#[path = "common/canonical.rs"]
mod canonical;
#[cfg(feature = "standard")]
mod digits;
#[cfg(feature = "standard")]
#[path = "common/fors.rs"]
mod fors;
#[cfg(feature = "standard")]
#[path = "common/hash.rs"]
mod hash;
#[cfg(feature = "simd")]
mod lanes;
#[cfg(feature = "standard")]
#[path = "common/layout.rs"]
mod layout;
/// Bonsai Lite. Both signing modes use [`lite::verify`].
#[cfg(feature = "lite")]
pub mod lite;
#[cfg(feature = "sign")]
#[path = "common/mode.rs"]
mod mode;
#[cfg(feature = "standard")]
pub mod params;
#[cfg(all(feature = "standard", feature = "sign"))]
#[path = "common/sign.rs"]
mod sign;
#[cfg(all(test, feature = "standard", feature = "sign"))]
mod tests;
#[cfg(all(feature = "standard", feature = "trace"))]
#[path = "common/trace.rs"]
pub mod trace;
#[cfg(all(feature = "standard", not(feature = "trace")))]
#[path = "common/trace.rs"]
mod trace;
#[cfg(feature = "standard")]
#[path = "common/verify.rs"]
mod verify;
#[cfg(feature = "standard")]
#[path = "common/wots.rs"]
mod wots;

#[cfg(feature = "standard")]
pub use canonical::is_canonical;
#[cfg(feature = "sign")]
pub use mode::{Error, KeyMode};
#[cfg(feature = "standard")]
pub use params::{MAX_CONTEXT_BYTES, PUBLIC_KEY_BYTES, SIGNATURE_BYTES};
#[cfg(all(feature = "standard", feature = "sign"))]
pub use sign::SigningKey;
#[cfg(feature = "standard")]
pub use verify::verify;
