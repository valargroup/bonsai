//! Bonsai (ZPQ-B2SB-160) is a hash-based post-quantum signature scheme proposed for
//! Zcash transparent outputs. The crate root always uses standard Bonsai.
//! The optional `lite` feature adds experimental Bonsai Lite under `lite::`.
//! See `docs/spec.md` and `docs/lite.md` for the respective formats.
//!
//! [`verify`] and [`is_canonical`] need no allocation and no standard library. The `sign`
//! feature adds the reference signer, `SigningKey`. The default `std` feature enables `sign`.
//! The `simd` feature, which needs Rust 1.95, hashes independent inputs in SIMD lanes on CPUs
//! that support it and changes no output.
#![no_std]
#![forbid(unsafe_code)]
#![cfg_attr(
    feature = "lite",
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
#[cfg(feature = "sign")]
#[path = "common/backend.rs"]
mod backend;
mod blake2_core;
#[path = "common/canonical.rs"]
mod canonical;
mod digits;
#[path = "common/fors.rs"]
mod fors;
#[path = "common/hash.rs"]
mod hash;
#[cfg(feature = "simd")]
mod lanes;
#[path = "common/layout.rs"]
mod layout;
/// Experimental Bonsai Lite. Both signing modes use [`lite::verify`].
#[cfg(feature = "lite")]
pub mod lite;
#[cfg(feature = "sign")]
#[path = "common/mode.rs"]
mod mode;
pub mod params;
#[cfg(feature = "sign")]
#[path = "common/sign.rs"]
mod sign;
#[cfg(all(test, feature = "sign"))]
mod tests;
#[cfg(feature = "trace")]
#[path = "common/trace.rs"]
pub mod trace;
#[cfg(not(feature = "trace"))]
#[path = "common/trace.rs"]
mod trace;
#[path = "common/verify.rs"]
mod verify;
#[path = "common/wots.rs"]
mod wots;

pub use canonical::is_canonical;
#[cfg(feature = "sign")]
pub use mode::{Error, KeyMode};
pub use params::{MAX_CONTEXT_BYTES, PUBLIC_KEY_BYTES, SIGNATURE_BYTES};
#[cfg(feature = "sign")]
pub use sign::SigningKey;
pub use verify::verify;
