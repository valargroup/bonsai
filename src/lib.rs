//! Bonsai (ZPQ-B2SB-160) is a hash-based post-quantum signature scheme proposed for
//! Zcash transparent outputs. The root exports the standard [v1] profile.
//! Enable the `v2` feature for the experimental two-layer profile alongside it.
//! See `docs/spec.md` and `docs/v2.md` for the respective formats.
//!
//! [`verify`] and [`is_canonical`] need no allocation and no standard library. The `sign`
//! feature adds the reference signer, `SigningKey`. The default `std` feature enables `sign`.
#![no_std]
#![forbid(unsafe_code)]
#![cfg_attr(
    feature = "v2",
    expect(
        clippy::duplicate_mod,
        reason = "Each profile specializes the shared modules with its own fixed array sizes and distinct key types on stable Rust."
    )
)]

#[cfg(feature = "sign")]
extern crate alloc;
#[cfg(any(test, feature = "std"))]
extern crate std;

mod blake2_core;
#[cfg(feature = "sign")]
#[path = "common/mode.rs"]
mod mode;

// The shared source is compiled in each profile module so array sizes are fixed
// and each verifier resolves only its own parameters, digit rules and trace counters.
/// Two-layer Bonsai. Experimental, pending independent review.
#[cfg(feature = "v2")]
pub mod v2;

/// Standard Bonsai (ZPQ-B2SB-160).
pub mod v1;

// Preserve the original API, including verifier-only builds.
#[cfg(feature = "trace")]
pub use v1::trace;
pub use v1::{is_canonical, params, verify, MAX_CONTEXT_BYTES, PUBLIC_KEY_BYTES, SIGNATURE_BYTES};
#[cfg(feature = "sign")]
pub use v1::{Error, KeyMode, SigningKey};
