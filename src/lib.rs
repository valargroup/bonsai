//! Bonsai (ZPQ-B2SB-160) is a hash-based post-quantum signature scheme proposed for
//! Zcash transparent outputs. See `docs/spec.md` for the full definition.
//!
//! [`verify`] and [`is_canonical`] need no allocation and no standard library. The `sign`
//! feature adds the reference signer, `SigningKey`. The default `std` feature enables `sign`.
#![no_std]
#![forbid(unsafe_code)]

#[cfg(feature = "sign")]
extern crate alloc;
#[cfg(any(test, feature = "std"))]
extern crate std;

mod blake2_core;

/// Standard Bonsai (ZPQ-B2SB-160).
pub mod v1;

// Preserve the original API, including verifier-only builds.
#[cfg(feature = "trace")]
pub use v1::trace;
pub use v1::{is_canonical, params, verify, MAX_CONTEXT_BYTES, PUBLIC_KEY_BYTES, SIGNATURE_BYTES};
#[cfg(feature = "sign")]
pub use v1::{Error, KeyMode, SigningKey};
