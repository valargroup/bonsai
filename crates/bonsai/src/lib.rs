//! Bonsai (ZPQ-B2SB-160) is a hash-based post-quantum signature scheme proposed for
//! Zcash transparent outputs. The crate root always uses standard Bonsai.
//! The optional `lite` feature adds Bonsai Lite under `lite::`.
//! See `docs/spec.md` and `docs/lite.md` for the respective formats.
//!
//! [`verify`] and [`is_canonical`] need no allocation and no standard library. The `sign`
//! feature adds the reference signer, `SigningKey`. The default `std` feature enables `sign`.
//! The `simd` feature, which needs Rust 1.95, hashes independent inputs in SIMD lanes on CPUs
//! that support it and changes no output.
#![no_std]
#![forbid(unsafe_code)]

#[cfg(feature = "lite")]
pub use zpq_blake2_core::lite;
#[cfg(feature = "trace")]
pub use zpq_blake2_core::trace;
pub use zpq_blake2_core::{
    is_canonical, params, verify, MAX_CONTEXT_BYTES, PUBLIC_KEY_BYTES, SIGNATURE_BYTES,
};
#[cfg(feature = "sign")]
pub use zpq_blake2_core::{Error, KeyMode, SigningKey};
