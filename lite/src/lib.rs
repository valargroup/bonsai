#![no_std]
#![forbid(unsafe_code)]
#![doc = include_str!("../README.md")]

#[cfg(feature = "trace")]
pub use zpq_blake2_core::lite::trace;
pub use zpq_blake2_core::lite::{
    is_canonical, params, verify, MAX_CONTEXT_BYTES, PUBLIC_KEY_BYTES, SIGNATURE_BYTES,
};
#[cfg(feature = "sign")]
pub use zpq_blake2_core::lite::{Error, KeyMode, SigningKey};

// A change of profile or layout must be explicit in this package.
const _: [(); 36] = [(); PUBLIC_KEY_BYTES];
const _: [(); 8954] = [(); SIGNATURE_BYTES];
