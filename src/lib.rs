//! Bonsai (ZPQ-SHA2-160), an experimental hash-based signature scheme proposed for Zcash transparent
//! outputs. See `docs/spec.md` for the full definition.
//!
//! [`verify`] needs no allocation and no standard library. [`SigningKey`] is the reference
//! signer, behind the default `sign` feature.
#![no_std]
// Only the lib25519 assembly wrapper needs `unsafe`. Every other build keeps it forbidden.
#![cfg_attr(
    not(all(
        feature = "sha512-m4-asm",
        target_arch = "arm",
        target_endian = "little"
    )),
    forbid(unsafe_code)
)]
#![cfg_attr(
    all(
        feature = "sha512-m4-asm",
        target_arch = "arm",
        target_endian = "little"
    ),
    deny(unsafe_code)
)]

// lib25519's SHA-512 assembly takes data-dependent time in its long multiplies on a Cortex-M3,
// and a Cortex-M0 cannot run its Thumb-2 code. Stable Rust cannot name the core, so `build.rs`
// accepts only targets whose triple names ARMv7E-M (`thumbv7em-*`: Cortex-M4 and M7). A custom
// target for an M4 or M7 core can pass `--cfg zpq_armv7em` instead. Either way the integrator
// confirms that the device's core is an M4 or M7: a Cortex-M3 can run a `thumbv7em` build.
#[cfg(all(
    feature = "sha512-m4-asm",
    target_arch = "arm",
    target_endian = "little",
    not(zpq_armv7em)
))]
compile_error!(
    "sha512-m4-asm runs only on Cortex-M4 and M7: build for a thumbv7em target or disable it"
);

#[cfg(feature = "sign")]
extern crate alloc;
#[cfg(any(test, feature = "std"))]
extern crate std;

mod backend;
mod fors;
mod hash;
#[cfg(all(
    feature = "sha512-m4-asm",
    target_arch = "arm",
    target_endian = "little"
))]
mod lib25519_sha512;
pub mod params;
#[cfg(any(target_arch = "arm", all(test, feature = "sign")))]
mod sha512;
#[cfg(feature = "sign")]
mod sign;
#[cfg(all(test, feature = "sign"))]
mod tests;
#[cfg(feature = "trace")]
pub mod trace;
#[cfg(not(feature = "trace"))]
mod trace;
mod verify;
mod wots;

pub use params::{PUBLIC_KEY_BYTES, SIGNATURE_BYTES};
#[cfg(feature = "sign")]
pub use sign::{KeyMode, SigningKey};
pub use verify::verify;
