//! Bonsai (ZPQ-B2SB-160) is a hash-based post-quantum signature scheme proposed for
//! Zcash transparent outputs. See `docs/spec.md` for the full definition.
//!
//! [`verify`] needs no allocation and no standard library. The `sign` feature adds the
//! reference signer, `SigningKey`. The default `std` feature enables `sign`.
#![no_std]
#![forbid(unsafe_code)]

#[cfg(feature = "sign")]
extern crate alloc;
#[cfg(any(test, feature = "std"))]
extern crate std;

/// Passes `$value` through the fault hook of `fault.rs` at the site that the variant of
/// `fault::Site` names. Only test builds of the signer have the hook. Every other build uses
/// `$value` unchanged and never evaluates the site.
#[cfg(all(test, feature = "sign"))]
macro_rules! tap {
    ($site:ident $(($($field:expr),*))?, $value:expr) => {
        crate::fault::tap(crate::fault::Site::$site $(($($field),*))?, $value)
    };
}
#[cfg(not(all(test, feature = "sign")))]
macro_rules! tap {
    ($site:ident $(($($field:expr),*))?, $value:expr) => {
        $value
    };
}

/// [`tap!`] for a secret: the hook corrupts the place in place, so no unwiped copy of the secret
/// exists outside test builds or inside them.
#[cfg(all(test, feature = "sign"))]
macro_rules! tap_mut {
    ($site:ident $(($($field:expr),*))?, $place:expr) => {
        crate::fault::tap_in_place(crate::fault::Site::$site $(($($field),*))?, &mut $place)
    };
}
#[cfg(not(all(test, feature = "sign")))]
#[allow(unused_macros)]
macro_rules! tap_mut {
    ($site:ident $(($($field:expr),*))?, $place:expr) => {
        let _ = &mut $place;
    };
}

#[cfg(feature = "sign")]
mod backend;
mod canonical;
#[cfg(all(test, feature = "sign"))]
mod fault;
mod fors;
mod hash;
pub mod params;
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

pub use canonical::is_canonical;
pub use params::{PUBLIC_KEY_BYTES, SIGNATURE_BYTES};
#[cfg(feature = "sign")]
pub use sign::{KeyMode, SignError, SigningKey};
pub use verify::verify;
