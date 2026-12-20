#[cfg(feature = "sign")]
mod backend;
mod canonical;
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
pub use params::{MAX_CONTEXT_BYTES, PUBLIC_KEY_BYTES, SIGNATURE_BYTES};
#[cfg(feature = "sign")]
pub use sign::{Error, KeyMode, SigningKey};
pub use verify::verify;
