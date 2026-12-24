#[cfg(feature = "sign")]
#[path = "../common/backend.rs"]
mod backend;
#[path = "../common/canonical.rs"]
mod canonical;
mod digits;
#[path = "../common/fors.rs"]
mod fors;
#[path = "../common/hash.rs"]
mod hash;
#[path = "../common/layout.rs"]
mod layout;
pub mod params;
#[cfg(feature = "sign")]
#[path = "../common/sign.rs"]
mod sign;
#[cfg(feature = "trace")]
#[path = "../common/trace.rs"]
pub mod trace;
#[cfg(not(feature = "trace"))]
#[path = "../common/trace.rs"]
mod trace;
#[path = "../common/verify.rs"]
mod verify;
#[path = "../common/wots.rs"]
mod wots;

#[cfg(feature = "sign")]
pub use crate::mode::{Error, KeyMode};
pub use canonical::is_canonical;
pub use params::{MAX_CONTEXT_BYTES, PUBLIC_KEY_BYTES, SIGNATURE_BYTES};
#[cfg(feature = "sign")]
pub use sign::SigningKey;
pub use verify::verify;

#[cfg(all(test, feature = "sign"))]
mod tests;
