//! scheme-testing-47: the public API offers only checked calls. Each `compile_fail` example
//! below must not compile; the example before them must. The error codes document the expected
//! error; stable rustdoc does not check them.
//!
//! The checked calls compile when the caller handles their errors:
//!
//! ```
//! use zpq_blake2_160::{KeyMode, SigningKey, SIGNATURE_BYTES};
//! let key = SigningKey::from_seeds(KeyMode::Regular, &mut [1; 20], &mut [2; 20], [3; 20]).unwrap();
//! let signature: [u8; SIGNATURE_BYTES] = key.sign(b"message").unwrap();
//! assert!(zpq_blake2_160::verify(&key.public_key(), b"message", &signature));
//! ```
//!
//! A signature cannot be used without handling the error:
//!
//! ```compile_fail,E0308
//! use zpq_blake2_160::{KeyMode, SigningKey, SIGNATURE_BYTES};
//! let key = SigningKey::from_seeds(KeyMode::Regular, &mut [1; 20], &mut [2; 20], [3; 20]).unwrap();
//! let signature: [u8; SIGNATURE_BYTES] = key.sign(b"message");
//! ```
//!
//! A key cannot be used without handling the error:
//!
//! ```compile_fail,E0599
//! use zpq_blake2_160::{KeyMode, SigningKey};
//! let key = SigningKey::from_seeds(KeyMode::Regular, &mut [1; 20], &mut [2; 20], [3; 20]);
//! let _ = key.public_key();
//! ```
//!
//! Neither result can be dropped unread:
//!
//! ```compile_fail
//! #![deny(unused_must_use)]
//! use zpq_blake2_160::{KeyMode, SigningKey};
//! SigningKey::from_seeds(KeyMode::Regular, &mut [1; 20], &mut [2; 20], [3; 20]);
//! ```
//!
//! ```compile_fail
//! #![deny(unused_must_use)]
//! use zpq_blake2_160::{KeyMode, SigningKey};
//! let key = SigningKey::from_seeds(KeyMode::Regular, &mut [1; 20], &mut [2; 20], [3; 20]).unwrap();
//! key.sign(b"message");
//! ```
//!
//! The single unchecked build is unreachable:
//!
//! ```compile_fail,E0624
//! use zpq_blake2_160::{KeyMode, SigningKey};
//! let key = SigningKey::build(KeyMode::Regular, &[1; 20], &[2; 20], [3; 20], 1);
//! ```
//!
//! The single unchecked signature is unreachable:
//!
//! ```compile_fail,E0599
//! use zpq_blake2_160::{KeyMode, SigningKey};
//! let key = SigningKey::from_seeds(KeyMode::Regular, &mut [1; 20], &mut [2; 20], [3; 20]).unwrap();
//! let _ = key.sign_once(b"message");
//! ```
//!
//! A caller cannot choose the counter rule or the randomizer:
//!
//! ```compile_fail,E0599
//! use zpq_blake2_160::{KeyMode, SigningKey};
//! let key = SigningKey::from_seeds(KeyMode::Regular, &mut [1; 20], &mut [2; 20], [3; 20]).unwrap();
//! let _ = key.sign_with(b"message", |_, _, _| true);
//! ```
//!
//! ```compile_fail,E0624
//! use zpq_blake2_160::{KeyMode, SigningKey};
//! let key = SigningKey::from_seeds(KeyMode::Regular, &mut [1; 20], &mut [2; 20], [3; 20]).unwrap();
//! let _ = key.randomizer(b"message");
//! ```
//!
//! The fault hooks are unreachable:
//!
//! ```compile_fail,E0433
//! let _ = zpq_blake2_160::fault::inject;
//! ```
