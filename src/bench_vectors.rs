//! Test-only reference signers for the Ledger comparison. The public API selects SHA-2.
use crate::backend::{Backend, Hmac, RustCrypto, Signer, State};
use crate::params::N;
use crate::sign::{Key, KeyMode};
use crate::verify::verify_sized;
use blake2::{digest::consts::U32, Blake2b, Blake2b512, Blake2s256};
use hmac::{Mac, SimpleHmac};
use sha2::{Digest, Sha256};
use std::{fmt::Write, format, string::String};

struct Blake2bOnly;
struct Mixed;
struct Blake3Mixed;
struct Blake2sOnly;

impl Backend for Blake2bOnly {
    type Short = RustCrypto<Blake2b<U32>>;
    type Long = RustCrypto<Blake2b512>;
    const TAG: &'static [u8; 4] = b"B2BB";
    const SHORT_BLOCK: usize = 128;
}
impl Backend for Mixed {
    type Short = RustCrypto<Blake2s256>;
    type Long = RustCrypto<Blake2b512>;
    const TAG: &'static [u8; 4] = b"B2SB";
}
impl Backend for Blake3Mixed {
    type Short = blake3::Hasher;
    type Long = RustCrypto<Blake2b512>;
    const TAG: &'static [u8; 4] = b"B3XB";
}
impl Backend for Blake2sOnly {
    type Short = RustCrypto<Blake2s256>;
    type Long = Blake2sWide;
    const TAG: &'static [u8; 4] = b"B2SS";
}

impl State<32> for blake3::Hasher {
    fn new() -> Self {
        Self::new()
    }
    fn update(&mut self, input: &[u8]) {
        self.update(input);
    }
    fn finish(self) -> [u8; 32] {
        *self.finalize().as_bytes()
    }
}

#[derive(Clone)]
struct Blake2sWide(Blake2s256);

impl State<64> for Blake2sWide {
    const BLOCK: usize = 64;
    const OUTPUT: usize = 32;
    fn new() -> Self {
        Self(Blake2s256::new())
    }
    fn update(&mut self, input: &[u8]) {
        Digest::update(&mut self.0, input);
    }
    fn finish(self) -> [u8; 64] {
        let mut bytes = [0; 64];
        bytes[..32].copy_from_slice(&self.0.finalize());
        bytes
    }
}

fn hex(data: &[u8]) -> String {
    let mut result = String::new();
    for byte in data {
        write!(result, "{byte:02x}").unwrap();
    }
    result
}

fn vector<B: Backend>(iteration: u32) -> String {
    let counter = iteration.to_le_bytes();
    let seed = |role: u8| -> [u8; N] {
        core::array::from_fn(|i| role ^ counter[i % 4] ^ (i as u8).wrapping_mul(29))
    };
    let mut message = *b"keystone pq signature benchmark ";
    message[28..].copy_from_slice(&iteration.to_be_bytes());
    let key = Key::<B>::from_seeds(KeyMode::Regular, seed(9), seed(10), seed(11));
    let pk = key.public_key();
    let mut sig = key.sign(&message);
    for (tag, accepted) in [
        (Signer::TAG, verify_sized::<Signer>(&pk, &message, &sig)),
        (
            Blake2bOnly::TAG,
            verify_sized::<Blake2bOnly>(&pk, &message, &sig),
        ),
        (Mixed::TAG, verify_sized::<Mixed>(&pk, &message, &sig)),
        (
            Blake3Mixed::TAG,
            verify_sized::<Blake3Mixed>(&pk, &message, &sig),
        ),
        (
            Blake2sOnly::TAG,
            verify_sized::<Blake2sOnly>(&pk, &message, &sig),
        ),
    ] {
        assert_eq!(tag == B::TAG, accepted);
    }
    assert!(!verify_sized::<B>(&pk, &message[..31], &sig));
    let tag = core::str::from_utf8(B::TAG).unwrap();
    let fingerprint = Sha256::digest(sig);
    sig[123] ^= 1;
    assert!(!verify_sized::<B>(&pk, &message, &sig));
    format!("{tag} {iteration} {} {}", hex(&pk), hex(&fingerprint))
}

#[test]
fn matched_signatures() {
    let mut lines = String::new();
    for i in 0..10 {
        for entry in [
            vector::<Signer>(i),
            vector::<Blake2bOnly>(i),
            vector::<Mixed>(i),
            vector::<Blake3Mixed>(i),
            vector::<Blake2sOnly>(i),
        ] {
            writeln!(lines, "{entry}").unwrap();
        }
    }
    assert_eq!(lines, include_str!("../host/bench_vectors.txt"));
}

#[test]
fn blake_hmac_boundaries() {
    for size in [0, 63, 64, 65, 127, 128, 129] {
        let key = &[0xa1; 129][..size];
        let message = &[0x55; 129][..size];
        let mut small = Hmac::<Blake2sWide>::new(key);
        small.update(message);
        let expected = SimpleHmac::<Blake2s256>::new_from_slice(key)
            .unwrap()
            .chain_update(message)
            .finalize()
            .into_bytes();
        assert_eq!(&small.finalize()[..32], expected.as_slice());
        let mut wide = Hmac::<RustCrypto<Blake2b512>>::new(key);
        wide.update(message);
        let expected = SimpleHmac::<Blake2b512>::new_from_slice(key)
            .unwrap()
            .chain_update(message)
            .finalize()
            .into_bytes();
        assert_eq!(&wide.finalize()[..], expected.as_slice());
    }
}
