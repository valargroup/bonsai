//! Tests of the app's scheme module, built for the host, against the reference signer and the
//! formulas of `docs/spec.md`.
use super::*;
use crate::support::reference;

impl Key {
    /// SK.seed and SK.prf, for the tests that search memory for them.
    pub(crate) fn secret_seeds(&self) -> [[u8; N]; 2] {
        [self.sk_seed.0, self.sk_prf.0]
    }
}

/// Fixture key 0, set up as the app sets it up.
fn fixture_key() -> Key {
    let mut setup = KeySetup::new(crate::fixture::secret(0), crate::fixture::public_seed(0));
    while setup.next_leaves(&mut [0; 12 * N]) != 0 {}
    setup.finish().unwrap()
}

/// The first 31 bytes of D, from `docs/spec.md` ("Message digest"): I = BLAKE2b-512(message
/// label || R || public key || M), then D = BLAKE2b-512(digest label || R || S || I || four
/// zero bytes).
fn digest_by_definition(randomizer: &[u8], public_key: &[u8], message: &[u8]) -> [u8; 31] {
    let first = Blake2b512::new()
        .chain_update(b"ZPQ-B2SB-160/FORS/v1")
        .chain_update(randomizer)
        .chain_update(public_key)
        .chain_update(message)
        .finalize();
    let digest = Blake2b512::new()
        .chain_update(b"ZPQ-B2SB-160/DGST/v1")
        .chain_update(randomizer)
        .chain_update(&public_key[..N])
        .chain_update(first)
        .chain_update([0u8; 4])
        .finalize();
    digest[..31].try_into().unwrap()
}

/// The longest message a Zcash spend signs: the 55-byte Regtest message.
const LONGEST_SPEND: usize = 55;

/// device-testing-2 (zips#45 device-1): for every message length from 0 to 55, the 52 and 55
/// bytes that Zcash signs among them, the app's randomizer search returns the reference signer's
/// randomizer and the digest that the specification defines. The lengths cross the BLAKE2b block
/// edges of the randomizer input (S, label and message: 40 + M) and of I (80 + M).
#[test]
fn device_testing_2_the_randomizer_search_matches_the_reference_for_every_length() {
    let key = fixture_key();
    let reference = reference(0);
    assert_eq!(key.public_key(), reference.public_key());
    for length in 0..=LONGEST_SPEND {
        let message: Vec<u8> = (0..length).map(|i| (7 * i + length) as u8).collect();
        let expected = reference.sign(&message);
        let (randomizer, digest, _) =
            find_randomizer(&key.sk_prf.0, &key.pk_seed.0, &key.root.0, &message).unwrap();
        assert_eq!(randomizer, expected[..N], "{length}-byte message");
        assert_eq!(
            digest,
            digest_by_definition(&randomizer, &key.public_key(), &message),
            "{length}-byte message"
        );
    }
}

/// device-testing-2, the device's entry point: `Key::start`, which the `0x25` handler calls,
/// takes every message length that a Zcash spend signs, up to 55 bytes.
///
/// Expected to fail on main: `Key::start` takes `&[u8; MESSAGE_BYTES]` with `MESSAGE_BYTES =
/// 36`, so no other length reaches the search. bonsai#28 changes the type to a slice.
#[test]
fn device_testing_2_the_device_starts_a_signature_of_every_spend_length() {
    let key = fixture_key();
    let refused: Vec<usize> = (0..=LONGEST_SPEND)
        .filter(|&length| {
            let message = vec![0x3c; length];
            // The handler can only pass a message of the type `Key::start` takes.
            match <&[u8; MESSAGE_BYTES]>::try_from(message.as_slice()) {
                Ok(message) => key.start(message).is_none(),
                Err(_) => true,
            }
        })
        .collect();
    assert!(
        refused.is_empty(),
        "device-testing-2: Key::start cannot sign messages of {refused:?} bytes \
         (MESSAGE_BYTES = {MESSAGE_BYTES})"
    );
}

// device-testing-18: the reference signer's parameter module, included the way
// `tests/cache_tag.rs` includes the app's tag module.
#[path = "../../../src/params.rs"]
#[allow(dead_code)]
mod reference_params;

/// device-testing-18: the app's published parameter block equals the reference signer's, byte
/// for byte. Both crates check their block against their own published copy at compile time;
/// this test ties the two copies together, so that a change to one fails here before any
/// emulator run.
#[test]
fn device_testing_18_the_parameter_block_equals_the_reference_signers() {
    assert_eq!(PARAMETER_BLOCK_BYTES, 182, "docs/spec.md: P is 182 bytes");
    assert_eq!(PUBLISHED_PARAMETER_BLOCK, &PARAMETER_BLOCK);
    assert_eq!(PARAMETER_BLOCK[..], reference_params::PARAMETER_BLOCK[..]);
    assert_eq!(KEY_LABEL, reference_params::KEY_LABEL);
}
