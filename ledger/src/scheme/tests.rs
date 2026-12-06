//! Host tests of the signer against the reference signer. Only `ledger/host-test` builds them.
use super::*;
use crate::fixture;
use zpq_sha2_160::{KeyMode, SigningKey};

/// Fixture key 0 as the device sets it up, and the reference signer's key from the same seeds.
fn fixture_keys() -> (Key, SigningKey) {
    let [first, second, pk_seed] = [5, 6, 7].map(|role| fixture::seed(role, 0));
    let mut setup = KeySetup::new(first, second, pk_seed);
    while setup.next_leaves(&mut [0; 12 * N]) != 0 {}
    let reference = SigningKey::from_seeds(KeyMode::Regular, first, second, pk_seed);
    (setup.finish().unwrap(), reference)
}

/// The first 31 bytes of the message digest, computed from its definition: SHA-512 of the
/// digest label, the randomizer, the public seed, the first stage and four zero bytes, where the
/// first stage is SHA-512 of the message label, the randomizer, the public key and the message.
fn digest_by_definition(randomizer: &[u8], public_key: &[u8], message: &[u8]) -> [u8; 31] {
    let first = Sha512::new()
        .chain_update(MESSAGE_LABEL)
        .chain_update(randomizer)
        .chain_update(public_key)
        .chain_update(message)
        .finalize();
    let digest = Sha512::new()
        .chain_update(DIGEST_LABEL)
        .chain_update(randomizer)
        .chain_update(&public_key[..N])
        .chain_update(first)
        .chain_update([0u8; 4])
        .finalize();
    digest[..31].try_into().unwrap()
}

/// The randomizer search hashes a message of up to 31 bytes in one first-stage block and a
/// longer one in two. Every length up to the limit, the 52 and 55 bytes Zcash signs among them,
/// must give the reference signer's randomizer.
#[test]
fn finds_the_reference_randomizer_for_every_message_length() {
    let (key, reference) = fixture_keys();
    assert_eq!(key.public_key(), reference.public_key());
    for length in 0..=MAX_MESSAGE_BYTES {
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
        assert!(key.start(&message).is_some(), "{length}-byte message");
    }
    let too_long = [0; MAX_MESSAGE_BYTES + 1];
    assert!(find_randomizer(&key.sk_prf.0, &key.pk_seed.0, &key.root.0, &too_long).is_none());
    assert!(key.start(&too_long).is_none());
}
