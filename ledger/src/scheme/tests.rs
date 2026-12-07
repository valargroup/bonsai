//! Host tests of the signer against the reference signer. Only `ledger/host-test` builds them.
use super::*;
use crate::fixture;
use zpq_blake2_160::{KeyMode, SigningKey};

impl Key {
    /// SK.seed and SK.prf, for tests that look for them in memory.
    pub(crate) fn secret_seeds(&self) -> [[u8; N]; 2] {
        [self.sk_seed.0, self.sk_prf.0]
    }
}

impl KeySetup {
    /// SK.seed and SK.prf of the key being set up, for tests that look for them in memory.
    pub(crate) fn secret_seeds(&self) -> [[u8; N]; 2] {
        self.key.secret_seeds()
    }
}

/// Fixture key 0 as the device sets it up, and the reference signer's key from the same seeds.
fn fixture_keys() -> (KeySetup, SigningKey) {
    let [mut first, mut second, pk_seed] = [5, 6, 7].map(|role| fixture::seed(role, 0));
    let mut setup = KeySetup::new(first, second, pk_seed);
    while setup.next_leaves(&mut [0; 12 * N]) != 0 {}
    let reference =
        SigningKey::from_seeds(KeyMode::Regular, &mut first, &mut second, pk_seed).unwrap();
    (setup, reference)
}

/// The first 31 bytes of the message digest, computed from its definition: BLAKE2b-512 of the
/// digest label, the randomizer, the public seed, the first stage and four zero bytes, where the
/// first stage is BLAKE2b-512 of the message label, the randomizer, the public key and the
/// message.
fn digest_by_definition(randomizer: &[u8], public_key: &[u8], message: &[u8]) -> [u8; 31] {
    let first = Blake2b512::new()
        .chain_update(MESSAGE_LABEL)
        .chain_update(randomizer)
        .chain_update(public_key)
        .chain_update(message)
        .finalize();
    let digest = Blake2b512::new()
        .chain_update(DIGEST_LABEL)
        .chain_update(randomizer)
        .chain_update(&public_key[..N])
        .chain_update(first)
        .chain_update([0u8; 4])
        .finalize();
    digest[..31].try_into().unwrap()
}

/// Every message length up to the limit, the 52 and 55 bytes Zcash signs among them, must give
/// the reference signer's randomizer.
#[test]
fn finds_the_reference_randomizer_for_every_message_length() {
    let (setup, reference) = fixture_keys();
    let key = setup.key().unwrap();
    assert_eq!(key.public_key(), reference.public_key());
    for length in 0..=MAX_MESSAGE_BYTES {
        let message: Vec<u8> = (0..length).map(|i| (7 * i + length) as u8).collect();
        let expected = reference.sign(&message).unwrap();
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
    assert!(key.start(&[0; MAX_MESSAGE_BYTES + 1]).is_none());
}

/// Drops `value` in place and returns what `read` then finds in its memory.
fn after_drop<T, R>(value: T, read: impl Fn(*const T) -> R) -> R {
    let mut slot = core::mem::MaybeUninit::new(value);
    // SAFETY: `slot` holds an initialized value, which is dropped once and not used again.
    unsafe { slot.assume_init_drop() };
    read(slot.as_ptr())
}

#[test]
fn dropping_a_key_wipes_its_secret_seeds() {
    let key = Key {
        sk_seed: Array([1; N]),
        sk_prf: Array([2; N]),
        pk_seed: Array([3; N]),
        root: Array([4; N]),
        hash: TreeHash::new(&[3; N]),
    };
    // SAFETY: the drop writes the fields and frees nothing, so their bytes stay initialized.
    let read = |key: *const Key| unsafe {
        [
            core::ptr::addr_of!((*key).sk_seed).read(),
            core::ptr::addr_of!((*key).sk_prf).read(),
            core::ptr::addr_of!((*key).pk_seed).read(),
        ]
    };
    assert_eq!(read(&key), [[1; N], [2; N], [3; N]].map(Array));
    assert_eq!(after_drop(key, read), [[0; N], [0; N], [3; N]].map(Array));
}
