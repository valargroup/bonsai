//! External API and interoperability tests.
#[cfg(feature = "v2")]
use bonsai::v2;
use zpq_blake2_160::{self as bonsai, v1};

#[test]
fn the_original_api_and_v1_use_the_same_wire_format() {
    let pk = include_bytes!("../vectors/pk.bin");
    let msg = include_bytes!("../vectors/130.msg");
    let sig = include_bytes!("../vectors/130.sig");
    assert!(bonsai::verify(pk, msg, b"", sig));
    assert!(v1::verify(pk, msg, b"", sig));
    assert_eq!(bonsai::SIGNATURE_BYTES, v1::SIGNATURE_BYTES);
    #[cfg(feature = "v2")]
    assert!(!v2::verify(pk, msg, b"", sig));
}

#[cfg(feature = "sign")]
#[test]
fn existing_callers_recover_the_same_standard_key() {
    let prior: bonsai::SigningKey =
        v1::SigningKey::from_seed(bonsai::KeyMode::Regular, &mut [1; 40], [3; 20]);
    let restored = bonsai::SigningKey::from_seed(v1::KeyMode::Regular, &mut [1; 40], [3; 20]);
    assert_eq!(prior.public_key(), restored.public_key());
    assert_eq!(
        prior.sign(b"restore", b"wallet"),
        restored.sign(b"restore", b"wallet")
    );
}

/// Restores a key of `$profile` in each of `$modes` from its stored top leaves. It must sign as the
/// original does. A changed leaf, a missing leaf and another key's public key are refused, and
/// every attempt wipes the secret.
#[cfg(feature = "sign")]
macro_rules! restores_from_top_leaves {
    ($profile:ident, $modes:expr, $secret:expr, $seed:expr) => {
        for mode in $modes {
            let secret = $secret;
            let original = $profile::SigningKey::from_seed(mode, &mut secret.clone(), $seed);
            let public_key = original.public_key();
            let leaves = original.top_leaves();
            let restore = |public_key, leaves| {
                let mut input = secret;
                let restored = $profile::SigningKey::from_seed_and_top_leaves(
                    mode, &mut input, public_key, leaves,
                );
                assert!(input.iter().all(|&byte| byte == 0));
                restored
            };

            let restored = restore(&public_key, leaves).unwrap();
            assert_eq!(restored.public_key(), public_key);
            for message in [b"first", b"other"] {
                assert_eq!(
                    restored.sign(message, b"wallet").unwrap(),
                    original.sign(message, b"wallet").unwrap()
                );
            }

            // Another secret doesn't own these leaves.
            let mut other_secret = secret;
            other_secret[0] ^= 1;
            assert_eq!(
                $profile::SigningKey::from_seed_and_top_leaves(
                    mode,
                    &mut other_secret,
                    &public_key,
                    leaves
                )
                .err(),
                Some(bonsai::Error::TopLeavesMismatch)
            );

            // Only the root check covers the last leaf.
            let mut changed = leaves.to_vec();
            changed.last_mut().unwrap()[0] ^= 1;
            let mut other_key = public_key;
            other_key[public_key.len() - 1] ^= 1;
            for (public_key, leaves) in [
                (&public_key, &changed[..]),
                (&public_key, &leaves[1..]),
                (&public_key, &leaves[..leaves.len() / 2]),
                (&public_key, &[]),
                (&other_key, leaves),
            ] {
                assert_eq!(
                    restore(public_key, leaves).err(),
                    Some(bonsai::Error::TopLeavesMismatch)
                );
            }
        }
    };
}

#[cfg(feature = "sign")]
#[test]
fn restores_a_v1_key_from_its_top_leaves() {
    restores_from_top_leaves!(v1, [bonsai::KeyMode::Regular], [1; 40], [3; 20]);
}

#[cfg(all(feature = "v2", feature = "sign"))]
#[test]
fn restores_a_v2_key_from_its_top_leaves() {
    let modes = [bonsai::KeyMode::Regular, bonsai::KeyMode::Custody];
    restores_from_top_leaves!(v2, modes, [1; 36], [3; 18]);
}

#[cfg(feature = "v2")]
#[test]
fn both_ledger_emulator_records_use_the_same_verifier() {
    for record in [
        include_bytes!("fixtures/v2/pruned.bin"),
        include_bytes!("fixtures/v2/unpruned.bin"),
    ] {
        let (pk, rest) = record.split_at(v2::PUBLIC_KEY_BYTES);
        let (msg, sig) = rest.split_at(32);
        assert_eq!(msg, [0x5a; 32]);
        assert_eq!(sig.len(), v2::SIGNATURE_BYTES);
        assert!(v2::verify(pk, msg, b"ZcashT", sig));
        assert!(v2::is_canonical(pk, msg, b"ZcashT", sig));
        assert!(!v1::verify(pk, msg, b"ZcashT", sig));
        for (bad_key, bad_msg, bad_ctx, bad_sig) in [
            (&pk[1..], msg, b"ZcashT".as_slice(), sig),
            (pk, msg, b"ZcashT", &sig[1..]),
            (pk, &msg[1..], b"ZcashT", sig),
            (pk, msg, b"ZcashX", sig),
            (pk, msg, &[0; 256], sig),
            (pk, msg, b"ZcashT", rest),
            (rest, msg, b"ZcashT", sig),
        ] {
            assert!(!v2::verify(bad_key, bad_msg, bad_ctx, bad_sig));
        }
        let mut wrong_key = pk.to_vec();
        wrong_key[0] ^= 1;
        assert!(!v2::verify(&wrong_key, msg, b"ZcashT", sig));
        let mut changed = sig.to_vec();
        for offset in 0..sig.len() {
            changed[offset] ^= 1;
            assert!(!v2::verify(pk, msg, b"ZcashT", &changed), "byte {offset}");
            changed[offset] ^= 1;
        }
    }
}
