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

#[cfg(feature = "v2")]
#[test]
fn three_child_fors_rejects_the_original_binary_ledger_records() {
    for record in [
        include_bytes!("fixtures/v2/pruned.bin"),
        include_bytes!("fixtures/v2/unpruned.bin"),
    ] {
        let (pk, rest) = record.split_at(v2::PUBLIC_KEY_BYTES);
        let (msg, sig) = rest.split_at(32);
        assert_ne!(sig.len(), v2::SIGNATURE_BYTES);
        assert!(!v2::verify(pk, msg, b"ZcashT", sig));
    }
}

#[cfg(feature = "v2")]
#[test]
fn both_compact_address_modes_use_the_same_verifier() {
    for record in [
        include_bytes!("../vectors/v2/regular-hinoki.bin"),
        include_bytes!("../vectors/v2/custody-hinoki.bin"),
        include_bytes!("fixtures/v2/ledger.bin"),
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
