//! External API and interoperability tests.
#[cfg(feature = "lite")]
use bonsai::lite;
use zpq_blake2_160 as bonsai;

#[test]
fn the_crate_root_always_verifies_standard_bonsai() {
    let pk = include_bytes!("../vectors/pk.bin");
    let msg = include_bytes!("../vectors/130.msg");
    let sig = include_bytes!("../vectors/130.sig");
    assert!(bonsai::verify(pk, msg, b"", sig));
    assert_eq!(bonsai::PUBLIC_KEY_BYTES, pk.len());
    assert_eq!(bonsai::SIGNATURE_BYTES, sig.len());
    #[cfg(feature = "lite")]
    assert!(!lite::verify(pk, msg, b"", sig));
}

#[cfg(feature = "sign")]
#[test]
fn existing_callers_recover_the_same_standard_key() {
    let restore = || bonsai::SigningKey::from_seed(bonsai::KeyMode::Regular, &mut [1; 40], [3; 20]);
    let prior = restore();
    let restored = restore();
    assert_eq!(prior.public_key(), restored.public_key());
    // The root these inputs gave before Bonsai Lite was added.
    assert_eq!(
        prior.public_key()[20..],
        *b"\xd3\x27\x2c\x23\xa8\x3e\xc4\xd4\x87\x0b\x9f\xf3\x75\xbe\x82\x6a\x9e\xf5\x88\x8d"
    );
    let signature = prior.sign(b"restore", b"wallet").unwrap();
    assert!(restored.sign(b"restore", b"wallet").unwrap() == signature);
    assert!(bonsai::verify(
        &restored.public_key(),
        b"restore",
        b"wallet",
        &signature
    ));
}

#[cfg(feature = "lite")]
#[test]
fn both_ledger_emulator_records_use_the_same_verifier() {
    for record in [
        include_bytes!("fixtures/lite/pruned.bin"),
        include_bytes!("fixtures/lite/unpruned.bin"),
    ] {
        let (pk, rest) = record.split_at(lite::PUBLIC_KEY_BYTES);
        let (msg, sig) = rest.split_at(32);
        assert_eq!(msg, [0x5a; 32]);
        assert_eq!(sig.len(), lite::SIGNATURE_BYTES);
        assert!(lite::verify(pk, msg, b"ZcashT", sig));
        assert!(lite::is_canonical(pk, msg, b"ZcashT", sig));
        assert!(!bonsai::verify(pk, msg, b"ZcashT", sig));
        for (bad_key, bad_msg, bad_ctx, bad_sig) in [
            (&pk[1..], msg, b"ZcashT".as_slice(), sig),
            (pk, msg, b"ZcashT", &sig[1..]),
            (pk, &msg[1..], b"ZcashT", sig),
            (pk, msg, b"ZcashX", sig),
            (pk, msg, &[0; 256], sig),
            (pk, msg, b"ZcashT", rest),
            (rest, msg, b"ZcashT", sig),
        ] {
            assert!(!lite::verify(bad_key, bad_msg, bad_ctx, bad_sig));
        }
        let mut wrong_key = pk.to_vec();
        wrong_key[0] ^= 1;
        assert!(!lite::verify(&wrong_key, msg, b"ZcashT", sig));
        let mut changed = sig.to_vec();
        for offset in 0..sig.len() {
            changed[offset] ^= 1;
            assert!(!lite::verify(pk, msg, b"ZcashT", &changed), "byte {offset}");
            changed[offset] ^= 1;
        }
    }
}

#[cfg(feature = "lite")]
#[test]
fn lite_rejects_an_otherwise_valid_signature_with_nonzero_grind() {
    let (pk, rest) =
        include_bytes!("../vectors/lite/regular-hinoki.bin").split_at(lite::PUBLIC_KEY_BYTES);
    let (msg, valid) = rest.split_at(32);
    // Same signer and inputs, with the first eligible position for grind 1 instead of 0.
    // Changing just the randomizer in a finished signature would also invalidate its proofs.
    let invalid: &[u8; lite::SIGNATURE_BYTES] = include_bytes!("fixtures/lite/nonzero-grind.sig");
    assert!(lite::verify(pk, msg, b"ZcashT", valid));
    assert!(!lite::verify(pk, msg, b"ZcashT", invalid));
}

#[cfg(feature = "lite")]
#[test]
fn the_cli_accepts_only_standard_bonsai_even_with_lite_enabled() {
    use std::{fs, path::Path, process::Command};

    let cli = || Command::new(env!("CARGO_BIN_EXE_verify"));
    let standard = cli()
        .args(["vectors/pk.bin", "vectors/130.msg", "vectors/130.sig"])
        .output()
        .unwrap();
    assert!(standard.status.success());

    let (pk, rest) = include_bytes!("fixtures/lite/pruned.bin").split_at(lite::PUBLIC_KEY_BYTES);
    let (msg, sig) = rest.split_at(32);
    let context = b"ZcashT";
    assert!(lite::verify(pk, msg, context, sig));

    let dir = Path::new(env!("CARGO_TARGET_TMPDIR"));
    let mut command = cli();
    for (name, data) in [
        ("pk", pk),
        ("msg", msg),
        ("sig", sig),
        ("ctx", context.as_slice()),
    ] {
        let path = dir.join(name);
        fs::write(&path, data).unwrap();
        command.arg(path);
    }
    let rejected = command.output().unwrap();
    assert_eq!(rejected.status.code(), Some(1));
    assert_eq!(rejected.stderr, b"Invalid signature.\n");
}
