use super::{is_canonical, params::*, verify, KeyMode, SigningKey};

#[test]
fn pruning_limits_the_built_tree_and_verification_checks_the_final_root() {
    let mut key = SigningKey::from_seed(KeyMode::Regular, &mut [0x94; 2 * N], [0x25; N]);
    assert_eq!(key.top_levels()[0].len(), 1 << LIVE_HEIGHT);
    let mut wrong = key.public_key();
    wrong[N] ^= 1;
    let signature = key.sign_as(wrong, b"root", b"test");
    assert!(!verify(&wrong, b"root", b"test", &signature));
}

#[test]
fn a_later_qualifying_counter_is_valid_but_not_canonical() {
    let key = SigningKey::from_seed(KeyMode::Regular, &mut [0x95; 2 * N], [0x26; N]);
    let skipped = core::cell::Cell::new(false);
    let signature = key.sign_with(b"counter", b"test", |layer, clear, sum| {
        clear && sum == WOTS_DIGIT_SUM && (layer != 0 || skipped.replace(true))
    });
    assert!(verify(&key.public_key(), b"counter", b"test", &signature));
    assert!(!is_canonical(
        &key.public_key(),
        b"counter",
        b"test",
        &signature
    ));
}

/// `tests/zeroize.rs` searches freed memory for these seeds and reads them from this file, so
/// they must stay the seeds the signer derives.
#[test]
fn the_wipe_test_searches_for_the_seeds_the_signer_derives() {
    let hex = |bytes: &[u8]| -> std::string::String {
        bytes
            .iter()
            .map(|byte| std::format!("{byte:02x}"))
            .collect()
    };
    for (mode, seed, prf) in [
        (
            KeyMode::Regular,
            "ee228aec2f7915d7e3aa680522b7a7d83774",
            "5a243aaa0571caa462da44393210c6fcaae5",
        ),
        (
            KeyMode::Custody,
            "d06b20f580744a555d508e434a6c473d376e",
            "55ffbb57c10ea0a0d76b0e8e97fff32810cf",
        ),
    ] {
        let secret = core::array::from_fn(|i| i as u8);
        let (sk_seed, sk_prf) = super::sign::derive_secrets(&secret, mode);
        assert_eq!(
            (hex(&sk_seed[..]), hex(&sk_prf[..])),
            (seed.into(), prf.into())
        );
    }
}

#[cfg(feature = "trace")]
#[test]
fn tracing_keeps_the_same_signature_and_reports_two_layers() {
    let key = SigningKey::from_seed(KeyMode::Regular, &mut [4; 2 * N], [5; N]);
    let mut ticks = 0;
    let (sig, trace) = key
        .sign_traced(b"timing", b"", &mut || {
            ticks += 1;
            ticks
        })
        .unwrap();
    assert_eq!(trace.lower_trees.len(), 1);
    assert_eq!(trace.wots_tries.len(), 2);
    assert!(trace.wots_tries.iter().all(|&count| count > 0));
    assert!(sig == key.sign(b"timing", b"").unwrap());
}
