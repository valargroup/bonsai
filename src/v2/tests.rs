use super::{is_canonical, params::*, verify, Error, KeyMode, SigningKey};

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

/// A key restored from its stored top leaves signs exactly as the original. A changed leaf, a
/// missing leaf, or another key's public key and leaves are refused.
#[test]
fn restoring_from_top_leaves_gives_the_same_key() {
    let secret = [0x96; 2 * N];
    let original = SigningKey::from_seed(KeyMode::Regular, &mut secret.clone(), [0x27; N]);
    let public_key = original.public_key();
    let leaves = original.top_leaves().to_vec();
    assert_eq!(leaves.len(), 1 << LIVE_HEIGHT);
    let restore = |public_key: &[u8; PUBLIC_KEY_BYTES], leaves: &[[u8; N]]| {
        let mut input = secret;
        let restored =
            SigningKey::from_seed_and_top_leaves(KeyMode::Regular, &mut input, public_key, leaves);
        assert_eq!(input, [0; 2 * N]);
        restored
    };

    let restored = restore(&public_key, &leaves).unwrap();
    assert_eq!(restored.public_key(), public_key);
    assert_eq!(restored.top_levels(), original.top_levels());
    assert_eq!(
        restored.sign(b"restore", b"test"),
        original.sign(b"restore", b"test")
    );

    let mut changed = leaves.clone();
    changed[0][0] ^= 1;
    let other = SigningKey::from_seed(KeyMode::Regular, &mut [0x97; 2 * N], [0x27; N]);
    for (public_key, leaves) in [
        (&public_key, &changed[..]),
        (&public_key, &leaves[1..]),
        (&other.public_key(), other.top_leaves()),
    ] {
        assert_eq!(
            restore(public_key, leaves).err(),
            Some(Error::TopLeavesMismatch)
        );
    }
}
