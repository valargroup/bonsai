use super::{is_canonical, params::*, verify, KeyMode, SigningKey};

#[test]
fn compact_addresses_cover_the_last_tree_leaf_and_chain() {
    use super::hash::{Kind, Position};

    let bottom = Position::new(0, (1 << TOTAL_HEIGHT) - 1);
    let last = FORS_CHILDREN.pow(FORS_HEIGHT as u32) - 1;
    let last_fors_leaf = super::fors::node_index(FORS_TREES - 1, 0, last as u32);
    assert_eq!(
        bottom.fors_node(0, last_fors_leaf),
        [0x30, 0x07, 0xff, 0x01, 0xff, 0, 0, 0, 0xf8, 0x8a]
    );
    let top = Position::new(1, bottom.tree);
    assert_eq!(
        top.address(Kind::WotsSecret, [top.leaf, WOTS_CHAINS as u32 - 1, 0]),
        [0x51, 0, 0, 0x07, 0xff, 0x8f, 0, 0, 0, 0]
    );
    assert_eq!(top.tree_node(11, 0), [0x21, 0, 0, 0, 0, 11, 0, 0, 0, 0]);
}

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
