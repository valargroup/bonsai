//! Tests of the checked signer and the checked key generation under the faults of
//! `crate::fault`. The negative controls call the single unchecked computation that only the
//! crate can reach.
use super::*;
use crate::fault::{self, Site};
use crate::params::{FORS_PROOF_BYTES, WOTS_BYTES, WOTS_COUNTER_BYTES};
use std::{collections::BTreeMap, vec::Vec};

const SEEDS: [Node; 3] = [[0x11; N], [0x22; N], [0x33; N]];
const MESSAGE: &[u8] = b"Bonsai checked signing";
/// The bit selector of every fault (see `fault::Flip`).
const BIT: u8 = 5;

fn regular_key() -> SigningKey {
    SigningKey::from_seeds(
        KeyMode::Regular,
        &mut { SEEDS[0] },
        &mut { SEEDS[1] },
        SEEDS[2],
    )
    .unwrap()
}

/// One unchecked build of the key in `mode`.
fn one_build(mode: KeyMode) -> SigningKey {
    SigningKey::build(mode, &SEEDS[0], &SEEDS[1], SEEDS[2], default_workers())
}

/// How often one computation of a signature of [`MESSAGE`] reaches each fault site class.
fn signing_sites(key: &SigningKey) -> BTreeMap<Site, u64> {
    fault::record(|| key.sign_once(MESSAGE)).1
}

#[test]
fn key_generation_wipes_both_inputs_if_the_first_clock_read_panics() {
    let [mut first, mut second, public] = SEEDS;
    let result = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        SigningKey::build_checked(KeyMode::Regular, &mut first, &mut second, public, || {
            panic!("clock failed")
        })
    }));
    assert!(result.is_err());
    assert_eq!(first, [0; N]);
    assert_eq!(second, [0; N]);
}

#[test]
fn checked_calls_give_the_unchecked_key_and_signature_in_both_modes() {
    for mode in [KeyMode::Regular, KeyMode::Custody] {
        let key =
            SigningKey::from_seeds(mode, &mut { SEEDS[0] }, &mut { SEEDS[1] }, SEEDS[2]).unwrap();
        let unchecked = one_build(mode);
        assert_eq!(key.mode(), mode);
        assert_eq!(key.public_key(), unchecked.public_key(), "{mode:?}");
        for message in [&b""[..], MESSAGE, &[0xa5; 52]] {
            let signature = key.sign(message).unwrap();
            assert!(crate::is_canonical(&key.public_key(), message, &signature));
            assert!(
                signature == unchecked.sign_once(message).unwrap(),
                "{mode:?}"
            );
        }
    }
}

#[test]
fn public_sign_withholds_the_signature_if_the_counter_check_fails() {
    let key = regular_key();
    let (result, fired) = fault::inject(Site::CanonicalCounters, 0, BIT, || key.sign(MESSAGE));
    assert!(fired);
    assert_eq!(result.err(), Some(SignError::NotCanonical));
}

/// Each class of fault site that one signature reaches: every kind of F, H and T output that
/// signing computes in each layer, both derived siblings, both decisions of the randomizer
/// search and the digest it accepts, both decisions and the accepted digits of each counter
/// search, and every copy into the signature. One fault in either computation withholds the
/// signature.
#[test]
fn a_fault_in_either_computation_withholds_the_signature() {
    let key = regular_key();
    let sites = signing_sites(&key);
    assert_eq!(sites.len(), 40, "{sites:?}");
    for (&site, &count) in &sites {
        // The middle occurrence falls in the first computation and the last in the second.
        for occurrence in [count / 2, 2 * count - 1] {
            let (result, fired) = fault::inject(site, occurrence, BIT, || key.sign(MESSAGE));
            assert!(fired, "{site:?} at {occurrence}");
            // An accepted randomizer that a regular key must reject selects a leaf outside the
            // live subtrees. That computation fails before it reads a sibling path there.
            let expected = if site == Site::RandomizerSearch(false) {
                SignError::OutsideLiveSubtrees
            } else {
                SignError::Mismatch
            };
            assert_eq!(result.err(), Some(expected), "{site:?} at {occurrence}");
        }
    }
}

/// A skipped randomizer counter makes the signer take the next qualifying randomizer. The
/// signature verifies and selects another position, so verification alone releases it.
/// `a_fault_in_either_computation_withholds_the_signature` shows that the comparison withholds
/// it.
#[test]
fn a_skipped_randomizer_gives_a_valid_signature_at_another_position() {
    let key = regular_key();
    let honest = key.sign_once(MESSAGE).unwrap();
    let (skipped, fired) = fault::inject(Site::RandomizerSearch(true), 0, BIT, || {
        key.sign_once(MESSAGE).unwrap()
    });
    assert!(fired);
    assert!(skipped[..N] != honest[..N]);
    assert!(verify(&key.public_key(), MESSAGE, &skipped));
}

/// The negative control: without the second computation, verification lets faulted
/// signatures through that make a one-time key sign a second value. With the middle occurrence
/// of each class faulted, 16 of the 38 classes outside the randomizer search's decisions do:
/// every class inside the FORS trees and the two lower trees, and a skipped counter in every
/// layer.
#[test]
fn verification_alone_releases_signatures_that_reuse_a_one_time_key() {
    use Site::{Derived, Search, F, H, T};
    let key = regular_key();
    let public_key = key.public_key();
    let honest = key.sign_once(MESSAGE).unwrap();
    let mut released = Vec::new();
    for (&site, &count) in &signing_sites(&key) {
        // A changed decision of the randomizer search changes the position (see
        // `a_skipped_randomizer_gives_a_valid_signature_at_another_position`) or selects one
        // outside the live subtrees.
        if matches!(site, Site::RandomizerSearch(_)) {
            continue;
        }
        let (faulty, fired) =
            fault::inject(site, count / 2, BIT, || key.sign_once(MESSAGE).unwrap());
        assert!(fired, "{site:?}");
        // No other fault site touches the randomizer's computation, so the signature uses the
        // honest one-time keys. If it verifies and differs from the honest signature, one of
        // those keys has signed a second value.
        assert!(faulty[..N] == honest[..N] || site == Site::RandomizerOut);
        if faulty != honest && verify(&public_key, MESSAGE, &faulty) {
            released.push(site);
        }
    }
    let fors = [F(0, 3), F(0, 6), H(0, 3)];
    let lower_trees = (0..TOP_LAYER as u8)
        .flat_map(|layer| [F(layer, 0), F(layer, 5), H(layer, 2), T(layer, 1)])
        .chain((0..TOP_LAYER).map(Derived));
    let skipped_counters = (0..HEIGHTS.len()).map(|layer| Search(layer, true));
    let mut expected: Vec<Site> = fors
        .into_iter()
        .chain(lower_trees)
        .chain(skipped_counters)
        .collect();
    expected.sort();
    assert_eq!(released, expected);
}

#[test]
fn a_changed_key_material_withholds_every_signature() {
    type Corruption = (&'static str, fn(&mut SigningKey));
    let corruptions: [Corruption; 6] = [
        ("SK.seed", |key| key.sk_seed[7] ^= 0x10),
        ("SK.prf", |key| key.sk_prf[3] ^= 0x10),
        ("mode", |key| key.mode = KeyMode::Custody),
        ("public seed of the hashes", |key| {
            key.hashes.pk_seed[0] ^= 1
        }),
        ("public seed of the public key", |key| {
            key.public_key[0] ^= 1
        }),
        ("root", |key| key.public_key[N] ^= 1),
    ];
    for (name, corrupt) in corruptions {
        let mut key = regular_key();
        corrupt(&mut key);
        assert_eq!(
            key.sign(MESSAGE).err(),
            Some(SignError::KeyMaterialChanged),
            "{name}"
        );
    }

    // A flipped bit of SK.prf changes the derived siblings of both lower trees. Both
    // computations agree on a signature that verifies, and the top one-time key signs another
    // value than it should. Only the key-material check withholds it.
    let mut key = regular_key();
    key.sk_prf[3] ^= 0x10;
    let signature = key.sign_once(MESSAGE).unwrap();
    assert!(signature == key.sign_once(MESSAGE).unwrap());
    assert!(verify(&key.public_key(), MESSAGE, &signature));
    assert!(signature != regular_key().sign_once(MESSAGE).unwrap());
}

/// The key material can change during a call, after the first key-material check has passed. A
/// fault that passes that check on a changed key stands for this. Both computations agree on
/// the changed value, so only the second check or verification can withhold the signature.
/// With a flipped bit of SK.prf the signature verifies (see
/// `a_changed_key_material_withholds_every_signature`), so only the second check withholds it.
/// The other changes give a signature that does not verify, but release-9 accepts verification
/// as the catch for a top-tree node only, so the second check runs before verification. The
/// mode is left out: a regular key in custody mode selects a position outside its live subtrees.
#[test]
fn the_second_key_material_check_withholds_a_change_the_first_missed() {
    type Corruption = (&'static str, fn(&mut SigningKey));
    let corruptions: [Corruption; 7] = [
        ("SK.seed", |key| key.sk_seed[7] ^= 0x10),
        ("SK.prf", |key| key.sk_prf[3] ^= 0x10),
        ("public seed of the hashes", |key| {
            key.hashes.pk_seed[0] ^= 1
        }),
        ("public seed of the public key", |key| {
            key.public_key[0] ^= 1
        }),
        ("root", |key| key.public_key[N] ^= 1),
        ("state of F and H", |key| {
            key.hashes
                .take_states(&Hashes::new(&[0x44; N]), true, false)
        }),
        ("state of T", |key| {
            key.hashes
                .take_states(&Hashes::new(&[0x44; N]), false, true)
        }),
    ];
    for (name, corrupt) in corruptions {
        let mut key = regular_key();
        corrupt(&mut key);
        // Occurrence 0 is the check before the two computations.
        let (result, fired) = fault::inject(Site::KeyMaterialCheck, 0, BIT, || key.sign(MESSAGE));
        assert!(fired, "{name}");
        assert_eq!(result.err(), Some(SignError::KeyMaterialChanged), "{name}");
    }
}

/// The leaf of the top tree that a signature of `message` selects.
fn top_leaf(key: &SigningKey, message: &[u8]) -> usize {
    let (_, digest, _) = key.randomizer(message).unwrap();
    let tree = (0..TOP_LAYER).fold(digest.index, |index, layer| {
        Position::new(layer, index).tree
    });
    Position::new(TOP_LAYER, tree).leaf as usize
}

/// Both computations read the top tree from key generation, and the key-material digest does
/// not cover it. A changed node on the signature's path changes only that sibling in the
/// signature, so no one-time key signs a second value, and the verifier rebuilds another root
/// from the path. Only the verification step withholds that signature. Every other node,
/// including the selected leaf and the root, stays out of the signature, so changing all of them
/// leaves the honest signature. Both modes behave alike.
#[test]
fn a_changed_top_tree_node_withholds_the_signature_or_stays_out_of_it() {
    for mode in [KeyMode::Regular, KeyMode::Custody] {
        let mut key = one_build(mode);
        let honest = key.sign_once(MESSAGE).unwrap();
        let leaf = top_leaf(&key, MESSAGE);
        let root_height = key.top.len() - 1;
        let flip_off_path = |key: &mut SigningKey| {
            for (height, nodes) in key.top.iter_mut().enumerate() {
                for (index, node) in nodes.iter_mut().enumerate() {
                    if height == root_height || index != (leaf >> height) ^ 1 {
                        node[0] ^= 1;
                    }
                }
            }
        };
        flip_off_path(&mut key);
        assert!(key.sign(MESSAGE) == Ok(honest), "{mode:?}");
        flip_off_path(&mut key);

        let top_path = SIGNATURE_BYTES - HEIGHTS[TOP_LAYER] * N;
        // The lowest sibling, and the highest, which a regular key derives.
        for height in [0, root_height - 1] {
            let sibling = (leaf >> height) ^ 1;
            key.top[height][sibling][0] ^= 1;
            assert_eq!(
                key.sign(MESSAGE).err(),
                Some(SignError::DoesNotVerify),
                "{mode:?}, height {height}"
            );
            let faulty = key.sign_once(MESSAGE).unwrap();
            assert!(!verify(&key.public_key(), MESSAGE, &faulty));
            let at = top_path + height * N;
            assert!(faulty[..at] == honest[..at], "{mode:?}, height {height}");
            assert!(faulty[at..at + N] != honest[at..at + N]);
            assert!(
                faulty[at + N..] == honest[at + N..],
                "{mode:?}, height {height}"
            );
            key.top[height][sibling][0] ^= 1;
        }
    }
}

/// Both computations also read the hash states that key generation prepared from the public
/// seed. The key-material digest covers them, so a changed state of F and H, or of T, withholds
/// every signature at the first key-material check, in both modes. Verification alone would also
/// catch the change, because the verifier prepares its own states.
#[test]
fn a_changed_hash_state_withholds_every_signature() {
    let other = Hashes::new(&[0x44; N]);
    let intact = Hashes::new(&SEEDS[2]);
    for mode in [KeyMode::Regular, KeyMode::Custody] {
        let mut key = one_build(mode);
        for (short, long) in [(true, false), (false, true)] {
            key.hashes.take_states(&other, short, long);
            assert_eq!(
                key.sign(MESSAGE).err(),
                Some(SignError::KeyMaterialChanged),
                "{mode:?}, F and H state changed: {short}, T state changed: {long}"
            );
            let faulty = key.sign_once(MESSAGE).unwrap();
            assert!(!verify(&key.public_key(), MESSAGE, &faulty), "{mode:?}");
            key.hashes.take_states(&intact, true, true);
        }
    }
}

/// Each class of fault site that key generation reaches: the derived secret seeds, and the F, H
/// and T outputs and the derived siblings of the top tree.
#[test]
fn a_fault_in_key_generation_withholds_the_key() {
    let regular_build = || one_build(KeyMode::Regular);
    let honest = regular_build().public_key();
    let sites = fault::record(regular_build).1;
    assert_eq!(
        sites.keys().copied().collect::<Vec<_>>(),
        [
            Site::Secret,
            Site::F(2, 0),
            Site::F(2, 5),
            Site::H(2, 2),
            Site::T(2, 1),
            Site::Derived(2)
        ]
    );
    let checked = || {
        SigningKey::from_seeds(
            KeyMode::Regular,
            &mut { SEEDS[0] },
            &mut { SEEDS[1] },
            SEEDS[2],
        )
    };
    for (&site, &count) in &sites {
        // The middle occurrence falls in the first build and the last in the second.
        for occurrence in [count / 2, 2 * count - 1] {
            let (result, fired) = fault::inject(site, occurrence, BIT, checked);
            assert!(fired, "{site:?} at {occurrence}");
            assert_eq!(
                result.err(),
                Some(SignError::Mismatch),
                "{site:?} at {occurrence}"
            );
        }
        // One build alone gives another public key. After a restart the signer derives the
        // honest key again, which cannot sign for it.
        let (faulty, fired) = fault::inject(site, count / 2, BIT, regular_build);
        assert!(fired, "{site:?}");
        assert_ne!(faulty.public_key(), honest, "{site:?}");
    }

    // A custody key's top tree does not depend on SK.prf, so a wrong SK.prf (the second
    // occurrence of `Secret`) leaves the public key unchanged. Only the comparison of the
    // key-material digests withholds that key.
    let custody = || one_build(KeyMode::Custody);
    let (faulty, fired) = fault::inject(Site::Secret, 1, BIT, custody);
    assert!(fired);
    assert_eq!(faulty.public_key(), custody().public_key());
    assert_ne!(faulty.key_digest, custody().key_digest);
    let (result, fired) = fault::inject(Site::Secret, 1, BIT, || {
        SigningKey::from_seeds(
            KeyMode::Custody,
            &mut { SEEDS[0] },
            &mut { SEEDS[1] },
            SEEDS[2],
        )
    });
    assert!(fired);
    assert_eq!(result.err(), Some(SignError::Mismatch));
}

/// The fault hook taps each derived secret seed as the key keeps it, so a flip at any bit the
/// hook can select changes one bit of that seed and nothing else. A tap of the whole BLAKE2b tag
/// would lose the flips that land in the tag bytes the derivation discards.
#[test]
fn a_secret_fault_at_any_bit_changes_the_derived_seed() {
    let derive = || derive_secrets(&SEEDS[0], &SEEDS[1], KeyMode::Regular);
    let (sk_seed, sk_prf) = derive();
    let flipped_bits = |faulty: &Node, honest: &Node| -> u32 {
        faulty
            .iter()
            .zip(honest)
            .map(|(a, b)| (a ^ b).count_ones())
            .sum()
    };
    for bit in 0..=u8::MAX {
        // Occurrence 0 derives SK.seed and occurrence 1 derives SK.prf. The fault flips one bit
        // of the secret it reaches and leaves the other secret honest.
        for (occurrence, expected) in [(0, [1, 0]), (1, [0, 1])] {
            let ((faulty_seed, faulty_prf), fired) =
                fault::inject(Site::Secret, occurrence, bit, derive);
            assert!(fired);
            assert_eq!(
                [
                    flipped_bits(&faulty_seed, &sk_seed),
                    flipped_bits(&faulty_prf, &sk_prf)
                ],
                expected,
                "occurrence {occurrence}, bit {bit}"
            );
        }
    }
}

/// The fault hook taps the digits of each accepted counter as the one-time signature uses them,
/// so a flip at any bit the hook can select changes one digit: the counter stays, and exactly
/// one chain value differs from the honest one, in every layer. A tap of a bit that no digit
/// reads, such as the leading bit that must be clear, would leave the signature honest.
#[test]
fn a_digits_fault_at_any_bit_changes_one_chain_value() {
    let key = regular_key();
    let one_time_signature = |layer: usize| {
        let mut out = Vec::new();
        let sum_ok = |clear, sum| honest_counter(layer, clear, sum);
        let position = Position::new(layer, 0);
        key.wots_sign(
            position,
            &[0x5a; N],
            sum_ok,
            &mut out,
            &mut Stopwatch::off(),
        )
        .unwrap();
        out
    };
    for layer in 0..HEIGHTS.len() {
        let honest = one_time_signature(layer);
        for bit in 0..=u8::MAX {
            let (faulty, fired) =
                fault::inject(Site::Digits(layer), 0, bit, || one_time_signature(layer));
            assert!(fired);
            let (counter, chains) = faulty.split_at(WOTS_COUNTER_BYTES);
            assert!(
                counter == &honest[..WOTS_COUNTER_BYTES],
                "layer {layer}, bit {bit}"
            );
            let changed = chains
                .chunks_exact(N)
                .zip(honest[WOTS_COUNTER_BYTES..].chunks_exact(N))
                .filter(|(faulty, honest)| faulty != honest)
                .count();
            assert_eq!(changed, 1, "layer {layer}, bit {bit}");
        }
    }
}

#[test]
fn an_exhausted_search_returns_an_error_and_no_signature() {
    let key = regular_key();
    let honest = key.sign(MESSAGE).unwrap();
    // The first counter that succeeds in each search.
    let (_, _, tries) = key.randomizer(MESSAGE).unwrap();
    let mut searches = vec![(SignError::RandomizerExhausted, tries - 1)];
    let mut at = N + FORS_TREES * FORS_PROOF_BYTES;
    for (layer, height) in HEIGHTS.into_iter().enumerate() {
        let counter = u32::from_be_bytes(honest[at..at + 4].try_into().unwrap());
        searches.push((SignError::CounterExhausted { layer }, counter));
        at += WOTS_BYTES + height * N;
    }
    for (exhausted, first) in searches {
        assert!(first > 0, "{exhausted:?}");
        let result = fault::bounded(exhausted, 0..=first - 1, || key.sign(MESSAGE));
        assert_eq!(result.err(), Some(exhausted));
        let result = fault::bounded(exhausted, 0..=first, || key.sign(MESSAGE));
        assert!(result == Ok(honest), "{exhausted:?}");
    }
    // Each search stops after the last 32-bit counter. Neither of the last two counters
    // succeeds for this key and message.
    let searches = [SignError::RandomizerExhausted]
        .into_iter()
        .chain((0..HEIGHTS.len()).map(|layer| SignError::CounterExhausted { layer }));
    for exhausted in searches {
        let result = fault::bounded(exhausted, u32::MAX - 1..=u32::MAX, || key.sign(MESSAGE));
        assert_eq!(result.err(), Some(exhausted));
    }
}
