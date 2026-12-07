//! Positions, FORS index edges and the digit search at counter boundaries (scheme-testing-14,
//! -16). Expected values are derived by hand from the ZIP: heights 8, 8 and 16 bottom first,
//! live heights 7, 7 and 9, and the digit hash formula.
use super::reference_vectors::{build, inputs, kat, unhex};
use super::{counting_custody_key, counting_inputs, hex};
use crate::hash::{message_digest, Hashes, Position};
use crate::params::{N, PRUNED_POSITION_BITS, WOTS_LABEL};
use crate::{verify, wots, KeyMode};
use blake2::{Blake2s256, Digest};
use sha2::Sha256;
use std::collections::BTreeSet;

/// The (tree, leaf) of each layer, bottom first.
type Layers = [(u32, u32); 3];

/// The (tree, leaf) of each layer, bottom first, as the signer and verifier walk up.
fn split(position: u32) -> Layers {
    let bottom = Position::new(0, position);
    let middle = Position::new(1, bottom.tree);
    let top = Position::new(2, middle.tree);
    [
        (bottom.tree, bottom.leaf),
        (middle.tree, middle.leaf),
        (top.tree, top.leaf),
    ]
}

/// A regular key signs at a position only when the mask of pruned bits is clear.
fn live(position: u32) -> bool {
    position & PRUNED_POSITION_BITS == 0
}

/// scheme-testing-14: positions split into the hand-derived (tree, leaf) of each layer, and
/// a position is live exactly when its leaves stay below 128, 128 and 512.
#[test]
fn positions_split_into_hand_derived_trees_and_leaves() {
    #[rustfmt::skip]
    let table: [(u32, Layers, bool); 13] = [
        (0, [(0, 0), (0, 0), (0, 0)], true),
        (0x7F, [(0, 0x7F), (0, 0), (0, 0)], true),
        (0x80, [(0, 0x80), (0, 0), (0, 0)], false),
        (0xFF, [(0, 0xFF), (0, 0), (0, 0)], false),
        (0x100, [(1, 0), (0, 1), (0, 0)], true),
        (0x7FFF, [(0x7F, 0xFF), (0, 0x7F), (0, 0)], false),
        (0x8000, [(0x80, 0), (0, 0x80), (0, 0)], false),
        (0x00FF_FFFF, [(0xFFFF, 0xFF), (0xFF, 0xFF), (0, 0xFF)], false),
        (0x01FF_7F7F, [(0x01_FF7F, 0x7F), (0x01FF, 0x7F), (0, 0x1FF)], true),
        (0x0200_0000, [(0x02_0000, 0), (0x0200, 0), (0, 0x200)], false),
        (0x8000_0000, [(0x80_0000, 0), (0x8000, 0), (0, 0x8000)], false),
        (0xFE00_8080, [(0xFE_0080, 0x80), (0xFE00, 0x80), (0, 0xFE00)], false),
        (0xFFFF_FFFF, [(0xFF_FFFF, 0xFF), (0xFFFF, 0xFF), (0, 0xFFFF)], false),
    ];
    for (position, layers, expected_live) in table {
        assert_eq!(split(position), layers, "position {position:#x}");
        assert_eq!(live(position), expected_live, "position {position:#x}");
    }
}

fn live_by_leaves(position: u32) -> bool {
    let [(_, bottom), (_, middle), (top_tree, top)] = split(position);
    bottom < 128 && middle < 128 && top < 512 && top_tree == 0
}

/// scheme-testing-14: the mask agrees with the leaf rule at every bit boundary.
#[test]
fn the_live_mask_equals_the_leaf_rule_at_bit_boundaries() {
    for bit in 0..32 {
        for position in [
            1u32 << bit,
            (1u32 << bit) - 1,
            !(1u32 << bit),
            u32::MAX >> bit,
        ] {
            assert_eq!(live(position), live_by_leaves(position), "{position:#x}");
        }
    }
}

/// scheme-testing-14: the mask agrees with the leaf rule at all 2^32 positions.
#[cfg(bonsai_scheduled)]
#[test]
fn scheduled_the_live_mask_equals_the_leaf_rule_everywhere() {
    for position in 0..=u32::MAX {
        assert_eq!(live(position), live_by_leaves(position), "{position:#x}");
    }
}

/// scheme-testing-14: honest signatures whose digest selects leaf 0 or 1,023 in FORS tree 0
/// or 17 sign and verify in both profiles. `host/generate_vectors.py` finds the messages.
#[test]
fn fors_index_edges_sign_and_verify_in_both_profiles() {
    let counting = counting_inputs();
    let regular = build((KeyMode::Regular as u8, counting.secret, counting.pk_seed));
    let mut seen = BTreeSet::new();
    for entry in kat()["signatures"].as_array().unwrap() {
        let Some(edge) = entry.get("fors_edge") else {
            continue;
        };
        let (tree, leaf) = (
            edge["tree"].as_u64().unwrap(),
            edge["leaf"].as_u64().unwrap(),
        );
        let (mode, secret, pk_seed) = inputs(entry);
        assert_eq!((secret, pk_seed), (counting.secret, counting.pk_seed));
        let key = if mode == KeyMode::Custody as u8 {
            counting_custody_key()
        } else {
            &regular
        };
        let message = unhex(&entry["message"]);
        let signature = key.sign(&message);
        assert!(verify(&key.public_key(), &message, &signature));
        assert_eq!(hex(&Sha256::digest(signature)), entry["signature_sha256"]);
        let randomizer = signature[..N].try_into().unwrap();
        let digest = message_digest(&randomizer, &key.public_key(), &message);
        assert_eq!(u64::from(digest.fors_leaves[tree as usize]), leaf);
        seen.insert((mode, tree, leaf));
    }
    let expected: BTreeSet<_> = [0u8, 1]
        .into_iter()
        .flat_map(|mode| [0, 17].map(|tree| (mode, tree)))
        .flat_map(|(mode, tree)| [0, 1023].map(|leaf| (mode, tree, leaf)))
        .collect();
    assert_eq!(seen, expected);
}

/// scheme-testing-16: the signer's prepared digit search equals a one-shot BLAKE2s of
/// digitLabel || S || A || V || be32(counter) at counter boundaries in each layer.
#[test]
fn digit_search_equals_one_shot_hashing_at_counter_boundaries() {
    let seed = [0x5a; N];
    let hashes = Hashes::new(&seed);
    let node: [u8; N] = core::array::from_fn(|i| (i * 17) as u8);
    for (layer, index) in [(0, 0x0123_4567), (1, 0x12_3456), (2, 0xabcd)] {
        let key = Position::new(layer, index);
        // "Addresses": layer, be64(tree), type 0, be32(leaf), then two zero words.
        let mut address = std::vec![layer as u8];
        address.extend(u64::from(key.tree).to_be_bytes());
        address.push(0);
        address.extend(key.leaf.to_be_bytes());
        address.extend([0; 8]);
        let search = wots::DigitSearch::new(&seed, key, &node);
        for counter in [
            0u32,
            1,
            255,
            256,
            65_535,
            65_536,
            (1 << 24) - 1,
            1 << 24,
            (1 << 31) - 1,
            1 << 31,
            u32::MAX - 1,
            u32::MAX,
        ] {
            let counter = counter.to_be_bytes();
            let digest = Blake2s256::new()
                .chain_update(WOTS_LABEL)
                .chain_update(seed)
                .chain_update(&address)
                .chain_update(node)
                .chain_update(counter)
                .finalize();
            let expected: [u32; 53] = core::array::from_fn(|chain| {
                (0..3).fold(0, |value, weight| {
                    let bit = 1 + 3 * chain + weight;
                    value << 1 | u32::from(digest[bit / 8] >> (7 - bit % 8) & 1)
                })
            });
            let clear = digest[0] < 0x80;
            let (search_clear, sum, words) = search.try_counter(&counter);
            assert_eq!(
                (search_clear, sum, wots::digits_from_words(&words)),
                (clear, expected.iter().sum(), expected),
                "layer {layer}, counter {counter:?}"
            );
            assert_eq!(
                wots::digits(&hashes, key, &node, &counter),
                (clear, expected)
            );
        }
    }
}
