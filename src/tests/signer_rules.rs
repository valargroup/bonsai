//! Signer rules: worker counts, one value per one-time key, FORS position reuse, secret
//! derivation, derived siblings, forced positions, search rates and the escalation that a
//! broken one-time key allows (scheme-testing-27, -30, -31, -33, -35 to -37, -39).
use super::reference_vectors::layer_offset;
use super::{counting_custody_key, counting_inputs, counting_regular_key, trace};
use crate::hash::Position;
use crate::params::{
    HEIGHTS, LIVE_HEIGHTS, N, PRUNED_NODE_LABEL, PRUNED_POSITION_BITS, SIGNATURE_BYTES, WOTS_BYTES,
};
use crate::sign::{derive_secrets, ANY_POSITION};
#[cfg(bonsai_scheduled)]
use crate::{
    hash::Hashes,
    params::{WOTS_CHAINS, WOTS_COUNTER_BYTES, WOTS_DIGIT_SUM},
    wots,
};
use crate::{verify, KeyMode, SigningKey};
use blake2::{digest::Mac, Blake2bMac512};
use std::collections::{BTreeMap, BTreeSet};
use std::vec::Vec;

fn numbered(number: u32) -> Vec<u8> {
    let mut message = b"signer rules ".to_vec();
    message.extend(number.to_be_bytes());
    message
}

/// The key position of each layer for a hypertree index.
fn positions(index: u32) -> [Position; 3] {
    let bottom = Position::new(0, index);
    let middle = Position::new(1, bottom.tree);
    [bottom, middle, Position::new(2, middle.tree)]
}

/// scheme-testing-27: worker count is not an input to key generation.
#[cfg(bonsai_scheduled)]
#[test]
fn scheduled_custody_keys_built_with_any_worker_count_agree() {
    let inputs = counting_inputs();
    let reference = counting_custody_key();
    for workers in [1, 2, 3, 64] {
        let key = SigningKey::build(KeyMode::Custody, inputs.secret, inputs.pk_seed, workers);
        assert_eq!(
            key.public_key(),
            reference.public_key(),
            "{workers} workers"
        );
        assert!(
            key.top_levels() == reference.top_levels(),
            "{workers} workers"
        );
    }
}

/// scheme-testing-30: of 513 messages, two share a top leaf by pigeonhole over the 512 live top
/// leaves, and their signatures carry the same top-layer counter, chains and path.
#[test]
fn two_messages_at_one_top_leaf_share_the_top_layer() {
    let key = counting_regular_key();
    let mut by_leaf: BTreeMap<u32, u32> = BTreeMap::new();
    let (first, second) = (0..513)
        .find_map(|number| {
            let top_leaf = key.chosen(&numbered(number)).1 >> 16;
            by_leaf
                .insert(top_leaf, number)
                .map(|earlier| (earlier, number))
        })
        .expect("pigeonhole");
    let a = key.sign(&numbered(first));
    let b = key.sign(&numbered(second));
    assert_eq!(a[layer_offset(2)..], b[layer_offset(2)..]);
    assert_ne!(a[..layer_offset(2)], b[..layer_offset(2)]);
}

/// scheme-testing-30: a regular and a high-volume key from the same inputs share no top-layer
/// one-time public key, and their secrets differ.
#[test]
fn regular_and_high_volume_keys_share_no_one_time_key() {
    let inputs = counting_inputs();
    let regular = derive_secrets(inputs.secret, KeyMode::Regular);
    let custody = derive_secrets(inputs.secret, KeyMode::Custody);
    assert!(regular.0 != custody.0 && regular.1 != custody.1);
    let custody_leaves: BTreeSet<_> = counting_custody_key().top_levels()[0].iter().collect();
    for leaf in &counting_regular_key().top_levels()[0] {
        assert!(!custody_leaves.contains(leaf));
    }
}

/// The value each (layer, tree, leaf) signs in one signature.
#[cfg(bonsai_scheduled)]
fn signed_values(
    public_key: &[u8; 40],
    message: &[u8],
    signature: &[u8],
) -> [((usize, u32, u32), [u8; N]); 3] {
    let traced = trace(public_key, message, signature);
    let keys = positions(traced.hypertree_index);
    core::array::from_fn(|layer| {
        let value = if layer == 0 {
            traced.fors_public_key
        } else {
            traced.layer_roots[layer - 1]
        };
        ((layer, keys[layer].tree, keys[layer].leaf), value)
    })
}

/// scheme-testing-30: across 2,048 regular and 1,024 high-volume signatures, every one-time
/// key signs one value.
#[cfg(bonsai_scheduled)]
#[test]
fn scheduled_every_one_time_key_signs_one_value() {
    for (key, count) in [
        (counting_regular_key(), 2048u32),
        (counting_custody_key(), 1024),
    ] {
        let public_key = key.public_key();
        let ledger = std::sync::Mutex::new(BTreeMap::new());
        std::thread::scope(|scope| {
            for start in (0..count).step_by(64) {
                let ledger = &ledger;
                scope.spawn(move || {
                    for number in start..start + 64 {
                        let message = numbered(number);
                        let signature = key.sign(&message);
                        for (one_time_key, value) in
                            signed_values(&public_key, &message, &signature)
                        {
                            let mut ledger = ledger.lock().unwrap();
                            let earlier = *ledger.entry(one_time_key).or_insert(value);
                            assert_eq!(earlier, value, "{one_time_key:?}");
                        }
                    }
                });
            }
        });
    }
}

/// scheme-testing-31: two messages whose digests select the same position give signatures that
/// differ only in the FORS part.
#[test]
fn two_messages_at_one_position_share_the_hypertree_part() {
    let key = counting_custody_key();
    let mut seen: std::collections::HashMap<u32, u32> = std::collections::HashMap::new();
    let (first, second) = (0..)
        .find_map(|number| {
            let position = key.chosen(&numbered(number)).1;
            seen.insert(position, number)
                .map(|earlier| (earlier, number))
        })
        .unwrap();
    let a = key.sign(&numbered(first));
    let b = key.sign(&numbered(second));
    assert_eq!(a[layer_offset(0)..], b[layer_offset(0)..]);
    assert_ne!(a[..layer_offset(0)], b[..layer_offset(0)]);
    let public_key = key.public_key();
    assert!(verify(&public_key, &numbered(first), &a));
    assert!(verify(&public_key, &numbered(second), &b));
}

/// scheme-testing-33: the public seed is not a derivation input; mode, role and every bit of
/// the secret are.
#[test]
fn secret_derivation_depends_on_mode_role_and_every_secret_bit() {
    let inputs = counting_inputs();
    let base = counting_regular_key();
    let mut other_seed = inputs.pk_seed;
    other_seed[0] ^= 1;
    let reseeded = SigningKey::from_seed(KeyMode::Regular, inputs.secret, other_seed);
    assert_ne!(reseeded.public_key()[N..], base.public_key()[N..]);
    // The seed never reaches derive_secrets, so both secrets stay the same.
    let (seed, prf) = derive_secrets(inputs.secret, KeyMode::Regular);

    let custody = derive_secrets(inputs.secret, KeyMode::Custody);
    let four: BTreeSet<[u8; N]> = [seed, prf, custody.0, custody.1].into_iter().collect();
    assert_eq!(four.len(), 4);

    let mut swapped = inputs.secret;
    swapped.rotate_left(N);
    let halves = derive_secrets(swapped, KeyMode::Regular);
    assert!(halves.0 != seed && halves.1 != prf);

    for bit in 0..8 * 2 * N {
        let mut secret = inputs.secret;
        secret[bit / 8] ^= 0x80 >> (bit % 8);
        for mode in [KeyMode::Regular, KeyMode::Custody] {
            let reference = derive_secrets(inputs.secret, mode);
            let changed = derive_secrets(secret, mode);
            assert!(
                changed.0 != reference.0 && changed.1 != reference.1,
                "bit {bit}"
            );
        }
    }
}

fn keyed(sk_prf: &[u8; N], parts: &[&[u8]]) -> [u8; N] {
    let mut mac = <Blake2bMac512 as blake2::digest::KeyInit>::new_from_slice(sk_prf).unwrap();
    for part in parts {
        mac.update(part);
    }
    mac.finalize().into_bytes()[..N].try_into().unwrap()
}

/// The path nodes above each layer's live height, with their heights and the layer's key.
fn pruned_nodes(signature: &[u8], index: u32) -> Vec<(Position, u32, [u8; N])> {
    let keys = positions(index);
    let mut out = Vec::new();
    for layer in 0..3 {
        let path = layer_offset(layer) + WOTS_BYTES;
        for height in LIVE_HEIGHTS[layer]..HEIGHTS[layer] {
            let at = path + N * height;
            out.push((
                keys[layer],
                height as u32,
                signature[at..at + N].try_into().unwrap(),
            ));
        }
    }
    out
}

/// scheme-testing-35: every regular signature carries nine derived siblings, each keyed
/// BLAKE2b(SK.prf, S || siblingLabel || A) of the right sibling at its height, so the top
/// path's last 140 bytes match across signatures; a high-volume signature carries none.
#[test]
fn regular_signatures_carry_nine_derived_siblings_and_high_volume_none() {
    let inputs = counting_inputs();
    for (key, mode) in [
        (counting_regular_key(), KeyMode::Regular),
        (counting_custody_key(), KeyMode::Custody),
    ] {
        let (_, sk_prf) = derive_secrets(inputs.secret, mode);
        let public_key = key.public_key();
        let mut tails = BTreeSet::new();
        for number in 0..3 {
            let message = numbered(number);
            let signature = key.sign(&message);
            let index = trace(&public_key, &message, &signature).hypertree_index;
            let nodes = pruned_nodes(&signature, index);
            assert_eq!(nodes.len(), 9);
            for (position, height, node) in nodes {
                let derived = keyed(
                    &sk_prf,
                    &[
                        &public_key[..N],
                        PRUNED_NODE_LABEL,
                        &position.tree_node(height, 1),
                    ],
                );
                assert_eq!(node == derived, mode == KeyMode::Regular, "height {height}");
            }
            tails.insert(signature[SIGNATURE_BYTES - 7 * N..].to_vec());
        }
        assert_eq!(tails.len() == 1, mode == KeyMode::Regular);
    }
    assert_eq!(SIGNATURE_BYTES - 7 * N, 7672);
}

/// scheme-testing-36: a regular key forced to sign outside its live range gives no valid
/// signature (the signer may also panic, as it holds no nodes there); a high-volume key
/// verifies at every position it selects.
#[test]
fn a_regular_key_outside_its_live_range_gives_no_valid_signature() {
    let key = counting_regular_key();
    let public_key = key.public_key();
    let mut outside = 0;
    for number in 0..8 {
        let message = numbered(number);
        ANY_POSITION.with(|any| any.set(true));
        let (_, index) = key.chosen(&message);
        let signed = std::panic::catch_unwind(|| key.sign(&message));
        ANY_POSITION.with(|any| any.set(false));
        if index & PRUNED_POSITION_BITS == 0 {
            continue;
        }
        outside += 1;
        if let Ok(signature) = signed {
            assert!(
                !verify(&public_key, &message, &signature),
                "position {index:#x}"
            );
        }
    }
    assert!(outside >= 4);
    let custody = counting_custody_key();
    for number in 0..8 {
        let message = numbered(number);
        let (_, index) = custody.chosen(&message);
        assert!(
            verify(&custody.public_key(), &message, &custody.sign(&message)),
            "{index:#x}"
        );
    }
}

/// scheme-testing-37: over 3,072 seeded signatures, regular keys average 512 randomizer tries
/// and each layer 4,140.6 counter tries, each within five standard deviations, and all eight
/// digit values occur at chains 0 and 52.
#[cfg(all(bonsai_scheduled, feature = "trace"))]
#[test]
fn scheduled_search_rates_match_the_derived_rates() {
    let samples = std::sync::Mutex::new(Vec::new());
    std::thread::scope(|scope| {
        for (key, start) in [
            (counting_regular_key(), 0u32),
            (counting_regular_key(), 768),
            (counting_custody_key(), 1536),
            (counting_custody_key(), 2304),
        ] {
            for chunk in (start..start + 768).step_by(48) {
                let samples = &samples;
                scope.spawn(move || {
                    for number in chunk..chunk + 48 {
                        let message = numbered(number);
                        let (signature, sign_trace) = key.sign_traced(&message, &mut || 0);
                        let traced = trace(&key.public_key(), &message, &signature);
                        let hashes = Hashes::new(key.public_key()[..N].try_into().unwrap());
                        let keys = positions(traced.hypertree_index);
                        let digits: Vec<wots::Digits> = (0..3)
                            .map(|layer| {
                                let signed = if layer == 0 {
                                    traced.fors_public_key
                                } else {
                                    traced.layer_roots[layer - 1]
                                };
                                let counter = traced.counters[layer].to_be_bytes();
                                wots::digits(&hashes, keys[layer], &signed, &counter).1
                            })
                            .collect();
                        let regular = start < 1536;
                        samples.lock().unwrap().push((regular, sign_trace, digits));
                    }
                });
            }
        }
    });
    let samples = samples.into_inner().unwrap();
    assert_eq!(samples.len(), 3072);
    let mean = |values: &[f64]| values.iter().sum::<f64>() / values.len() as f64;
    let within = |values: &[f64], p: f64| {
        // Tries to the first success are geometric: mean 1/p, standard deviation sqrt(1-p)/p.
        let bound = 5.0 * (1.0 - p).sqrt() / p / (values.len() as f64).sqrt();
        (mean(values) - 1.0 / p).abs() <= bound
    };
    let randomizer: Vec<f64> = samples
        .iter()
        .filter(|(regular, _, _)| *regular)
        .map(|(_, t, _)| f64::from(t.randomizer_tries))
        .collect();
    assert!(within(&randomizer, 1.0 / 512.0), "{}", mean(&randomizer));
    for layer in 0..3 {
        let tries: Vec<f64> = samples
            .iter()
            .map(|(_, t, _)| f64::from(t.wots_tries[layer]))
            .collect();
        assert!(
            within(&tries, 1.0 / 4140.623),
            "layer {layer}: {}",
            mean(&tries)
        );
    }
    for chain in [0, WOTS_CHAINS - 1] {
        let values: BTreeSet<u32> = samples
            .iter()
            .flat_map(|(_, _, digits)| digits.iter().map(move |d| d[chain]))
            .collect();
        assert_eq!(values.len(), 8, "chain {chain}");
    }
}

/// scheme-testing-39: a top one-time key that signed one value with eight different counters
/// lets anyone sign a fresh message. The forger builds a lower hypertree with its own secret
/// under the same public seed and signs its root with chains advanced from the smallest
/// released digits. This is the negative control for the fault tests.
#[cfg(bonsai_scheduled)]
#[test]
fn scheduled_a_top_key_with_eight_digit_sets_signs_any_message() {
    use core::cell::Cell;
    let victim = counting_regular_key();
    let public_key = victim.public_key();
    let message = numbered(0);
    let top = layer_offset(2);
    let mut released = Vec::new();
    for skip in 0..8 {
        let passed = Cell::new(0);
        let signature = victim.sign_with(&message, |layer, clear, sum| {
            let qualifies = clear && sum == WOTS_DIGIT_SUM;
            if layer == 2 && qualifies && passed.get() < skip {
                passed.set(passed.get() + 1);
                return false;
            }
            qualifies
        });
        released.push(signature);
    }
    let traced = trace(&public_key, &message, &released[0]);
    let keys = positions(traced.hypertree_index);
    let hashes = Hashes::new(public_key[..N].try_into().unwrap());
    let signed = traced.layer_roots[1];
    // Per chain, the smallest released digit and its chain value.
    let mut smallest = [(u32::MAX, [0u8; N]); WOTS_CHAINS];
    for signature in &released {
        let counter: [u8; 4] = signature[top..top + 4].try_into().unwrap();
        let (_, digits) = wots::digits(&hashes, keys[2], &signed, &counter);
        for (chain, digit) in digits.into_iter().enumerate() {
            if digit < smallest[chain].0 {
                let at = top + WOTS_COUNTER_BYTES + N * chain;
                smallest[chain] = (digit, signature[at..at + N].try_into().unwrap());
            }
        }
    }
    // The forger signs the lower layers with its own secret under the victim's public key,
    // whose seed it shares, for a fresh message that lands on the broken top leaf.
    let mut forger_secret = counting_inputs().secret;
    forger_secret[0] ^= 0xff;
    let forger = SigningKey::from_seed(KeyMode::Regular, forger_secret, counting_inputs().pk_seed)
        .claiming(public_key);
    let fresh = (1u32..)
        .map(numbered)
        .find(|m| forger.chosen(m).1 >> 16 == keys[2].leaf)
        .unwrap();
    let mut forged = forger.sign(&fresh).to_vec();
    assert!(!verify(&public_key, &fresh, &forged));
    let forged_trace = trace(&public_key, &fresh, &forged);
    let value = forged_trace.layer_roots[1];
    let search = wots::DigitSearch::new(&hashes.pk_seed, keys[2], &value);
    let (counter, words) = (0..=u32::MAX)
        .map(u32::to_be_bytes)
        .find_map(|counter| {
            let (clear, sum, words) = search.try_counter(&counter);
            let digits = wots::digits_from_words(&words);
            let reachable = digits.iter().zip(&smallest).all(|(d, (low, _))| d >= low);
            (clear && sum == WOTS_DIGIT_SUM && reachable).then_some((counter, words))
        })
        .expect("a reachable counter");
    forged[top..top + 4].copy_from_slice(&counter);
    for (chain, digit) in wots::digits_from_words(&words).into_iter().enumerate() {
        let (low, value) = smallest[chain];
        let advanced = wots::chain(&hashes, keys[2], chain, value, low, digit);
        let at = top + WOTS_COUNTER_BYTES + N * chain;
        forged[at..at + N].copy_from_slice(&advanced);
    }
    let path = top + WOTS_BYTES;
    forged[path..].copy_from_slice(&released[0][path..]);
    assert!(verify(&public_key, &fresh, &forged));
}
