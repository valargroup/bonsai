//! Signatures that break one rule, edits that a forger regrinds, third-party transformations
//! and other keys (scheme-testing-18 to -21). The expected verdicts follow from the ZIP's
//! verification steps; the cost of a root-reaching edit is the hand-derived full cost.
use super::reference_vectors::layer_offset;
use super::{counting_custody_key, counting_inputs, trace};
use crate::hash::{message_digest, Hashes, Position};
use crate::params::{
    FORS_HEIGHT, FORS_PROOF_BYTES, FORS_TREES, HEIGHTS, N, PUBLIC_KEY_BYTES, SIGNATURE_BYTES,
    WOTS_BYTES, WOTS_CHAINS, WOTS_COUNTER_BYTES, WOTS_DIGIT_SUM,
};
use crate::record::{self, Role};
use crate::{verify, wots, KeyMode, SigningKey};
use blake2::{Blake2b512, Digest};
use std::collections::BTreeSet;
use std::sync::OnceLock;
use std::{string::String, vec::Vec};

/// The 52-byte shape Zcash signs.
fn message() -> Vec<u8> {
    (0..52u8).map(|i| i.wrapping_mul(37) ^ 0x5a).collect()
}

fn regular_key() -> &'static SigningKey {
    static KEY: OnceLock<SigningKey> = OnceLock::new();
    KEY.get_or_init(|| {
        let inputs = counting_inputs();
        SigningKey::from_seed(KeyMode::Regular, inputs.secret, inputs.pk_seed)
    })
}

fn keys() -> [(&'static str, &'static SigningKey); 2] {
    [
        ("regular", regular_key()),
        ("high-volume", counting_custody_key()),
    ]
}

/// The key position of each layer for a hypertree index.
fn positions(index: u32) -> [Position; 3] {
    let bottom = Position::new(0, index);
    let middle = Position::new(1, bottom.tree);
    [bottom, middle, Position::new(2, middle.tree)]
}

/// What decides a triple, as kat.json names it.
fn reason(public_key: &[u8; PUBLIC_KEY_BYTES], message: &[u8], signature: &[u8]) -> String {
    let traced = trace(public_key, message, signature);
    for layer in 0..3 {
        if !traced.leading_zero[layer] {
            return std::format!("layer{layer}-digit-hash-top-bit");
        }
        if traced.digit_sums[layer] != WOTS_DIGIT_SUM {
            return std::format!("layer{layer}-digit-hash-digit-sum");
        }
    }
    if traced.layer_roots[2][..] == public_key[N..] {
        "ok".into()
    } else {
        "root-mismatch".into()
    }
}

/// The smallest counter from `start` whose digit hash of `signed` at `key` qualifies.
fn qualifying_counter(seed: &[u8; N], key: Position, signed: &[u8; N], start: u32) -> u32 {
    let search = wots::DigitSearch::new(seed, key, signed);
    (start..=u32::MAX)
        .find(|counter| {
            let (clear, sum, _) = search.try_counter(&counter.to_be_bytes());
            clear && sum == WOTS_DIGIT_SUM
        })
        .unwrap()
}

/// Replaces each layer's counter, bottom up, with the smallest that qualifies for the value
/// that layer now signs. A forger needs no secret for this.
fn regrind(public_key: &[u8; PUBLIC_KEY_BYTES], message: &[u8], signature: &[u8]) -> Vec<u8> {
    let mut signature = signature.to_vec();
    let seed = public_key[..N].try_into().unwrap();
    for layer in 0..3 {
        let traced = trace(public_key, message, &signature);
        if traced.leading_zero[layer] && traced.digit_sums[layer] == WOTS_DIGIT_SUM {
            continue;
        }
        let signed = if layer == 0 {
            traced.fors_public_key
        } else {
            traced.layer_roots[layer - 1]
        };
        let key = positions(traced.hypertree_index)[layer];
        let counter = qualifying_counter(&seed, key, &signed, 0);
        let at = layer_offset(layer);
        signature[at..at + WOTS_COUNTER_BYTES].copy_from_slice(&counter.to_be_bytes());
    }
    signature
}

/// F, H, T, digit hash and message digest calls of one verification on this thread.
fn cost(public_key: &[u8], message: &[u8], signature: &[u8]) -> (bool, [usize; 5]) {
    record::start();
    let accepted = verify(public_key, message, signature);
    let mut counts = [0; 5];
    for call in record::stop() {
        let slot = match call.role {
            Role::F => 0,
            Role::H => 1,
            Role::T => 2,
            Role::Digit => 3,
            Role::Digest => 4,
            _ => continue,
        };
        counts[slot] += 1;
    }
    (accepted, counts)
}

/// scheme-testing-22: 18 FORS leaves and 3 * 139 chain steps, 18 * 10 + 8 + 8 + 16 parents,
/// four T calls, three digit hashes and one message digest.
const FULL_COST: [usize; 5] = [18 + 3 * 139, 180 + 32, 4, 3, 1];

/// Asserts that only the root comparison rejects, after every hash a valid signature takes.
fn rejected_at_the_root(public_key: &[u8; PUBLIC_KEY_BYTES], message: &[u8], signature: &[u8]) {
    assert_eq!(reason(public_key, message, signature), "root-mismatch");
    assert_eq!(cost(public_key, message, signature), (false, FULL_COST));
}

/// scheme-testing-18: signatures that the key holder makes with a counter that breaks only
/// the digit rule in one layer recover the honest root and fail only that rule.
#[test]
fn signatures_that_break_only_the_digit_rule_fail_only_that_rule() {
    type Rule = fn(bool, u32) -> bool;
    let rules: [(&str, Rule); 3] = [
        ("top bit set, sum 232", |clear, sum| !clear && sum == 232),
        ("sum 231", |clear, sum| clear && sum == 231),
        ("sum 233", |clear, sum| clear && sum == 233),
    ];
    let message = message();
    for (profile, key) in keys() {
        let public_key = key.public_key();
        for layer in 0..3 {
            for (name, rule) in rules {
                let signature = key.sign_with(&message, |at, clear, sum| {
                    if at == layer {
                        rule(clear, sum)
                    } else {
                        clear && sum == WOTS_DIGIT_SUM
                    }
                });
                let traced = trace(&public_key, &message, &signature);
                let what = std::format!("{profile}, layer {layer}, {name}");
                assert_eq!(traced.layer_roots[2][..], public_key[N..], "{what}");
                for at in 0..3 {
                    let honest = traced.leading_zero[at] && traced.digit_sums[at] == 232;
                    assert_eq!(honest, at != layer, "{what}");
                }
                assert!(
                    rule(traced.leading_zero[layer], traced.digit_sums[layer]),
                    "{what}"
                );
                assert!(!verify(&public_key, &message, &signature), "{what}");
            }
        }
    }
}

/// One field of the signature encoding: its name, layer and byte range.
#[derive(Clone, Copy, Debug)]
struct Field {
    name: &'static str,
    layer: usize,
    start: usize,
    len: usize,
}

fn fields() -> Vec<Field> {
    let field = |name, layer, start, len| Field {
        name,
        layer,
        start,
        len,
    };
    let mut out = std::vec![field("randomizer", 0, 0, N)];
    for tree in 0..FORS_TREES {
        let start = N + tree * FORS_PROOF_BYTES;
        out.push(field("fors secret", 0, start, N));
        for height in 0..FORS_HEIGHT {
            out.push(field("fors sibling", 0, start + N * (1 + height), N));
        }
    }
    for (layer, height) in HEIGHTS.into_iter().enumerate() {
        let start = layer_offset(layer);
        out.push(field("counter", layer, start, WOTS_COUNTER_BYTES));
        for chain in 0..WOTS_CHAINS {
            out.push(field("chain value", layer, start + 4 + N * chain, N));
        }
        for node in 0..height {
            out.push(field("path node", layer, start + WOTS_BYTES + N * node, N));
        }
    }
    assert_eq!(out.len(), 393);
    assert_eq!(out.last().map(|f| f.start + f.len), Some(SIGNATURE_BYTES));
    out
}

/// One edit of `field`, reground. A counter field takes the next qualifying counter after the
/// honest one, so its own layer still passes; any other field has one bit flipped.
fn reground_edit(key: &SigningKey, message: &[u8], signature: &[u8], field: Field) -> Vec<u8> {
    let public_key = key.public_key();
    let mut edited = signature.to_vec();
    if field.name == "counter" {
        let traced = trace(&public_key, message, signature);
        let signed = if field.layer == 0 {
            traced.fors_public_key
        } else {
            traced.layer_roots[field.layer - 1]
        };
        let honest = traced.counters[field.layer];
        let seed = public_key[..N].try_into().unwrap();
        let key_position = positions(traced.hypertree_index)[field.layer];
        let second = qualifying_counter(&seed, key_position, &signed, honest + 1);
        edited[field.start..field.start + 4].copy_from_slice(&second.to_be_bytes());
    } else {
        let digest: [u8; 64] = Blake2b512::digest(field.start.to_be_bytes()).into();
        let at = field.start + usize::from(digest[0]) % field.len;
        edited[at] ^= 1 << (digest[1] % 8);
    }
    regrind(&public_key, message, &edited)
}

/// scheme-testing-19: one field of each kind in each layer, in both profiles, edited and
/// reground, passes every digit check and fails only the root comparison at full cost.
#[test]
fn reground_edits_of_each_field_kind_fail_only_at_the_root() {
    let message = message();
    let all = fields();
    let mut kinds = BTreeSet::new();
    let sample: Vec<Field> = all
        .iter()
        .copied()
        .filter(|field| kinds.insert((field.name, field.layer)))
        .collect();
    assert_eq!(sample.len(), 3 + 3 * 3);
    for (profile, key) in keys() {
        let signature = key.sign(&message);
        for field in &sample {
            let edited = reground_edit(key, &message, &signature, *field);
            assert_ne!(edited, signature, "{profile}, {field:?}");
            rejected_at_the_root(&key.public_key(), &message, &edited);
        }
    }
}

/// scheme-testing-19: all 393 fields of both profiles.
#[cfg(bonsai_scheduled)]
#[test]
fn scheduled_reground_edits_of_every_field_fail_only_at_the_root() {
    let message = message();
    let all = fields();
    for (_, key) in keys() {
        let signature = key.sign(&message);
        std::thread::scope(|scope| {
            for chunk in all.chunks(33) {
                let signature = &signature;
                let message = &message;
                scope.spawn(move || {
                    for field in chunk {
                        let edited = reground_edit(key, message, signature, *field);
                        rejected_at_the_root(&key.public_key(), message, &edited);
                    }
                });
            }
        });
    }
}

/// scheme-testing-19: message and public-key edits, reground, fail only at the root.
#[test]
fn reground_message_and_key_edits_fail_only_at_the_root() {
    let message = message();
    for (profile, key) in keys() {
        let public_key = key.public_key();
        let signature = key.sign(&message);
        let mut messages = std::vec![
            [&message[..], &[0]].concat(),
            [&[0], &message[..]].concat(),
            message[..51].to_vec(),
            Vec::new(),
        ];
        for bit in [0, 7, 8 * 26 + 3, 8 * 51 + 7] {
            let mut changed = message.clone();
            changed[bit / 8] ^= 0x80 >> (bit % 8);
            messages.push(changed);
        }
        for changed in messages {
            let reground = regrind(&public_key, &changed, &signature);
            assert!(!verify(&public_key, &changed, &signature), "{profile}");
            rejected_at_the_root(&public_key, &changed, &reground);
        }
        let mut keys = std::vec![];
        for bit in [0, 159, 160, 319] {
            let mut changed = public_key;
            changed[bit / 8] ^= 0x80 >> (bit % 8);
            keys.push(changed);
        }
        let mut swapped = public_key;
        swapped.rotate_left(N);
        keys.push(swapped);
        for changed in keys {
            let reground = regrind(&changed, &message, &signature);
            assert!(!verify(&changed, &message, &signature), "{profile}");
            rejected_at_the_root(&changed, &message, &reground);
        }
    }
}

/// The digits a layer's counter gives for the value it signs.
fn digits_at(
    public_key: &[u8; PUBLIC_KEY_BYTES],
    message: &[u8],
    signature: &[u8],
    layer: usize,
) -> (Position, [u8; N], wots::Digits) {
    let traced = trace(public_key, message, signature);
    let signed = if layer == 0 {
        traced.fors_public_key
    } else {
        traced.layer_roots[layer - 1]
    };
    let key = positions(traced.hypertree_index)[layer];
    let hashes = Hashes::new(public_key[..N].try_into().unwrap());
    let counter = traced.counters[layer].to_be_bytes();
    (key, signed, wots::digits(&hashes, key, &signed, &counter).1)
}

/// scheme-testing-20: one candidate per class of third-party transformation rejects.
#[test]
fn third_party_transformations_reject() {
    let message = message();
    let key = regular_key();
    let public_key = key.public_key();
    let signature = key.sign(&message);
    let all = fields();
    let nodes: Vec<Field> = all.iter().copied().filter(|f| f.len == N).collect();

    // A public value in another field: the public root as the first chain value.
    let mut moved = signature.to_vec();
    let chain = layer_offset(0) + WOTS_COUNTER_BYTES;
    moved[chain..chain + N].copy_from_slice(&public_key[N..]);
    assert!(!verify(&public_key, &message, &moved));

    // A two-field swap: the first FORS secret and its first sibling.
    let mut swapped = signature.to_vec();
    let (secret, sibling) = (nodes[1], nodes[2]);
    let (a, b) = swapped.split_at_mut(sibling.start);
    a[secret.start..secret.start + N].swap_with_slice(&mut b[..N]);
    assert!(!verify(&public_key, &message, &swapped));

    // A splice of two signatures of one key, at each layer boundary.
    let other = key.sign(b"another message");
    for layer in 0..3 {
        let at = layer_offset(layer);
        let spliced = [&signature[..at], &other[at..]].concat();
        assert!(
            !verify(&public_key, &message, &spliced),
            "splice at layer {layer}"
        );
    }

    // A chain advanced one step without a matching counter changes that layer's root, so the
    // layer above rejects it, and after regrinding the root comparison does.
    let (position, _, digits) = digits_at(&public_key, &message, &signature, 0);
    let hashes = Hashes::new(public_key[..N].try_into().unwrap());
    let chain_index = digits.iter().position(|&digit| digit < 7).unwrap();
    let at = layer_offset(0) + WOTS_COUNTER_BYTES + N * chain_index;
    let value: [u8; N] = signature[at..at + N].try_into().unwrap();
    let digit = digits[chain_index];
    let advanced = wots::chain(&hashes, position, chain_index, value, digit, digit + 1);
    let mut stepped = signature.to_vec();
    stepped[at..at + N].copy_from_slice(&advanced);
    assert!(!verify(&public_key, &message, &stepped));
    rejected_at_the_root(
        &public_key,
        &message,
        &regrind(&public_key, &message, &stepped),
    );

    // Another randomizer selects other leaves and another position.
    let honest_digest = message_digest(&signature[..N].try_into().unwrap(), &public_key, &message);
    let mut state: [u8; 64] = Blake2b512::digest(b"other randomizers").into();
    for _ in 0..1000 {
        state = Blake2b512::digest(state).into();
        let digest = message_digest(&state[..N].try_into().unwrap(), &public_key, &message);
        assert!(
            digest.fors_leaves != honest_digest.fors_leaves || digest.index != honest_digest.index
        );
    }
}

/// scheme-testing-20: a digit vector at least as large in every chain with the same sum is
/// the same vector, so advancing chains reaches no other qualifying counter. Of the first
/// 20,000 counters at each layer, only those with the honest digits dominate them.
#[test]
fn no_other_qualifying_counter_dominates_the_honest_digits() {
    let message = message();
    let key = regular_key();
    let public_key = key.public_key();
    let signature = key.sign(&message);
    let hashes = Hashes::new(public_key[..N].try_into().unwrap());
    for layer in 0..3 {
        let (position, signed, honest) = digits_at(&public_key, &message, &signature, layer);
        for counter in 0..20_000u32 {
            let (clear, digits) = wots::digits(&hashes, position, &signed, &counter.to_be_bytes());
            let dominates = digits.iter().zip(&honest).all(|(new, old)| new >= old);
            if clear && wots::digit_sum(&digits) == WOTS_DIGIT_SUM && dominates {
                assert_eq!(digits, honest, "layer {layer}, counter {counter}");
            }
        }
    }
}

/// scheme-testing-20: every 20-byte value of the signature and the public key, written into
/// every other 20-byte field, and every swap of two 20-byte fields, rejects.
#[cfg(bonsai_scheduled)]
#[test]
fn scheduled_no_value_fits_another_field_and_no_swap_verifies() {
    let message = message();
    let key = regular_key();
    let public_key = key.public_key();
    let signature = key.sign(&message);
    let nodes: Vec<Field> = fields().into_iter().filter(|f| f.len == N).collect();
    let mut values: Vec<[u8; N]> = nodes
        .iter()
        .map(|f| signature[f.start..f.start + N].try_into().unwrap())
        .collect();
    values.push(public_key[..N].try_into().unwrap());
    values.push(public_key[N..].try_into().unwrap());
    std::thread::scope(|scope| {
        for chunk in nodes.chunks(16) {
            let (values, nodes, signature, message) = (&values, &nodes, &signature, &message);
            scope.spawn(move || {
                for target in chunk {
                    for value in values {
                        if signature[target.start..target.start + N] == value[..] {
                            continue;
                        }
                        let mut edited = signature.to_vec();
                        edited[target.start..target.start + N].copy_from_slice(value);
                        assert!(!verify(&public_key, message, &edited), "{target:?}");
                    }
                    for other in nodes.iter().filter(|other| other.start > target.start) {
                        let mut edited = signature.to_vec();
                        let (a, b) = edited.split_at_mut(other.start);
                        a[target.start..target.start + N].swap_with_slice(&mut b[..N]);
                        if edited[..] != signature[..] {
                            assert!(!verify(&public_key, message, &edited), "{target:?}");
                        }
                    }
                }
            });
        }
    });
}

/// scheme-testing-21: a signature verifies only under its own key, also after regrinding.
#[test]
fn a_signature_verifies_only_under_its_own_key() {
    let message = message();
    let base = counting_inputs();
    let key = regular_key();
    let public_key = key.public_key();
    let signature = key.sign(&message);
    assert!(verify(&public_key, &message, &signature));

    let mut variants: Vec<([u8; 2 * N], [u8; N])> = Vec::new();
    let mut other_first = base.secret;
    other_first[..N].fill(0x11);
    let mut other_second = base.secret;
    other_second[N..].fill(0x22);
    let mut swapped = base.secret;
    swapped.rotate_left(N);
    variants.extend([
        (other_first, base.pk_seed),
        (other_second, base.pk_seed),
        (base.secret, [0x33; N]),
        (swapped, base.pk_seed),
    ]);
    for bit in [0, 159, 160, 319] {
        let mut secret = base.secret;
        secret[bit / 8] ^= 0x80 >> (bit % 8);
        variants.push((secret, base.pk_seed));
    }
    for bit in [0, 159] {
        let mut seed = base.pk_seed;
        seed[bit / 8] ^= 0x80 >> (bit % 8);
        variants.push((base.secret, seed));
    }
    let mut others: Vec<[u8; PUBLIC_KEY_BYTES]> = std::thread::scope(|scope| {
        let handles: Vec<_> = variants
            .iter()
            .map(|&(secret, seed)| {
                scope.spawn(move || {
                    SigningKey::from_seed(KeyMode::Regular, secret, seed).public_key()
                })
            })
            .collect();
        handles.into_iter().map(|h| h.join().unwrap()).collect()
    });
    others.push(counting_custody_key().public_key());
    let mut mixed: Vec<[u8; PUBLIC_KEY_BYTES]> = Vec::new();
    for other in &others {
        mixed.push([&public_key[..N], &other[N..]].concat().try_into().unwrap());
        mixed.push([&other[..N], &public_key[N..]].concat().try_into().unwrap());
    }
    // Where the other key shares the public seed, one mix is the base key itself.
    others.extend(mixed.into_iter().filter(|mix| *mix != public_key));
    for other in others {
        assert_ne!(other, public_key);
        assert!(!verify(&other, &message, &signature));
        let reground = regrind(&other, &message, &signature);
        assert_eq!(reason(&other, &message, &reground), "root-mismatch");
    }
}
