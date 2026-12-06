//! Tests of the checked signer and the checked key generation under the faults of
//! `crate::fault`.
use super::*;
use crate::fault::{self, Site};
use crate::params::{FORS_PROOF_BYTES, WOTS_BYTES};
use std::{collections::BTreeMap, panic, vec::Vec};

const SEEDS: [Node; 3] = [[0x11; N], [0x22; N], [0x33; N]];
const MESSAGE: &[u8] = b"Bonsai checked signing";
/// The bit selector of every fault (see `fault::Flip`).
const BIT: u8 = 5;

fn regular_key() -> SigningKey {
    SigningKey::from_seeds(KeyMode::Regular, SEEDS[0], SEEDS[1], SEEDS[2])
}

/// How often one signature of [`MESSAGE`] reaches each fault site class.
fn signing_sites(key: &SigningKey) -> BTreeMap<Site, u64> {
    fault::record(|| key.sign(MESSAGE)).1
}

#[test]
fn checked_calls_give_the_unchecked_key_and_signature_in_both_modes() {
    let unchecked = regular_key();
    for mode in [KeyMode::Regular, KeyMode::Custody] {
        let key = SigningKey::from_seeds_checked(mode, SEEDS[0], SEEDS[1], SEEDS[2]).unwrap();
        assert_eq!(key.mode(), mode);
        assert_eq!(
            key.public_key() == unchecked.public_key(),
            mode == KeyMode::Regular
        );
        for message in [&b""[..], MESSAGE, &[0xa5; 52]] {
            let signature = key.sign_checked(message).unwrap();
            assert!(signature == key.sign(message), "{mode:?}");
        }
    }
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
            let (result, fired) = fault::inject(site, occurrence, BIT, || {
                panic::catch_unwind(panic::AssertUnwindSafe(|| key.sign_checked(MESSAGE)))
            });
            assert!(fired, "{site:?} at {occurrence}");
            if site == Site::RandomizerSearch(false) {
                // An accepted randomizer that a regular key must reject selects a leaf outside
                // the live subtrees. The signer panics on that leaf before it returns.
                assert!(result.is_err(), "{site:?} at {occurrence}");
            } else {
                assert_eq!(
                    result.expect("no panic").err(),
                    Some(SignError::Mismatch),
                    "{site:?} at {occurrence}"
                );
            }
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
    let honest = key.sign(MESSAGE);
    let (skipped, fired) =
        fault::inject(Site::RandomizerSearch(true), 0, BIT, || key.sign(MESSAGE));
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
    let honest = key.sign(MESSAGE);
    let mut released = Vec::new();
    for (&site, &count) in &signing_sites(&key) {
        // A changed decision of the randomizer search changes the position or panics (see
        // `a_skipped_randomizer_gives_a_valid_signature_at_another_position`).
        if matches!(site, Site::RandomizerSearch(_)) {
            continue;
        }
        let (faulty, fired) = fault::inject(site, count / 2, BIT, || key.sign(MESSAGE));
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
            key.sign_checked(MESSAGE).err(),
            Some(SignError::KeyMaterialChanged),
            "{name}"
        );
    }

    // A flipped bit of SK.prf changes the derived siblings of both lower trees. Both
    // computations agree on a signature that verifies, and the top one-time key signs another
    // value than it should. Only the key-material check withholds it.
    let mut key = regular_key();
    key.sk_prf[3] ^= 0x10;
    let signature = key.sign(MESSAGE);
    assert!(signature == key.sign(MESSAGE));
    assert!(verify(&key.public_key(), MESSAGE, &signature));
    assert!(signature != regular_key().sign(MESSAGE));
}

/// Both computations read the top tree from key generation, and the key-material digest does
/// not cover it. A changed top-tree node changes only the top sibling path, so no one-time key
/// signs a second value, and the verifier rebuilds another root from that path. Only the
/// verification step withholds the signature.
#[test]
fn a_changed_top_tree_gives_a_signature_that_does_not_verify() {
    let honest = regular_key().sign(MESSAGE);
    let mut key = regular_key();
    for leaf in &mut key.top[0] {
        leaf[0] ^= 1;
    }
    assert_eq!(
        key.sign_checked(MESSAGE).err(),
        Some(SignError::DoesNotVerify)
    );
    let faulty = key.sign(MESSAGE);
    assert!(!verify(&key.public_key(), MESSAGE, &faulty));
    let top_path = SIGNATURE_BYTES - HEIGHTS[TOP_LAYER] * N;
    assert!(faulty[..top_path] == honest[..top_path]);
    assert!(faulty[top_path..] != honest[top_path..]);
}

/// Both computations also read the hash states that key generation prepared from the public
/// seed, and the key-material digest does not cover them. A changed state of F and H, or of T,
/// changes nodes that the signature links to the public key, and the verifier prepares its own
/// states, so the signature does not verify. Only the verification step withholds it.
#[test]
fn a_changed_hash_state_gives_a_signature_that_does_not_verify() {
    let other = Hashes::new(&[0x44; N]);
    for (short, long) in [(true, false), (false, true)] {
        let mut key = regular_key();
        key.hashes.take_states(&other, short, long);
        assert_eq!(
            key.sign_checked(MESSAGE).err(),
            Some(SignError::DoesNotVerify),
            "F and H state changed: {short}, T state changed: {long}"
        );
        assert!(!verify(&key.public_key(), MESSAGE, &key.sign(MESSAGE)));
    }
}

/// Each class of fault site that key generation reaches: the derived secret seeds, and the F, H
/// and T outputs and the derived siblings of the top tree.
#[test]
fn a_fault_in_key_generation_withholds_the_key() {
    let honest = regular_key().public_key();
    let sites = fault::record(regular_key).1;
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
    let checked = || SigningKey::from_seeds_checked(KeyMode::Regular, SEEDS[0], SEEDS[1], SEEDS[2]);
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
        let (faulty, fired) = fault::inject(site, count / 2, BIT, regular_key);
        assert!(fired, "{site:?}");
        assert_ne!(faulty.public_key(), honest, "{site:?}");
    }

    // A custody key's top tree does not depend on SK.prf, so a wrong SK.prf (the second
    // occurrence of `Secret`) leaves the public key unchanged. Only the comparison of the
    // key-material digests withholds that key.
    let custody = || SigningKey::from_seeds(KeyMode::Custody, SEEDS[0], SEEDS[1], SEEDS[2]);
    let (faulty, fired) = fault::inject(Site::Secret, 1, BIT, custody);
    assert!(fired);
    assert_eq!(faulty.public_key(), custody().public_key());
    assert_ne!(faulty.key_digest, custody().key_digest);
    let (result, fired) = fault::inject(Site::Secret, 1, BIT, || {
        SigningKey::from_seeds_checked(KeyMode::Custody, SEEDS[0], SEEDS[1], SEEDS[2])
    });
    assert!(fired);
    assert_eq!(result.err(), Some(SignError::Mismatch));
}

#[test]
fn an_exhausted_search_returns_an_error_and_no_signature() {
    let key = regular_key();
    let honest = key.sign(MESSAGE);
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
        let short = 0..=first - 1;
        let result = fault::bounded(exhausted, short.clone(), || key.sign_checked(MESSAGE));
        assert_eq!(result.err(), Some(exhausted));
        // `sign` keeps its contract and panics.
        let unwound = fault::bounded(exhausted, short, || {
            panic::catch_unwind(panic::AssertUnwindSafe(|| key.sign(MESSAGE)))
        });
        assert!(unwound.is_err(), "{exhausted:?}");
        let result = fault::bounded(exhausted, 0..=first, || key.sign_checked(MESSAGE));
        assert!(result == Ok(honest), "{exhausted:?}");
    }
    // Each search stops after the last 32-bit counter. Neither of the last two counters
    // succeeds for this key and message.
    let searches = [SignError::RandomizerExhausted]
        .into_iter()
        .chain((0..HEIGHTS.len()).map(|layer| SignError::CounterExhausted { layer }));
    for exhausted in searches {
        let result = fault::bounded(exhausted, u32::MAX - 1..=u32::MAX, || {
            key.sign_checked(MESSAGE)
        });
        assert_eq!(result.err(), Some(exhausted));
    }
}
