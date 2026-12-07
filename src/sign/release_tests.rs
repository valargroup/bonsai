//! Regression tests of the checked release rules: scheme-testing-40 to -43, -45 to -50 and the
//! `is_canonical` part of -54. They drive the fault hooks of `crate::fault`; the heap tests
//! also use the inspecting allocator of the `heap-watch` dev-dependency.
use super::*;
use crate::fault::{self, Site};
use crate::params::{FORS_PROOF_BYTES, WOTS_BYTES, WOTS_COUNTER_BYTES};
use heap_watch::{watch, Freed};
use std::{collections::BTreeMap, format, string::String, sync::OnceLock, vec::Vec};

const SEEDS: [Node; 3] = [[0x11; N], [0x22; N], [0x33; N]];
const MESSAGE: &[u8] = b"Bonsai release rules";
/// The bit selector of a fault where the test does not choose one (see `fault::Flip`).
const BIT: u8 = 5;
/// Where each layer's counter starts in a signature.
const COUNTER_AT: [usize; 3] = [3980, 5204, 6428];

fn regular_key() -> SigningKey {
    SigningKey::from_seeds(
        KeyMode::Regular,
        &mut { SEEDS[0] },
        &mut { SEEDS[1] },
        SEEDS[2],
    )
    .unwrap()
}

/// The checked custody key, built once: it costs two full 65,536-leaf top trees.
fn custody_key() -> &'static SigningKey {
    static KEY: OnceLock<SigningKey> = OnceLock::new();
    KEY.get_or_init(|| {
        SigningKey::from_seeds(
            KeyMode::Custody,
            &mut { SEEDS[0] },
            &mut { SEEDS[1] },
            SEEDS[2],
        )
        .unwrap()
    })
}

/// How often one computation of a signature of [`MESSAGE`] reaches each fault site class.
fn signing_sites(key: &SigningKey) -> BTreeMap<Site, u64> {
    fault::record(|| key.sign_once(MESSAGE)).1
}

/// The positions at which `a` and `b` differ.
fn differing(a: &[u8], b: &[u8]) -> Vec<usize> {
    (0..a.len()).filter(|&i| a[i] != b[i]).collect()
}

fn counter(signature: &[u8], layer: usize) -> u32 {
    let at = COUNTER_AT[layer];
    u32::from_be_bytes(signature[at..at + WOTS_COUNTER_BYTES].try_into().unwrap())
}

/// scheme-testing-40: the same skipped counter in both computations gives two equal
/// candidates that verify, and only the smallest-counter check withholds them.
#[test]
fn a_counter_skipped_in_both_computations_releases_nothing() {
    for key in [&regular_key(), custody_key()] {
        let honest = key.sign(MESSAGE).unwrap();
        for layer in 0..HEIGHTS.len() {
            let site = Site::Search(layer, true);
            // One computation reaches the qualifying-counter site once per layer. With the first
            // one skipped it reaches it twice, so the second computation starts at occurrence 2.
            let (skipped, fired) = fault::inject(site, 0, BIT, || key.sign_once(MESSAGE));
            assert!(fired);
            let skipped = skipped.unwrap();
            assert!(verify(&key.public_key(), MESSAGE, &skipped));
            assert!(counter(&skipped, layer) > counter(&honest, layer));
            assert!(!crate::is_canonical(&key.public_key(), MESSAGE, &skipped));

            let (result, fired) =
                fault::inject_all(&[(site, 0), (site, 2)], BIT, || key.sign(MESSAGE));
            assert_eq!(fired, 2, "{:?} layer {layer}", key.mode());
            assert_eq!(
                result.err(),
                Some(SignError::NotCanonical),
                "{:?} layer {layer}",
                key.mode()
            );
        }
    }
}

/// scheme-testing-41: one changed byte of the second candidate, at each field boundary of the
/// signature, makes `sign` release nothing.
#[test]
fn a_changed_byte_of_the_second_candidate_releases_nothing() {
    use Site::{ChainOut, CounterOut, ForsPathOut, ForsSecretOut, PathOut, RandomizerOut};
    let key = regular_key();
    let honest = key.sign(MESSAGE).unwrap();
    let sites = signing_sites(&key);
    let last = |site: Site| sites[&site] - 1;
    // The signature byte, the copy site that writes it, that site's occurrence within one
    // computation, and the bit selector that flips a bit of that byte. A FORS path flips node
    // `bit % 10`, and every other copy byte `bit / 8` of its value.
    let cases = [
        (0, RandomizerOut, 0, 0),
        (19, RandomizerOut, 0, 152),
        (20, ForsSecretOut, 0, 0),
        (3979, ForsPathOut, last(ForsPathOut), 159),
        (3980, CounterOut(0), 0, 0),
        (5043, ChainOut(0), last(ChainOut(0)), 152),
        (5044, PathOut(0), 0, 0),
        (7491, ChainOut(2), last(ChainOut(2)), 152),
        (7492, PathOut(2), 0, 0),
        (7811, PathOut(2), last(PathOut(2)), 152),
    ];
    for (byte, site, occurrence, bit) in cases {
        // The control: the same fault in a single computation changes exactly that byte.
        let (faulty, fired) = fault::inject(site, occurrence, bit, || key.sign_once(MESSAGE));
        assert!(fired, "byte {byte}");
        assert_eq!(differing(&faulty.unwrap(), &honest), [byte]);

        let second = sites[&site] + occurrence;
        let (result, fired) = fault::inject(site, second, bit, || key.sign(MESSAGE));
        assert!(fired, "byte {byte}");
        assert_eq!(result.err(), Some(SignError::Mismatch), "byte {byte}");
    }
}

/// The leaf of the top tree that a signature of [`MESSAGE`] uses.
fn top_leaf(key: &SigningKey) -> u32 {
    let (_, digest, _) = key.randomizer(MESSAGE).unwrap();
    let mut index = digest.index;
    for layer in 0..TOP_LAYER {
        index = Position::new(layer, index).tree;
    }
    Position::new(TOP_LAYER, index).leaf
}

/// scheme-testing-42: a changed top-tree node, on or off the signature's path, and a changed
/// prepared hash state make `sign` release the honest signature or nothing, in both profiles.
#[test]
fn a_changed_top_tree_or_hash_state_releases_the_honest_signature_or_nothing() {
    for mode in [KeyMode::Regular, KeyMode::Custody] {
        let mut key = SigningKey::build(mode, &SEEDS[0], &SEEDS[1], SEEDS[2], default_workers());
        let honest = key.sign(MESSAGE).unwrap();
        let leaf = top_leaf(&key);
        // The leaves, the first parents, the live root of a regular key and its first derived
        // sibling, and the level below the root.
        for height in [
            0,
            1,
            LIVE_HEIGHTS[TOP_LAYER] - 1,
            LIVE_HEIGHTS[TOP_LAYER],
            15,
        ] {
            let width = key.top[height].len() as u32;
            let sibling = (leaf >> height) ^ 1;
            // The sibling is on the path; the ancestor and a node two places away are not.
            let off_path = [leaf >> height, sibling ^ 2]
                .into_iter()
                .filter(|&i| i < width);
            for (index, on_path) in [(sibling, true)]
                .into_iter()
                .chain(off_path.map(|i| (i, false)))
            {
                key.top[height][index as usize][0] ^= 1;
                let candidate = key.sign_once(MESSAGE).unwrap();
                let result = key.sign(MESSAGE);
                key.top[height][index as usize][0] ^= 1;
                assert_eq!(candidate != honest, on_path, "{mode:?} {height}/{index}");
                assert!(
                    result == Ok(honest) || result.is_err(),
                    "{mode:?} {height}/{index}"
                );
            }
        }
        let other = Hashes::new(&[0x44; N]);
        for (short, long) in [(true, false), (false, true)] {
            key.hashes.take_states(&other, short, long);
            let candidate = key.sign_once(MESSAGE).unwrap();
            let result = key.sign(MESSAGE);
            key.hashes.take_states(&Hashes::new(&SEEDS[2]), true, true);
            assert!(candidate != honest, "{mode:?}");
            assert!(result == Ok(honest) || result.is_err(), "{mode:?}");
        }
        assert_eq!(key.sign(MESSAGE), Ok(honest));
    }
}

/// scheme-testing-43: every fault at the `Secret` site changes the derived 20-byte secret, so
/// no key-generation fault test runs on honest values.
#[test]
fn every_secret_fault_changes_the_derived_secret() {
    let (sk_seed, sk_prf) = derive_secrets(&SEEDS[0], &SEEDS[1], KeyMode::Regular);
    let mut unchanged = Vec::new();
    for occurrence in 0..2 {
        for bit in 0..=u8::MAX {
            let ((seed, prf), fired) = fault::inject(Site::Secret, occurrence, bit, || {
                derive_secrets(&SEEDS[0], &SEEDS[1], KeyMode::Regular)
            });
            assert!(fired);
            let same = if occurrence == 0 {
                *seed == *sk_seed
            } else {
                *prf == *sk_prf
            };
            if same {
                unchanged.push((occurrence, bit));
            }
        }
    }
    assert!(
        unchanged.is_empty(),
        "{} of 512 injections leave the secret unchanged, from {:?}",
        unchanged.len(),
        unchanged.first()
    );
}

/// scheme-testing-45: signatures that verify but break a signing rule, made by one fault in a
/// single computation, and the committed `second-counter-in-layer-0` case. Feeding the
/// computation behind each to `sign` withholds it.
#[test]
fn rule_breaking_signatures_verify_and_sign_withholds_each() {
    use Site::{RandomizerSearch, Search, H};
    let key = regular_key();
    let honest = key.sign(MESSAGE).unwrap();
    // A second counter in each layer, the second qualifying randomizer, and a wrong node in a
    // FORS tree and in each lower tree, so that the one-time key above signs a wrong value.
    let faults = [
        Search(0, true),
        Search(1, true),
        Search(2, true),
        RandomizerSearch(true),
        H(0, 3),
        H(0, 2),
        H(1, 2),
    ];
    let sites = signing_sites(&key);
    for site in faults {
        let occurrence = sites[&site] / 2;
        let (faulty, fired) = fault::inject(site, occurrence, BIT, || key.sign_once(MESSAGE));
        assert!(fired);
        let faulty = faulty.unwrap();
        assert!(faulty != honest, "{site:?}");
        assert!(verify(&key.public_key(), MESSAGE, &faulty), "{site:?}");
        let (result, fired) = fault::inject(site, occurrence, BIT, || key.sign(MESSAGE));
        assert!(fired);
        assert!(result.is_err(), "{site:?}");
    }

    // The committed case: the second qualifying counter in layer 0 for its key and message.
    let kat: &str = include_str!("../../vectors/kat.json");
    let case = kat
        .split("\n    {")
        .find(|case| case.contains("\"name\": \"second-counter-in-layer-0\""))
        .unwrap();
    let field = |name: &str| -> Vec<u8> {
        let start = case.find(&format!("\"{name}\": \"")).unwrap() + name.len() + 5;
        let hex = &case[start..start + case[start..].find('"').unwrap()];
        (0..hex.len())
            .step_by(2)
            .map(|i| u8::from_str_radix(&hex[i..i + 2], 16).unwrap())
            .collect()
    };
    // The case shares the key of `32-byte-message`, whose inputs count up from zero.
    let counting = |start: u8| -> Node { core::array::from_fn(|i| start + i as u8) };
    let key = SigningKey::from_seeds(
        KeyMode::Regular,
        &mut counting(0),
        &mut counting(20),
        counting(40),
    )
    .unwrap();
    let (message, signature) = (field("message"), field("signature"));
    assert_eq!(key.public_key()[..], field("public_key")[..]);
    assert!(verify(&key.public_key(), &message, &signature));
    let (computed, fired) =
        fault::inject(Search(0, true), 0, BIT, || key.sign_once(&message).unwrap());
    assert!(fired);
    assert_eq!(computed[..], signature[..]);
    let (result, _) = fault::inject(Search(0, true), 0, BIT, || key.sign(&message));
    assert_eq!(result.err(), Some(SignError::Mismatch));
}

/// The key-generation site classes, and how often one build reaches each.
fn key_generation_sites(mode: KeyMode) -> BTreeMap<Site, u64> {
    fault::record(|| SigningKey::build(mode, &SEEDS[0], &SEEDS[1], SEEDS[2], 1)).1
}

/// A fault at the first and the last occurrence of each key-generation site class in each
/// build of the checked constructor.
fn assert_every_build_fault_withholds_the_key(mode: KeyMode) {
    for (site, count) in key_generation_sites(mode) {
        for occurrence in [0, count - 1, count, 2 * count - 1] {
            let (result, fired) = fault::inject(site, occurrence, BIT, || {
                SigningKey::from_seeds(mode, &mut { SEEDS[0] }, &mut { SEEDS[1] }, SEEDS[2])
            });
            assert!(fired, "{mode:?} {site:?} at {occurrence}");
            assert_eq!(
                result.err(),
                Some(SignError::Mismatch),
                "{mode:?} {site:?} at {occurrence}"
            );
        }
    }
}

/// scheme-testing-46: the checked constructor builds the key twice, so a fault at any top-tree
/// site of either build returns an error and no key.
#[test]
fn a_fault_in_either_key_build_withholds_the_regular_key() {
    assert_every_build_fault_withholds_the_key(KeyMode::Regular);
}

/// The two secret inputs and the seeds that key generation derives from them in `mode`.
fn secrets(mode: KeyMode) -> [Node; 4] {
    let (sk_seed, sk_prf) = derive_secrets(&SEEDS[0], &SEEDS[1], mode);
    [SEEDS[0], SEEDS[1], *sk_seed, *sk_prf]
}

type Signed = Result<[u8; SIGNATURE_BYTES], SignError>;

fn watched<R>(needles: &[Node], run: impl FnOnce() -> R) -> (R, Freed) {
    let needles: Vec<&[u8]> = needles.iter().map(|needle| &needle[..]).collect();
    watch(&needles, SIGNATURE_BYTES, run)
}

/// scheme-testing-48: after each failure, no freed heap block holds a seed or a candidate
/// signature byte.
#[test]
fn every_failure_frees_no_seed_and_no_signature_byte() {
    use Site::{CanonicalCounters, RandomizerSearch, Search, H};
    let key = regular_key();
    let sites = signing_sites(&key);
    let mut material_changed = regular_key();
    material_changed.sk_prf[3] ^= 0x10;
    let mut needles = secrets(KeyMode::Regular).to_vec();
    needles.push(*material_changed.sk_prf);
    let mut failures: Vec<(String, Freed)> = Vec::new();
    let mut check = |name: String, expected: SignError, run: &dyn Fn() -> Signed| {
        let (result, freed) = watched(&needles, run);
        assert_eq!(result.err(), Some(expected), "{name}");
        failures.push((name, freed));
    };

    let key = &key;
    let faulted = |site: Site, occurrence: u64| {
        move || fault::inject(site, occurrence, BIT, || key.sign(MESSAGE)).0
    };
    let mismatch = faulted(H(0, 2), sites[&H(0, 2)] / 2);
    check("Mismatch".into(), SignError::Mismatch, &mismatch);
    let not_canonical = faulted(CanonicalCounters, 0);
    check(
        "NotCanonical".into(),
        SignError::NotCanonical,
        &not_canonical,
    );
    let outside = faulted(RandomizerSearch(false), 0);
    check(
        "OutsideLiveSubtrees".into(),
        SignError::OutsideLiveSubtrees,
        &outside,
    );
    check(
        "NotCanonical in both computations".into(),
        SignError::NotCanonical,
        &|| {
            let site = Search(0, true);
            fault::inject_all(&[(site, 0), (site, 2)], BIT, || key.sign(MESSAGE)).0
        },
    );
    let mut top_changed = SigningKey::build(KeyMode::Regular, &SEEDS[0], &SEEDS[1], SEEDS[2], 1);
    let sibling = (top_leaf(key) ^ 1) as usize;
    top_changed.top[0][sibling][0] ^= 1;
    check("DoesNotVerify".into(), SignError::DoesNotVerify, &|| {
        top_changed.sign(MESSAGE)
    });
    check(
        "KeyMaterialChanged".into(),
        SignError::KeyMaterialChanged,
        &|| material_changed.sign(MESSAGE),
    );
    let honest = key.sign(MESSAGE).unwrap();
    let (_, _, tries) = key.randomizer(MESSAGE).unwrap();
    let mut searches = vec![(SignError::RandomizerExhausted, tries - 1)];
    for layer in 0..HEIGHTS.len() {
        searches.push((
            SignError::CounterExhausted { layer },
            counter(&honest, layer),
        ));
    }
    for (exhausted, first) in searches {
        check(format!("{exhausted:?}"), exhausted, &|| {
            fault::bounded(exhausted, 0..=first - 1, || key.sign(MESSAGE))
        });
    }
    let (result, freed) = watched(&needles, || {
        fault::inject(H(2, 2), 3, BIT, || {
            SigningKey::from_seeds(
                KeyMode::Regular,
                &mut { SEEDS[0] },
                &mut { SEEDS[1] },
                SEEDS[2],
            )
        })
        .0
    });
    assert_eq!(result.err(), Some(SignError::Mismatch));
    failures.push(("failed key generation".into(), freed));

    let leaks: Vec<_> = failures
        .iter()
        .filter(|(_, freed)| freed.with_needle > 0 || freed.dirty_signature_buffers > 0)
        .collect();
    assert!(leaks.is_empty(), "{leaks:?}");
    // The watch saw the candidates: each signing failure after a computation frees wiped
    // signature buffers.
    assert!(failures
        .iter()
        .any(|(_, freed)| freed.signature_buffers > 0));
}

/// Whether `T` implements `Debug`, decided at run time by method resolution: the method on
/// `&Probe<T>` exists only when `T: Debug`, and the method on `Probe<T>` always does.
macro_rules! implements_debug {
    ($type:ty) => {{
        struct Probe<T: ?Sized>(core::marker::PhantomData<T>);
        #[allow(dead_code)]
        trait ViaDebug {
            fn implements(&self) -> bool {
                true
            }
        }
        impl<T: ?Sized + fmt::Debug> ViaDebug for &Probe<T> {}
        #[allow(dead_code)]
        trait ViaAny {
            fn implements(&self) -> bool {
                false
            }
        }
        impl<T: ?Sized> ViaAny for Probe<T> {}
        (&&Probe::<$type>(core::marker::PhantomData)).implements()
    }};
}

/// As [`implements_debug`], for `Display`.
macro_rules! implements_display {
    ($type:ty) => {{
        struct Probe<T: ?Sized>(core::marker::PhantomData<T>);
        #[allow(dead_code)]
        trait ViaDisplay {
            fn implements(&self) -> bool {
                true
            }
        }
        impl<T: ?Sized + fmt::Display> ViaDisplay for &Probe<T> {}
        #[allow(dead_code)]
        trait ViaAny {
            fn implements(&self) -> bool {
                false
            }
        }
        impl<T: ?Sized> ViaAny for Probe<T> {}
        (&&Probe::<$type>(core::marker::PhantomData)).implements()
    }};
}

/// scheme-testing-49: no type that holds a seed, the secret inputs or a keyed state can be
/// formatted, no formatted error holds a key byte, and the crate forbids unsafe code.
#[test]
fn secret_holders_cannot_be_formatted_and_errors_hold_no_key_byte() {
    // The probes tell a formatting type from another.
    struct Plain;
    assert!(implements_debug!(SignError) && implements_display!(SignError));
    assert!(!implements_debug!(Plain) && !implements_display!(Plain));

    let holders = [
        (
            "SigningKey",
            implements_debug!(SigningKey),
            implements_display!(SigningKey),
        ),
        (
            "SecretInputs",
            implements_debug!(SecretInputs<'static>),
            implements_display!(SecretInputs<'static>),
        ),
        (
            "KeyedBlake2b",
            implements_debug!(KeyedBlake2b),
            implements_display!(KeyedBlake2b),
        ),
    ];
    for (name, debug, display) in holders {
        assert!(!debug && !display, "{name}");
    }
    let manifest = include_str!("../../Cargo.toml");
    let dependencies = &manifest[manifest.find("[dependencies]").unwrap()..];
    let dependencies = &dependencies[..dependencies.find("\n[").unwrap()];
    assert!(
        !dependencies.contains("serde"),
        "a serializer is a dependency"
    );

    let errors = [
        SignError::KeyMaterialChanged,
        SignError::RandomizerExhausted,
        SignError::CounterExhausted { layer: 2 },
        SignError::Mismatch,
        SignError::DoesNotVerify,
        SignError::NotCanonical,
        SignError::OutsideLiveSubtrees,
    ];
    let hex = |bytes: &[u8]| -> String { bytes.iter().map(|b| format!("{b:02x}")).collect() };
    for error in errors {
        for text in [format!("{error}"), format!("{error:?}")] {
            for secret in secrets(KeyMode::Regular) {
                assert!(!text.contains(&hex(&secret[..4])), "{text}");
                assert!(
                    !text.as_bytes().windows(4).any(|w| w == &secret[..4]),
                    "{text}"
                );
            }
        }
    }
    assert!(include_str!("../lib.rs").contains("\n#![forbid(unsafe_code)]\n"));
}

/// The type of the secret arguments of a constructor with this shape.
fn secret_argument<A, P, R>(_: fn(KeyMode, A, A, P) -> R) -> &'static str {
    core::any::type_name::<A>()
}

/// scheme-testing-50: after the checked constructor returns, no freed heap block holds a secret
/// input or a derived seed, and the constructor takes the secret by reference or in a wiping
/// wrapper, so the crate keeps no copy it cannot wipe.
#[test]
fn key_generation_frees_no_secret_and_takes_the_secret_without_a_copy() {
    let [mut first, mut second, public] = SEEDS;
    let (key, freed) = watched(&secrets(KeyMode::Regular), || {
        SigningKey::from_seeds(KeyMode::Regular, &mut first, &mut second, public).unwrap()
    });
    assert_eq!(freed.with_needle, 0);
    assert_eq!(first, [0; N]);
    assert_eq!(second, [0; N]);
    drop(key);
    let argument = secret_argument(SigningKey::from_seeds);
    assert!(
        argument.starts_with('&') || argument.contains("Zeroizing"),
        "the secret is passed as {argument}, a copy that the caller and the crate each hold"
    );
}

/// scheme-testing-54, the `is_canonical` part: a signature whose layer counter is the first
/// qualifying counter at or above each boundary verifies, and `is_canonical` rejects it.
#[test]
fn high_first_counters_verify_but_are_not_canonical() {
    let key = regular_key();
    let starts = [1 << 8, 1 << 16, 1 << 24, 1 << 31, 0xFFFF_0000];
    for (number, start) in starts.into_iter().enumerate() {
        let layer = number % HEIGHTS.len();
        let exhausted = SignError::CounterExhausted { layer };
        let signature =
            fault::bounded(exhausted, start..=u32::MAX, || key.sign_once(MESSAGE)).unwrap();
        assert!(counter(&signature, layer) >= start);
        assert!(verify(&key.public_key(), MESSAGE, &signature), "{start:#x}");
        assert!(
            !crate::is_canonical(&key.public_key(), MESSAGE, &signature),
            "{start:#x}"
        );
    }
    // The offsets above are the signature layout's.
    assert_eq!(COUNTER_AT[0], N + FORS_TREES * FORS_PROOF_BYTES);
    assert_eq!(COUNTER_AT[1], COUNTER_AT[0] + WOTS_BYTES + HEIGHTS[0] * N);
    assert_eq!(COUNTER_AT[2], COUNTER_AT[1] + WOTS_BYTES + HEIGHTS[1] * N);
}
