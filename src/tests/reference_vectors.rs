//! The crate against the files under `vectors/`. `host/generate_vectors.py` writes them from the
//! clean-room reference `host/reference.py`, which imports nothing from the crate, so every value
//! here is an expected value from outside the code under test. The crate never writes them.
use super::{cases, custody_case, hex, mode_of, randomizer_counter, trace, vector_files, Case};
use crate::backend::KeyedBlake2b;
use crate::hash::{inner_hash, message_digest, message_hash, Hashes, Kind, Position};
use crate::params::{
    FORS_PROOF_BYTES, FORS_TREES, HEIGHTS, MESSAGE_LABEL, N, PARAMETER_BLOCK, PRUNED_NODE_LABEL,
    PRUNED_POSITION_BITS, PUBLIC_KEY_BYTES, SIGNATURE_BYTES, WOTS_BYTES, WOTS_DIGIT_SUM,
    WOTS_LABEL,
};
use crate::sign::derive_secrets;
use crate::{verify, wots, KeyMode, SigningKey};
use blake2::{digest::Mac, Blake2b512, Blake2bMac512, Blake2s256, Digest};
use serde_json::Value;
use sha2::Sha256;
use std::{
    collections::BTreeMap, fs, path::PathBuf, string::String, sync::OnceLock, vec, vec::Vec,
};

fn vectors() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("vectors")
}

/// `vectors/kat.json`, parsed once.
pub(super) fn kat() -> &'static Value {
    static KAT: OnceLock<Value> = OnceLock::new();
    KAT.get_or_init(|| {
        serde_json::from_slice(&fs::read(vectors().join("kat.json")).unwrap()).unwrap()
    })
}

pub(super) fn unhex(text: &Value) -> Vec<u8> {
    let text = text.as_str().expect("a hex string");
    (0..text.len())
        .step_by(2)
        .map(|at| u8::from_str_radix(&text[at..at + 2], 16).unwrap())
        .collect()
}

fn mode_named(name: &Value) -> KeyMode {
    match name.as_str() {
        Some("regular") => KeyMode::Regular,
        Some("custody") => KeyMode::Custody,
        other => panic!("unknown mode {other:?}"),
    }
}

/// The key inputs of a case or signature entry: mode, 40-byte secret and public seed.
pub(super) type Inputs = (u8, [u8; 2 * N], [u8; N]);

pub(super) fn inputs(entry: &Value) -> Inputs {
    (
        mode_named(&entry["mode"]) as u8,
        unhex(&entry["secret"]).try_into().unwrap(),
        unhex(&entry["pk_seed"]).try_into().unwrap(),
    )
}

pub(super) fn build((mode, secret, pk_seed): Inputs) -> SigningKey {
    let mode = [KeyMode::Regular, KeyMode::Custody][usize::from(mode)];
    SigningKey::from_seed(mode, secret, pk_seed)
}

/// scheme-testing-2: the ten fixtures, `pk.bin` and `ledger-bench.txt` equal what the crate's
/// signer writes from the same inputs, and `SHA256SUMS` opens with the crate's lines for the
/// fixture signatures.
#[test]
fn the_crate_reproduces_the_fixture_files() {
    for (name, contents) in vector_files() {
        let on_disk = fs::read(vectors().join(&name)).unwrap_or_default();
        let matches = if name == "SHA256SUMS" {
            on_disk.starts_with(&contents)
        } else {
            on_disk == contents
        };
        assert!(
            matches,
            "vectors/{name} differs from the crate's output: the crate and the reference disagree"
        );
    }
}

/// scheme-testing-2: from each honest case's mode, secret and public seed, the crate rebuilds
/// the public key, the signature and every recorded intermediate.
#[test]
fn the_crate_reproduces_every_honest_case() {
    let honest: Vec<&Value> = kat()["cases"]
        .as_array()
        .unwrap()
        .iter()
        .filter(|case| case.get("secret").is_some())
        .collect();
    assert!(honest.len() >= 5);
    for case in honest {
        let name = case["name"].as_str().unwrap();
        let (mode, secret, pk_seed) = inputs(case);
        let key = build((mode, secret, pk_seed));
        let message = unhex(&case["message"]);
        let public_key = key.public_key();
        let signature = key.sign(&message);
        assert_eq!(hex(&public_key), case["public_key"], "{name}");
        assert_eq!(hex(&signature), case["signature"], "{name}");

        let mode = [KeyMode::Regular, KeyMode::Custody][usize::from(mode)];
        let (seed, prf) = derive_secrets(secret, mode);
        assert_eq!(hex(&seed), case["derived_sk_seed"], "{name}");
        assert_eq!(hex(&prf), case["derived_sk_prf"], "{name}");
        let traced = trace(&public_key, &message, &signature);
        let roots: Vec<String> = traced.layer_roots.iter().map(|root| hex(root)).collect();
        assert_eq!(
            (
                traced.fors_leaves.to_vec(),
                traced.hypertree_index,
                hex(&traced.fors_public_key),
                traced.counters.to_vec(),
                roots,
            ),
            serde_json::from_value::<(Vec<u32>, u32, String, Vec<u32>, Vec<String>)>(
                serde_json::json!([
                    case["fors_leaves"],
                    case["hypertree_index"],
                    case["fors_public_key"],
                    case["one_time_counters"],
                    case["layer_roots"]
                ])
            )
            .unwrap(),
            "{name}"
        );
        if mode == KeyMode::Regular {
            assert_eq!(
                serde_json::json!(traced.omitted_siblings),
                case["omitted_siblings"],
                "{name}"
            );
        }
        let as_case = Case {
            name: "",
            comment: "",
            valid: true,
            public_key: public_key.to_vec(),
            message,
            signature: signature.to_vec(),
            inputs: Some(super::KeyInputs { secret, pk_seed }),
        };
        let counter = if mode == KeyMode::Custody {
            0
        } else {
            randomizer_counter(&as_case)
        };
        assert_eq!(counter, case["randomizer_counter"], "{name}");
    }
}

/// scheme-testing-1 on the crate's side: the crate decides every case as labelled.
#[test]
fn the_crate_decides_every_case_as_labelled() {
    for case in kat()["cases"].as_array().unwrap() {
        let [public_key, message, signature] =
            ["public_key", "message", "signature"].map(|field| unhex(&case[field]));
        assert_eq!(
            Value::Bool(verify(&public_key, &message, &signature)),
            case["valid"],
            "{}",
            case["name"]
        );
    }
}

/// The crate's own rule-bending signer (`sign_with`) builds the same bytes as the reference
/// for every case both of them generate.
#[test]
fn the_crate_builds_the_same_rule_cases() {
    let on_disk: BTreeMap<&str, &Value> = kat()["cases"]
        .as_array()
        .unwrap()
        .iter()
        .map(|case| (case["name"].as_str().unwrap(), case))
        .collect();
    let mut built = cases();
    built.push(custody_case());
    for case in built {
        let disk = on_disk[case.name];
        assert_eq!(disk["comment"], case.comment, "{}", case.name);
        assert_eq!(disk["valid"], case.valid, "{}", case.name);
        assert_eq!(disk["public_key"], hex(&case.public_key), "{}", case.name);
        assert_eq!(disk["message"], hex(&case.message), "{}", case.name);
        assert_eq!(disk["signature"], hex(&case.signature), "{}", case.name);
        if case.inputs.is_some() {
            assert_eq!(mode_named(&disk["mode"]), mode_of(&case), "{}", case.name);
        }
    }
}

/// Signs every entry of `vectors/kat.json` "signatures" that `wanted` selects, one thread per
/// key, and compares the public key, the signature's SHA-256 and its counters.
fn replay(wanted: impl Fn(&Inputs) -> bool) -> usize {
    let mut by_key: BTreeMap<Inputs, Vec<&Value>> = BTreeMap::new();
    for entry in kat()["signatures"].as_array().unwrap() {
        let key = inputs(entry);
        if wanted(&key) {
            by_key.entry(key).or_default().push(entry);
        }
    }
    let count = by_key.values().map(Vec::len).sum();
    std::thread::scope(|scope| {
        for (key_inputs, entries) in &by_key {
            scope.spawn(move || {
                let counting = super::counting_inputs();
                let owned;
                let key =
                    if *key_inputs == (KeyMode::Custody as u8, counting.secret, counting.pk_seed) {
                        super::counting_custody_key()
                    } else {
                        owned = build(*key_inputs);
                        &owned
                    };
                for entry in entries {
                    let name = entry["name"].as_str().unwrap();
                    let message = unhex(&entry["message"]);
                    let signature = key.sign(&message);
                    assert!(verify(&key.public_key(), &message, &signature), "{name}");
                    assert_eq!(hex(&key.public_key()), entry["public_key"], "{name}");
                    assert_eq!(
                        hex(&Sha256::digest(signature)),
                        entry["signature_sha256"],
                        "{name}"
                    );
                    let traced = trace(&key.public_key(), &message, &signature);
                    assert_eq!(
                        serde_json::json!(traced.counters),
                        entry["one_time_counters"],
                        "{name}"
                    );
                }
            });
        }
    });
    count
}

/// The public seed of the high-volume key that the vectors' custody case uses.
fn counting_seed() -> [u8; N] {
    core::array::from_fn(|i| (2 * N + i) as u8)
}

/// scheme-testing-2: message lengths at BLAKE2b block edges, all-zero and all-0xff inputs and
/// 20 seeded random cases, signed by regular keys.
#[test]
fn the_crate_reproduces_the_reference_signatures_of_regular_keys() {
    let count = replay(|(mode, _, _)| *mode == KeyMode::Regular as u8);
    assert!(count >= 30, "{count}");
}

/// scheme-testing-2: the same message lengths signed by one high-volume key.
#[test]
fn the_crate_reproduces_the_reference_signatures_of_one_high_volume_key() {
    let count =
        replay(|(mode, _, seed)| *mode == KeyMode::Custody as u8 && *seed == counting_seed());
    assert!(count >= 15, "{count}");
}

/// scheme-testing-2: every other high-volume key. Each takes a full top tree.
#[cfg(bonsai_scheduled)]
#[test]
fn scheduled_the_crate_reproduces_every_reference_signature() {
    let count = replay(|_| true);
    assert_eq!(count, kat()["signatures"].as_array().unwrap().len());
}

/// One-shot RFC 7693 hashing with the function a hash-table entry names.
fn one_shot(function: &Value, data: &[u8]) -> Vec<u8> {
    match function.as_str() {
        Some("BLAKE2s-256") => Blake2s256::digest(data).to_vec(),
        Some("BLAKE2b-512") => Blake2b512::digest(data).to_vec(),
        other => panic!("unknown hash {other:?}"),
    }
}

/// F, H and T input: the public seed padded with zeros to one block of the function, the
/// address, then the data.
fn seeded(function: &Value, seed: &[u8; N], address: &[u8], data: &[u8]) -> Vec<u8> {
    let block = if function == "BLAKE2s-256" { 64 } else { 128 };
    let mut input = seed.to_vec();
    input.resize(block, 0);
    input.extend(address);
    input.extend(data);
    one_shot(function, &input)[..N].to_vec()
}

/// scheme-testing-51: kat.json records the crate version, the parameter block and its hash,
/// and a hash table whose every entry names the function the crate computes for that role.
#[test]
fn kat_json_records_the_crate_and_the_hash_table_it_follows() {
    let kat = kat();
    assert_eq!(kat["crate_version"], env!("CARGO_PKG_VERSION"));
    assert_eq!(kat["parameter_block"], hex(&PARAMETER_BLOCK));
    assert_eq!(
        kat["parameter_block_blake2b"],
        hex(&one_shot(
            &kat["hash_table"]["parameters"],
            &PARAMETER_BLOCK
        ))
    );
    let table = &kat["hash_table"];
    let seed = [0x3a; N];
    let hashes = Hashes::new(&seed);
    let at = Position::new(1, 77);
    let (left, right) = ([0x11; N], [0x22; N]);
    let f_address = at.address(Kind::WotsChain, [77, 3, 4]);
    assert_eq!(
        hashes.f(f_address, &left).to_vec(),
        seeded(&table["f"], &seed, &f_address, &left)
    );
    let parent = at.tree_node(1, 5);
    assert_eq!(
        hashes.h(parent, &left, &right).to_vec(),
        seeded(&table["parent"], &seed, &parent, &[left, right].concat())
    );
    for (role, count) in [("fors_roots", 18), ("chain_ends", 53)] {
        let nodes = vec![left; count];
        let address = at.address(Kind::WotsPublicKey, [77, 0, 0]);
        assert_eq!(
            hashes.t(address, &nodes).to_vec(),
            seeded(&table[role], &seed, &address, nodes.as_flattened()),
            "{role}"
        );
    }
    let counter = 0x0102_0304u32.to_be_bytes();
    let (_, _, words) = wots::DigitSearch::new(&seed, at, &left).try_counter(&counter);
    let digit_input = [
        WOTS_LABEL,
        &seed,
        &at.address(Kind::WotsChain, [at.leaf, 0, 0]),
        &left,
        &counter,
    ]
    .concat();
    let digit: Vec<u8> = words.iter().flat_map(|word| word.to_be_bytes()).collect();
    assert_eq!(digit, one_shot(&table["digit"], &digit_input)[..N]);

    let public_key: [u8; PUBLIC_KEY_BYTES] = core::array::from_fn(|i| i as u8);
    let message = b"provenance";
    let inner = inner_hash(&left, &public_key, message);
    assert_eq!(
        inner.to_vec(),
        one_shot(
            &table["message"],
            &[MESSAGE_LABEL, &left, &public_key, message].concat()
        )
    );
    let digest_input = [
        &b"ZPQ-B2SB-160/DGST/v1"[..],
        &left,
        &public_key[..N],
        &inner,
        &[0; 4],
    ]
    .concat();
    assert_eq!(
        message_hash(&left, &public_key, message).to_vec(),
        one_shot(&table["message"], &digest_input)
    );

    // Every keyed call is keyed BLAKE2b-512: the secret seeds under the 40-byte secret, the
    // randomizer and the derived siblings under the 20-byte SK.prf.
    assert_eq!(table["keyed"], "BLAKE2b-512");
    let secret = [0x5c; 2 * N];
    let mut mac = Blake2bMac512::new_from_slice(&secret).unwrap();
    mac.update(
        &[
            b"ZPQ-B2SB-160/key/v1",
            &[0, 1][..],
            &Blake2b512::digest(PARAMETER_BLOCK),
        ]
        .concat(),
    );
    assert_eq!(
        derive_secrets(secret, KeyMode::Regular).1[..],
        mac.finalize().into_bytes()[..N]
    );
    let mut keyed = KeyedBlake2b::new(&left, &seed);
    keyed.update(b"tail");
    let mut mac = Blake2bMac512::new_from_slice(&left).unwrap();
    mac.update(&[&seed[..], b"tail"].concat());
    assert_eq!(keyed.finalize()[..], mac.finalize().into_bytes()[..]);

    // The parameter block ends with the parent hash's name exactly when the table says so.
    let name = table["parent"].as_str().unwrap().as_bytes();
    let suffix = [&(name.len() as u32).to_be_bytes()[..], name].concat();
    assert_eq!(
        Value::Bool(PARAMETER_BLOCK.ends_with(&suffix)),
        table["parameters_name_parent"]
    );
    assert_eq!(SIGNATURE_BYTES, kat["signature_bytes"]);
}

/// The check that decides a triple, by the names kat.json uses. The crate's verifier returns
/// only a verdict; this helper walks the same steps with the crate's internal functions.
fn rejection(public_key: &[u8], message: &[u8], signature: &[u8]) -> String {
    let Ok(public_key) = <[u8; PUBLIC_KEY_BYTES]>::try_from(public_key) else {
        return "pk-length".into();
    };
    if signature.len() != SIGNATURE_BYTES {
        return "sig-length".into();
    }
    let traced = trace(&public_key, message, signature);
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

/// scheme-testing-53: every case names the check that decides it, and the crate's steps
/// reach that check.
#[test]
fn every_case_names_the_check_that_decides_it() {
    for case in kat()["cases"].as_array().unwrap() {
        let name = case["name"].as_str().unwrap();
        let [public_key, message, signature] =
            ["public_key", "message", "signature"].map(|field| unhex(&case[field]));
        assert_eq!(
            rejection(&public_key, &message, &signature),
            case["reason"],
            "{name}"
        );
    }
}

/// Where the counter of `layer` starts in a signature.
pub(super) fn layer_offset(layer: usize) -> usize {
    N + FORS_TREES * FORS_PROOF_BYTES
        + (0..layer)
            .map(|below| WOTS_BYTES + N * HEIGHTS[below])
            .sum::<usize>()
}

/// scheme-testing-54: signatures whose counter uses the high bytes verify, and with that
/// counter's bytes reversed they reject. `is_canonical` waits for bonsai#23.
#[test]
fn high_counter_signatures_verify_and_reversed_counters_reject() {
    let mut seen = 0;
    for case in kat()["cases"].as_array().unwrap() {
        let name = case["name"].as_str().unwrap();
        let Some(rest) = name.strip_prefix("counter-at-least-") else {
            continue;
        };
        let layer: usize = rest.rsplit('-').next().unwrap().parse().unwrap();
        let [public_key, message, mut signature] =
            ["public_key", "message", "signature"].map(|field| unhex(&case[field]));
        assert!(verify(&public_key, &message, &signature), "{name}");
        let at = layer_offset(layer);
        let counter = u32::from_be_bytes(signature[at..at + 4].try_into().unwrap());
        assert!(counter >= 1 << 8, "{name}");
        signature[at..at + 4].reverse();
        assert!(!verify(&public_key, &message, &signature), "{name}");
        seen += 1;
    }
    assert_eq!(seen, 5);
}

fn node(value: &Value) -> [u8; N] {
    unhex(value).try_into().unwrap()
}

fn number(value: &Value) -> u32 {
    value.as_u64().unwrap().try_into().unwrap()
}

/// scheme-testing-55: the crate's internal functions reproduce one known answer per hash call
/// of the ZIP's hash table.
#[test]
fn the_crate_reproduces_every_function_answer() {
    let mut functions = BTreeMap::new();
    for entry in kat()["functions"].as_array().unwrap() {
        let function = entry["function"].as_str().unwrap();
        *functions.entry(function).or_insert(0) += 1;
        let output = entry.get("output").map(unhex).unwrap_or_default();
        let seeded = || Hashes::new(&node(&entry["pk_seed"]));
        let address = || -> [u8; 22] { unhex(&entry["address"]).try_into().unwrap() };
        let computed: Vec<u8> = match function {
            "F" => seeded().f(address(), &node(&entry["value"])).to_vec(),
            "parent" => seeded()
                .h(address(), &node(&entry["left"]), &node(&entry["right"]))
                .to_vec(),
            "T18" | "T53" => {
                let nodes: Vec<[u8; N]> = unhex(&entry["nodes"])
                    .chunks_exact(N)
                    .map(|chunk| chunk.try_into().unwrap())
                    .collect();
                seeded().t(address(), &nodes).to_vec()
            }
            "digit" => {
                let layer = number(&entry["layer"]) as usize;
                let index = (number(&entry["tree"]) << HEIGHTS[layer]) | number(&entry["leaf"]);
                let key = Position::new(layer, index);
                let search =
                    wots::DigitSearch::new(&node(&entry["pk_seed"]), key, &node(&entry["value"]));
                let (_, _, words) = search.try_counter(&number(&entry["counter"]).to_be_bytes());
                words.iter().flat_map(|word| word.to_be_bytes()).collect()
            }
            "I" | "D" => {
                let randomizer = node(&entry["randomizer"]);
                let public_key = unhex(&entry["public_key"]).try_into().unwrap();
                let message = unhex(&entry["message"]);
                if function == "I" {
                    inner_hash(&randomizer, &public_key, &message).to_vec()
                } else {
                    message_hash(&randomizer, &public_key, &message).to_vec()
                }
            }
            "P" => {
                assert_eq!(unhex(&entry["input"]), PARAMETER_BLOCK);
                Blake2b512::digest(PARAMETER_BLOCK).to_vec()
            }
            "derivation" => {
                let mode = [KeyMode::Regular, KeyMode::Custody][number(&entry["mode"]) as usize];
                let (seed, prf) = derive_secrets(unhex(&entry["secret"]).try_into().unwrap(), mode);
                assert_eq!(hex(&seed), entry["sk_seed"]);
                assert_eq!(hex(&prf), entry["sk_prf"]);
                continue;
            }
            "randomizer" | "sibling" => {
                let mut mac =
                    KeyedBlake2b::new(&unhex(&entry["sk_prf"]), &unhex(&entry["pk_seed"]));
                if function == "randomizer" {
                    mac.update(MESSAGE_LABEL);
                    mac.update(&unhex(&entry["message"]));
                    mac.update(&number(&entry["counter"]).to_be_bytes());
                } else {
                    mac.update(PRUNED_NODE_LABEL);
                    mac.update(&address());
                }
                mac.finalize()[..N].to_vec()
            }
            other => panic!("unknown function {other}"),
        };
        assert_eq!(hex(&computed), hex(&output), "{function}");
    }
    let expected = [
        ("D", 1),
        ("F", 1),
        ("I", 6),
        ("P", 1),
        ("T18", 1),
        ("T53", 1),
        ("derivation", 2),
        ("digit", 2),
        ("parent", 1),
        ("randomizer", 6),
        ("sibling", 1),
    ];
    assert_eq!(functions, expected.into_iter().collect());
}

/// scheme-testing-56: the generator-chosen edge signatures have the property their names
/// claim, read from the crate's own signatures.
#[test]
fn edge_signatures_have_their_named_property() {
    let custody = super::counting_custody_key();
    let regular = build((
        KeyMode::Regular as u8,
        super::counting_inputs().secret,
        super::counting_inputs().pk_seed,
    ));
    let mut seen = 0;
    for entry in kat()["signatures"].as_array().unwrap() {
        let name = entry["name"].as_str().unwrap();
        let message = unhex(&entry["message"]);
        let position = |key: &SigningKey| {
            let signature = key.sign(&message);
            let randomizer = signature[..N].try_into().unwrap();
            message_digest(&randomizer, &key.public_key(), &message).index
        };
        let holds = match name {
            "custody-all-pruned-bits-set" => {
                position(custody) & PRUNED_POSITION_BITS == PRUNED_POSITION_BITS
            }
            "custody-inside-the-live-range" => position(custody) & PRUNED_POSITION_BITS == 0,
            "custody-top-leaf-above-65000" => position(custody) >> 16 > 65_000,
            "regular-randomizer-first-try" => entry["randomizer_counter"] == 0,
            "regular-slowest-randomizer-of-4000" => {
                entry["randomizer_counter"].as_u64() > Some(2000)
            }
            "regular-swapped-secret-halves" => {
                let swapped = build(inputs(entry));
                swapped.public_key() != regular.public_key()
            }
            _ => continue,
        };
        assert!(holds, "{name}");
        seen += 1;
    }
    assert_eq!(seen, 6);
}
