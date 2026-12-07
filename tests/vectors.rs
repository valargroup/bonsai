//! Checks of the public verifier and signer against the files under `vectors/`.
use sha2::{Digest, Sha256};
use std::{collections::BTreeMap, fs, path::Path};
use zpq_blake2_160::{verify, PUBLIC_KEY_BYTES, SIGNATURE_BYTES};
#[cfg(feature = "sign")]
use zpq_blake2_160::{KeyMode, SigningKey};

fn vector(name: &str) -> Vec<u8> {
    fs::read(
        Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("vectors")
            .join(name),
    )
    .unwrap()
}

#[test]
fn accepts_the_ten_fixture_signatures() {
    let key = vector("pk.bin");
    for number in 130..140 {
        let message = vector(&format!("{number}.msg"));
        let signature = vector(&format!("{number}.sig"));
        assert!(verify(&key, &message, &signature), "vector {number}");
    }
}

/// The high-volume triple of kat.json: a full top tree, position bit 31 set.
fn custody_triple() -> [Vec<u8>; 3] {
    let kat: serde_json::Value = serde_json::from_slice(&vector("kat.json")).unwrap();
    let case = kat["cases"]
        .as_array()
        .unwrap()
        .iter()
        .find(|case| case["name"] == "custody-high-position")
        .unwrap();
    ["public_key", "message", "signature"].map(|field| {
        let text = case[field].as_str().unwrap();
        (0..text.len())
            .step_by(2)
            .map(|i| u8::from_str_radix(&text[i..i + 2], 16).unwrap())
            .collect()
    })
}

#[test]
fn rejects_a_change_to_any_byte() {
    for [key, message, signature] in [
        [vector("pk.bin"), vector("130.msg"), vector("130.sig")],
        custody_triple(),
    ] {
        rejects_a_change_to_any_byte_of(key, message, signature);
    }
}

/// scheme-testing-17, fast part: one bit of every byte, in both profiles.
fn rejects_a_change_to_any_byte_of(key: Vec<u8>, message: Vec<u8>, signature: Vec<u8>) {
    assert!(verify(&key, &message, &signature));
    assert_eq!(key.len(), PUBLIC_KEY_BYTES);
    assert_eq!(signature.len(), SIGNATURE_BYTES);
    for position in 0..signature.len() {
        let mut changed = signature.clone();
        changed[position] ^= 1 << (position % 8);
        assert!(
            !verify(&key, &message, &changed),
            "signature byte {position}"
        );
    }
    for position in 0..key.len() {
        let mut changed = key.clone();
        changed[position] ^= 1 << (position % 8);
        assert!(
            !verify(&changed, &message, &signature),
            "public key byte {position}"
        );
    }
    for position in 0..message.len() {
        let mut changed = message.clone();
        changed[position] ^= 1 << (position % 8);
        assert!(
            !verify(&key, &changed, &signature),
            "message byte {position}"
        );
    }
}

#[test]
fn rejects_wrong_lengths() {
    let key = vector("pk.bin");
    let message = vector("130.msg");
    let signature = vector("130.sig");
    for length in [0, 1, PUBLIC_KEY_BYTES - 1, PUBLIC_KEY_BYTES + 1] {
        let mut resized = key.clone();
        resized.resize(length, 0);
        assert!(!verify(&resized, &message, &signature));
    }
    for length in [0, 1, SIGNATURE_BYTES - 1, SIGNATURE_BYTES + 1] {
        let mut resized = signature.clone();
        resized.resize(length, 0);
        assert!(!verify(&key, &message, &resized));
    }
    assert!(!verify(&key, &[], &signature));
}

/// Every file under `vectors/`, by name.
fn files() -> BTreeMap<String, Vec<u8>> {
    fs::read_dir(Path::new(env!("CARGO_MANIFEST_DIR")).join("vectors"))
        .unwrap()
        .map(|entry| {
            let path = entry.unwrap().path();
            let name = path.file_name().unwrap().to_str().unwrap().to_string();
            (name, fs::read(path).unwrap())
        })
        .collect()
}

fn unhex(text: &str) -> Result<Vec<u8>, String> {
    if !text.len().is_multiple_of(2) {
        return Err(format!("odd-length hex {text:.16}"));
    }
    (0..text.len())
        .step_by(2)
        .map(|i| u8::from_str_radix(&text[i..i + 2], 16).map_err(|error| error.to_string()))
        .collect()
}

fn hex(bytes: &[u8]) -> String {
    bytes.iter().map(|byte| format!("{byte:02x}")).collect()
}

/// The format version this reader knows. Files without `format_version` are `kat.json`
/// layouts, version 0.
const FORMAT_VERSION: u64 = 1;
const HEADER: [&str; 7] = [
    "scheme",
    "format_version",
    "key_label",
    "parameter_block",
    "parameter_block_blake2b",
    "crate_version",
    "source",
];
const LISTS: [&str; 4] = ["cases", "entries", "signatures", "functions"];

/// The keys of a JSON file's top-level object, in file order. serde_json's `Value` sorts them.
fn top_level_keys(data: &[u8]) -> Vec<String> {
    let (mut keys, mut depth, mut string, mut escaped) = (Vec::new(), 0usize, None, false);
    for (at, &byte) in data.iter().enumerate() {
        if let Some(start) = string {
            match byte {
                _ if escaped => escaped = false,
                b'\\' => escaped = true,
                b'"' => {
                    string = None;
                    let rest = data[at + 1..].iter().find(|b| !b.is_ascii_whitespace());
                    if depth == 1 && rest == Some(&b':') {
                        keys.push(String::from_utf8_lossy(&data[start..at]).into_owned());
                    }
                }
                _ => {}
            }
            continue;
        }
        match byte {
            b'"' => string = Some(at + 1),
            b'{' | b'[' => depth += 1,
            b'}' | b']' => depth = depth.saturating_sub(1),
            _ => {}
        }
    }
    keys
}

/// vector-testing-9: what a vector file's header lacks.
fn header_problems(data: &[u8]) -> Vec<String> {
    let keys = top_level_keys(data);
    let has = |field: &str| keys.iter().any(|key| key == field);
    let mut problems: Vec<String> = HEADER
        .iter()
        .filter(|field| !has(field))
        .map(|field| format!("no {field}"))
        .collect();
    let present: Vec<&str> = keys
        .iter()
        .map(String::as_str)
        .filter(|key| HEADER.contains(key))
        .collect();
    let ordered: Vec<&str> = HEADER.iter().copied().filter(|field| has(field)).collect();
    if present != ordered {
        problems.push("header fields out of order".to_string());
    }
    let first_list = keys.iter().position(|key| LISTS.contains(&key.as_str()));
    let last_header = keys.iter().rposition(|key| HEADER.contains(&key.as_str()));
    if let (Some(list), Some(header)) = (first_list, last_header) {
        if header > list {
            problems.push("a header field follows a list".to_string());
        }
    }
    problems
}

/// A case's key mode. The reader keeps its own copy of `KeyMode`, which only builds with the
/// signer, so that the verifier-only builds still check every file.
#[derive(Clone, Copy, Debug, PartialEq)]
enum Mode {
    Regular,
    Custody,
}

#[cfg(feature = "sign")]
fn key_mode(mode: Mode) -> KeyMode {
    match mode {
        Mode::Regular => KeyMode::Regular,
        Mode::Custody => KeyMode::Custody,
    }
}

/// The key inputs of a case: mode, the 40-byte secret K and the public seed S.
type KeyInputs = (Mode, [u8; 40], [u8; 20]);

/// One case of a vector file, in the same form whatever the file's layout.
struct Case {
    name: String,
    valid: bool,
    // Only the signer tests read this field.
    #[cfg_attr(not(feature = "sign"), allow(dead_code))]
    honest: bool,
    public_key: Vec<u8>,
    message: Vec<u8>,
    signature: Vec<u8>,
    // Only the signer tests read this field.
    #[cfg_attr(not(feature = "sign"), allow(dead_code))]
    key: Option<KeyInputs>,
}

/// A long message: byte i is i mod 251.
fn pattern(length: usize) -> Vec<u8> {
    (0..length).map(|i| (i % 251) as u8).collect()
}

/// vector-testing-9 and -10: the cases of a vector file. A version 1 file must have the whole
/// header. A version 0 file gives K as `sk_seed` and `sk_prf` before bonsai#49 and as `secret`
/// from it on; both give the same 40 bytes.
fn read(data: &[u8]) -> Result<(u64, Vec<Case>), String> {
    let document: serde_json::Value = serde_json::from_slice(data).map_err(|e| e.to_string())?;
    let version = match document.get("format_version") {
        None => 0,
        Some(value) => match value.as_u64() {
            Some(version) if version <= FORMAT_VERSION => version,
            _ => {
                return Err(format!(
                    "format_version {value} is not one this reader knows"
                ))
            }
        },
    };
    if version >= 1 {
        let problems = header_problems(data);
        if !problems.is_empty() {
            return Err(problems.join("; "));
        }
    }
    let text = |case: &serde_json::Value, field: &str| -> Result<Vec<u8>, String> {
        unhex(case[field].as_str().ok_or(format!("no {field}"))?)
    };
    let mut cases = Vec::new();
    for case in document["cases"].as_array().map_or(&[][..], Vec::as_slice) {
        let name = case["name"]
            .as_str()
            .ok_or("a case without a name")?
            .to_string();
        let secret = if case.get("sk_seed").is_some() || case.get("sk_prf").is_some() {
            if version != 0 {
                return Err(format!(
                    "{name}: sk_seed and sk_prf belong to version 0 only"
                ));
            }
            let mut secret = text(case, "sk_seed")?;
            secret.extend(text(case, "sk_prf")?);
            Some(secret)
        } else if case.get("secret").is_some() {
            Some(text(case, "secret")?)
        } else {
            None
        };
        let key = match (secret, case.get("mode").and_then(|mode| mode.as_str())) {
            (Some(secret), Some(mode)) => {
                let mode = match mode {
                    "regular" => Mode::Regular,
                    "custody" => Mode::Custody,
                    other => return Err(format!("{name}: unknown mode {other}")),
                };
                let secret = secret
                    .try_into()
                    .map_err(|_| format!("{name}: secret is 40 bytes"))?;
                let pk_seed = text(case, "pk_seed")?
                    .try_into()
                    .map_err(|_| format!("{name}: pk_seed is 20 bytes"))?;
                Some((mode, secret, pk_seed))
            }
            _ => None,
        };
        let message = if case.get("message").is_some() {
            text(case, "message")?
        } else {
            let length = case["message_length"]
                .as_u64()
                .ok_or(format!("{name}: no message"))?;
            let message = pattern(usize::try_from(length).unwrap());
            if case["message_sha256"] != hex(&Sha256::digest(&message)) {
                return Err(format!("{name}: message_sha256 does not match the pattern"));
            }
            message
        };
        cases.push(Case {
            valid: case["valid"].as_bool().ok_or(format!("{name}: no valid"))?,
            honest: case["honest"].as_bool().unwrap_or(false),
            public_key: text(case, "public_key")?,
            signature: text(case, "signature")?,
            message,
            key,
            name,
        });
    }
    Ok((version, cases))
}

const CASE_FILES: [&str; 3] = ["kat.json", "positive.json", "negative.json"];

/// vector-testing-7: the cases and fixtures the crate's verifier decides against the file.
fn verdict_problems(files: &BTreeMap<String, Vec<u8>>) -> Vec<String> {
    let mut problems = Vec::new();
    for name in CASE_FILES {
        let cases = match files.get(name).map(|data| read(data)) {
            Some(Ok((_, cases))) => cases,
            Some(Err(error)) => {
                problems.push(format!("{name}: {error}"));
                continue;
            }
            None => {
                problems.push(format!("no {name}"));
                continue;
            }
        };
        for case in cases {
            if verify(&case.public_key, &case.message, &case.signature) != case.valid {
                problems.push(format!("{name} {}: wrong verdict", case.name));
            }
        }
    }
    let empty = Vec::new();
    for number in 130..140 {
        let message = files.get(&format!("{number}.msg")).unwrap_or(&empty);
        let signature = files.get(&format!("{number}.sig")).unwrap_or(&empty);
        if !verify(files.get("pk.bin").unwrap_or(&empty), message, signature) {
            problems.push(format!("{number}.sig: rejected"));
        }
    }
    problems
}

/// vector-testing-7: the honest positives the crate's signer does not reproduce byte for byte
/// from K, S and mode.
#[cfg(feature = "sign")]
fn replay_problems(files: &BTreeMap<String, Vec<u8>>) -> (usize, Vec<String>) {
    let cases = match files.get("positive.json").map(|data| read(data)) {
        Some(Ok((_, cases))) => cases,
        Some(Err(error)) => return (0, vec![format!("positive.json: {error}")]),
        None => return (0, vec!["no positive.json".to_string()]),
    };
    let mut keys: Vec<(KeyInputs, SigningKey)> = Vec::new();
    let mut problems = Vec::new();
    let mut replayed = 0;
    for case in cases.iter().filter(|case| case.honest) {
        let Some(inputs) = case.key else {
            problems.push(format!(
                "{}: an honest case without K, S and mode",
                case.name
            ));
            continue;
        };
        let at = match keys.iter().position(|(known, _)| *known == inputs) {
            Some(at) => at,
            None => {
                keys.push((
                    inputs,
                    SigningKey::from_seed(key_mode(inputs.0), inputs.1, inputs.2),
                ));
                keys.len() - 1
            }
        };
        let key = &keys[at].1;
        if key.public_key()[..] != case.public_key[..] {
            problems.push(format!("{}: another public key", case.name));
        } else if key.sign(&case.message)[..] != case.signature[..] {
            problems.push(format!("{}: another signature", case.name));
        }
        replayed += 1;
    }
    (replayed, problems)
}

/// vector-testing-8: what is wrong with `SHA256SUMS`.
fn sums_problems(files: &BTreeMap<String, Vec<u8>>) -> Vec<String> {
    let Some(sums) = files.get("SHA256SUMS") else {
        return vec!["no SHA256SUMS".to_string()];
    };
    let mut problems = Vec::new();
    let mut listed: BTreeMap<&str, usize> = BTreeMap::new();
    for (number, line) in String::from_utf8_lossy(sums).lines().enumerate() {
        let Some((digest, name)) = line.split_once("  ") else {
            problems.push(format!(
                "SHA256SUMS line {} is not a hash and a name",
                number + 1
            ));
            continue;
        };
        *listed
            .entry(
                files
                    .get_key_value(name)
                    .map_or("", |(key, _)| key.as_str()),
            )
            .or_default() += 1;
        match files.get(name) {
            None => problems.push(format!("SHA256SUMS names {name}, which is not a file")),
            Some(data) if hex(&Sha256::digest(data)) != digest => {
                problems.push(format!("{name} does not match its SHA256SUMS line"));
            }
            Some(_) => {}
        }
    }
    for name in files.keys() {
        let count = listed.get(name.as_str()).copied().unwrap_or(0);
        if (name == "SHA256SUMS" && count != 0) || (name != "SHA256SUMS" && count != 1) {
            problems.push(format!("SHA256SUMS lists {name} {count} times"));
        }
    }
    problems
}

/// vector-testing-7: the crate's verifier gives every case and fixture its recorded verdict.
#[test]
fn every_vector_case_gets_its_recorded_verdict() {
    assert_eq!(verdict_problems(&files()), Vec::<String>::new());
}

/// vector-testing-7: the crate's signer reproduces every honest positive.
#[cfg(feature = "sign")]
#[test]
fn the_signer_reproduces_every_honest_positive() {
    let (replayed, problems) = replay_problems(&files());
    assert_eq!(problems, Vec::<String>::new());
    assert!(replayed >= 20, "{replayed} honest positives");
}

/// vector-testing-8: `SHA256SUMS` lists every other file once, and every hash matches.
#[test]
fn sha256sums_lists_every_other_file_once() {
    assert_eq!(sums_problems(&files()), Vec::<String>::new());
}

/// vector-testing-9: every JSON vector file opens with the header.
#[test]
fn every_json_vector_file_opens_with_the_header() {
    let problems: Vec<String> = files()
        .iter()
        .filter(|(name, _)| name.ends_with(".json"))
        .flat_map(|(name, data)| {
            header_problems(data)
                .into_iter()
                .map(move |problem| format!("{name}: {problem}"))
        })
        .collect();
    assert_eq!(problems, Vec::<String>::new());
}

/// The text of a vector file with the line that sets a top-level field removed. The
/// generator writes each header field on its own line.
fn without_line(data: &[u8], field: &str) -> String {
    let text = String::from_utf8(data.to_vec()).unwrap();
    let prefix = format!("  \"{field}\": ");
    let kept: Vec<&str> = text
        .lines()
        .filter(|line| !line.starts_with(&prefix))
        .collect();
    assert_eq!(kept.len() + 1, text.lines().count(), "{field}");
    kept.join("\n")
}

/// vector-testing-9: the reader fails on a version 1 file without any one header field.
#[test]
fn the_reader_fails_on_each_missing_header_field() {
    let data = files()["hash_roles.json"].clone();
    assert!(read(&data).is_ok());
    for field in HEADER {
        if field == "format_version" {
            // Without the field a file is a version 0 layout; the header check still fails.
            assert!(header_problems(without_line(&data, field).as_bytes())
                .contains(&"no format_version".to_string()));
            continue;
        }
        let error = read(without_line(&data, field).as_bytes())
            .err()
            .unwrap_or_default();
        assert!(error.contains(&format!("no {field}")), "{field}: {error}");
    }
    let text = String::from_utf8(data).unwrap();
    let later = text.replacen(
        &format!("\"format_version\": {FORMAT_VERSION},"),
        &format!("\"format_version\": {},", FORMAT_VERSION + 1),
        1,
    );
    assert_ne!(later, text);
    assert!(read(later.as_bytes()).is_err());
}

/// vector-testing-10: case fixture-key-message-130 of `kat.json` at bonsai 6e6450d, before
/// bonsai#49, cut to its key fields. bonsai#49 renamed `sk_seed` and `sk_prf` to `secret`.
#[cfg(feature = "sign")]
const BEFORE_49: &str = r#"{"cases": [{"name": "fixture-key-message-130", "valid": true,
  "public_key": "c7dafd90b356690c2fc2e5f89bbe5174172acde0e6e5efb8f0ca93e7dad0e95e0b9cc46e37faacfd",
  "message": "", "signature": "", "mode": "regular",
  "sk_seed": "c5d8ff92b1546b0e2dc0e7fa99bc53761528cfe2",
  "sk_prf": "c6dbfc91b257680d2ec3e4f99abf5075162bcce1",
  "pk_seed": "c7dafd90b356690c2fc2e5f89bbe5174172acde0"}]}"#;

/// vector-testing-10: the layouts before and after bonsai#49 give the same K, and that K
/// rebuilds `pk.bin`.
#[cfg(feature = "sign")]
#[test]
fn the_reader_maps_both_kat_json_layouts_to_one_secret() {
    let after = BEFORE_49.replace(
        "\"sk_seed\": \"c5d8ff92b1546b0e2dc0e7fa99bc53761528cfe2\",\n  \"sk_prf\": \"",
        "\"secret\": \"c5d8ff92b1546b0e2dc0e7fa99bc53761528cfe2",
    );
    assert_ne!(after, BEFORE_49);
    let (before_version, before) = read(BEFORE_49.as_bytes()).unwrap();
    let (after_version, after) = read(after.as_bytes()).unwrap();
    let (current_version, current) = read(&files()["kat.json"]).unwrap();
    assert_eq!((before_version, after_version, current_version), (0, 0, 1));
    let current = current
        .into_iter()
        .find(|case| case.name == "fixture-key-message-130")
        .unwrap();
    assert_eq!(before[0].key, after[0].key);
    assert_eq!(before[0].key, current.key);
    let (mode, secret, pk_seed) = current.key.unwrap();
    let key = SigningKey::from_seed(key_mode(mode), secret, pk_seed);
    assert_eq!(key.public_key()[..], files()["pk.bin"][..]);
    assert_eq!(key.public_key()[..], before[0].public_key[..]);

    let version_1 = String::from_utf8(files()["positive.json"].clone()).unwrap();
    let start = version_1.find("\"secret\": \"").unwrap() + "\"secret\": \"".len();
    let secret = &version_1[start..start + 80];
    let renamed = version_1.replacen(
        &format!("\"secret\": \"{secret}\""),
        &format!(
            "\"sk_seed\": \"{}\", \"sk_prf\": \"{}\"",
            &secret[..40],
            &secret[40..]
        ),
        1,
    );
    assert_ne!(renamed, version_1);
    let error = read(renamed.as_bytes()).err().unwrap_or_default();
    assert!(error.contains("version 0 only"), "{error}");
}

/// vector-testing-13: each check above fails on a copy of the files with one byte of one
/// signature changed. The header check reads no signature, so it is not one of them.
#[test]
fn every_checker_fails_on_a_changed_signature() {
    let original = files();
    assert!(verdict_problems(&original).is_empty());
    assert!(sums_problems(&original).is_empty());

    let mut fixture = original.clone();
    fixture.get_mut("130.sig").unwrap()[100] ^= 1;
    assert!(!verdict_problems(&fixture).is_empty());
    assert!(!sums_problems(&fixture).is_empty());

    let mut positive = original.clone();
    let text = String::from_utf8(positive["positive.json"].clone()).unwrap();
    let start = text.find("\"signature\": \"").unwrap() + "\"signature\": \"".len();
    let changed = if &text[start + 200..start + 201] == "0" {
        "1"
    } else {
        "0"
    };
    let text = format!("{}{changed}{}", &text[..start + 200], &text[start + 201..]);
    positive.insert("positive.json".to_string(), text.into_bytes());
    assert!(read(&positive["positive.json"]).is_ok());
    assert!(!verdict_problems(&positive).is_empty());
    assert!(!sums_problems(&positive).is_empty());
    #[cfg(feature = "sign")]
    assert!(!replay_problems(&positive).1.is_empty());
}
