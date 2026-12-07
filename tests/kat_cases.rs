//! scheme-testing-58: the public verifier decides every kat.json case, and the packed corpus
//! that host/pack_corpus.py writes, as labelled. The scheduled workflow runs this file on a
//! 32-bit big-endian target under QEMU and in WebAssembly, without the signer.
use zpq_blake2_160::verify;

fn unhex(text: &str) -> Vec<u8> {
    (0..text.len())
        .step_by(2)
        .map(|i| u8::from_str_radix(&text[i..i + 2], 16).unwrap())
        .collect()
}

#[test]
fn every_kat_case_is_decided_as_labelled() {
    let kat: serde_json::Value =
        serde_json::from_slice(include_bytes!("../vectors/kat.json")).unwrap();
    for case in kat["cases"].as_array().unwrap() {
        let [key, message, signature] = ["public_key", "message", "signature"]
            .map(|field| unhex(case[field].as_str().unwrap()));
        assert_eq!(
            verify(&key, &message, &signature),
            case["valid"].as_bool().unwrap(),
            "{}",
            case["name"]
        );
    }
}

/// Records of a big-endian u32 length and bytes for the key, message and signature, then one
/// byte: 1 when the triple is valid.
#[test]
fn every_packed_corpus_case_is_decided_as_labelled() {
    let Ok(path) = std::env::var("BONSAI_CORPUS") else {
        return;
    };
    let data = std::fs::read(path).unwrap();
    let mut at = 0;
    let mut cases = 0;
    while at < data.len() {
        let mut parts = Vec::new();
        for _ in 0..3 {
            let length = u32::from_be_bytes(data[at..at + 4].try_into().unwrap()) as usize;
            parts.push(&data[at + 4..at + 4 + length]);
            at += 4 + length;
        }
        let expected = data[at] == 1;
        at += 1;
        assert_eq!(
            verify(parts[0], parts[1], parts[2]),
            expected,
            "case {cases}"
        );
        cases += 1;
    }
    assert!(cases >= 150, "{cases}");
}
