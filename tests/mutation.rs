//! scheme-testing-17, scheduled part: for one triple per profile, every single-bit flip of the
//! signature, public key and message, three other values of every signature byte, every other
//! value of each counter byte, and every prefix, suffix and proper prefix is rejected. About
//! 90,000 verifications; built only with `--cfg bonsai_scheduled`.
#![cfg(bonsai_scheduled)]

use std::{fs, path::Path, thread};
use zpq_blake2_160::{verify, SIGNATURE_BYTES};

/// Counter offsets: after R and 18 FORS proofs, then after each layer's chains and path.
const COUNTERS: [usize; 3] = [3980, 5204, 6428];

fn triples() -> Vec<[Vec<u8>; 3]> {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("vectors");
    let read = |name: &str| fs::read(root.join(name)).unwrap();
    let kat: serde_json::Value = serde_json::from_slice(&read("kat.json")).unwrap();
    let unhex = |text: &serde_json::Value| -> Vec<u8> {
        let text = text.as_str().unwrap();
        (0..text.len())
            .step_by(2)
            .map(|i| u8::from_str_radix(&text[i..i + 2], 16).unwrap())
            .collect()
    };
    let custody = kat["cases"]
        .as_array()
        .unwrap()
        .iter()
        .find(|case| case["name"] == "custody-high-position")
        .unwrap();
    vec![
        [read("pk.bin"), read("130.msg"), read("130.sig")],
        ["public_key", "message", "signature"].map(|field| unhex(&custody[field])),
    ]
}

/// Every edit of the triple, as (what, key, message, signature).
fn edits(key: &[u8], message: &[u8], signature: &[u8]) -> Vec<(String, [Vec<u8>; 3])> {
    let mut out = Vec::new();
    let triple = |k: &[u8], m: &[u8], s: &[u8]| [k.to_vec(), m.to_vec(), s.to_vec()];
    for bit in 0..8 * signature.len() {
        let mut changed = signature.to_vec();
        changed[bit / 8] ^= 0x80 >> (bit % 8);
        out.push((
            format!("signature bit {bit}"),
            triple(key, message, &changed),
        ));
    }
    for at in 0..signature.len() {
        for delta in [0x55, 0xAA, 0xFF] {
            let mut changed = signature.to_vec();
            changed[at] ^= delta;
            out.push((
                format!("signature byte {at} ^ {delta:#x}"),
                triple(key, message, &changed),
            ));
        }
    }
    for start in COUNTERS {
        for at in start..start + 4 {
            for value in 0..=255u8 {
                if value != signature[at] {
                    let mut changed = signature.to_vec();
                    changed[at] = value;
                    out.push((
                        format!("counter byte {at} = {value}"),
                        triple(key, message, &changed),
                    ));
                }
            }
        }
    }
    for bit in 0..8 * key.len() {
        let mut changed = key.to_vec();
        changed[bit / 8] ^= 0x80 >> (bit % 8);
        out.push((
            format!("key bit {bit}"),
            triple(&changed, message, signature),
        ));
    }
    for bit in 0..8 * message.len() {
        let mut changed = message.to_vec();
        changed[bit / 8] ^= 0x80 >> (bit % 8);
        out.push((
            format!("message bit {bit}"),
            triple(key, &changed, signature),
        ));
    }
    for length in 0..message.len() {
        out.push((
            format!("message prefix {length}"),
            triple(key, &message[..length], signature),
        ));
        out.push((
            format!("message suffix from {}", length + 1),
            triple(key, &message[length + 1..], signature),
        ));
    }
    for length in 0..key.len() {
        out.push((
            format!("key prefix {length}"),
            triple(&key[..length], message, signature),
        ));
    }
    for length in 0..signature.len() {
        out.push((
            format!("signature prefix {length}"),
            triple(key, message, &signature[..length]),
        ));
    }
    out
}

#[test]
fn scheduled_every_single_edit_is_rejected() {
    for [key, message, signature] in triples() {
        assert_eq!(signature.len(), SIGNATURE_BYTES);
        assert!(verify(&key, &message, &signature));
        let all = edits(&key, &message, &signature);
        let workers = thread::available_parallelism().map_or(4, |n| n.get());
        thread::scope(|scope| {
            for chunk in all.chunks(all.len().div_ceil(workers)) {
                scope.spawn(move || {
                    for (what, [k, m, s]) in chunk {
                        assert!(!verify(k, m, s), "{what}");
                    }
                });
            }
        });
    }
}
