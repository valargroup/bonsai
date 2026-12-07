//! The verifier's hash work, against the hand-derived counts of scheme-testing-22. The trace
//! counters are process-wide, so this file's tests run one at a time.
#![cfg(feature = "trace")]

use std::sync::Mutex;
use zpq_blake2_160::{trace, verify, SIGNATURE_BYTES};

static SERIAL: Mutex<()> = Mutex::new(());

/// (accepted, F, H, T, digit hashes, message digests) of one verification.
fn cost(key: &[u8], message: &[u8], signature: &[u8]) -> (bool, [u32; 5]) {
    trace::reset();
    let accepted = verify(key, message, signature);
    let c = trace::counts();
    (accepted, [c.f, c.h, c.t, c.digits, c.message_digests])
}

/// A valid signature, or an edit that reaches the root: 18 + 3 * 139 F calls, 180 + 32
/// parents, four T calls, three digit hashes and one message digest.
const FULL: [u32; 5] = [435, 212, 4, 3, 1];

/// A rejection at the digit rule of `layer`.
fn at_layer(layer: u32) -> [u32; 5] {
    [
        18 + 139 * layer,
        180 + [0, 8, 16][layer as usize],
        1 + layer,
        layer + 1,
        1,
    ]
}

fn kat_cases() -> Vec<(String, String, [Vec<u8>; 3])> {
    let kat: serde_json::Value =
        serde_json::from_slice(include_bytes!("../vectors/kat.json")).unwrap();
    let unhex = |text: &serde_json::Value| -> Vec<u8> {
        let text = text.as_str().unwrap();
        (0..text.len())
            .step_by(2)
            .map(|i| u8::from_str_radix(&text[i..i + 2], 16).unwrap())
            .collect()
    };
    kat["cases"]
        .as_array()
        .unwrap()
        .iter()
        .map(|case| {
            (
                case["name"].as_str().unwrap().to_owned(),
                case["reason"].as_str().unwrap().to_owned(),
                ["public_key", "message", "signature"].map(|field| unhex(&case[field])),
            )
        })
        .collect()
}

#[test]
fn only_public_key_lists_use_the_wide_tree_hash() {
    let _serial = SERIAL.lock().unwrap_or_else(|e| e.into_inner());
    trace::reset();
    assert!(verify(
        include_bytes!("../vectors/pk.bin"),
        include_bytes!("../vectors/130.msg"),
        include_bytes!("../vectors/130.sig"),
    ));
    let calls = trace::counts();
    assert_eq!(calls.h, 180 + 32);
    assert_eq!(calls.t, 1 + 3);
    // Each seeded hash compresses its own public seed block once.
    assert_eq!(1 + calls.f + calls.h + 2 * calls.digits, 654);
    assert_eq!(1 + calls.t_blocks + 2 * calls.message_digests, 33);
}

/// scheme-testing-22: every kat.json case costs what the check that decides it predicts, and
/// no rejection costs more than a valid signature.
#[test]
fn every_case_costs_what_its_deciding_check_predicts() {
    let _serial = SERIAL.lock().unwrap_or_else(|e| e.into_inner());
    let mut reasons = std::collections::BTreeSet::new();
    for (name, reason, [key, message, signature]) in kat_cases() {
        let (accepted, counts) = cost(&key, &message, &signature);
        let expected = match reason.as_str() {
            "ok" | "root-mismatch" => FULL,
            "pk-length" | "sig-length" => [0; 5],
            layer => at_layer(u32::from(layer.as_bytes()[5] - b'0')),
        };
        assert_eq!((accepted, counts), (reason == "ok", expected), "{name}");
        for (part, full) in counts.iter().zip(FULL) {
            assert!(*part <= full, "{name}");
        }
        reasons.insert(reason);
    }
    assert_eq!(reasons.len(), 10);
}

/// scheme-testing-22: random bytes of the right lengths stop at the bottom digit hash.
#[test]
fn random_bytes_stop_at_the_bottom_digit_hash() {
    let _serial = SERIAL.lock().unwrap_or_else(|e| e.into_inner());
    let mut state = 0x9E37_79B9_7F4A_7C15u64;
    let mut noise = |length: usize| -> Vec<u8> {
        (0..length)
            .map(|_| {
                state ^= state << 13;
                state ^= state >> 7;
                state ^= state << 17;
                state as u8
            })
            .collect()
    };
    let mut at_bottom = 0;
    for _ in 0..50 {
        let (key, message, signature) = (noise(40), noise(32), noise(SIGNATURE_BYTES));
        let (accepted, counts) = cost(&key, &message, &signature);
        assert!(!accepted);
        // A random digit hash passes with chance 1 in 4,141.
        at_bottom += usize::from(counts == at_layer(0));
    }
    assert!(at_bottom >= 49, "{at_bottom}");
}
