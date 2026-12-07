//! Determinism and message identity through the public API (scheme-testing-26, -32).
#![cfg(feature = "sign")]
use std::thread;
use zpq_blake2_160::{verify, KeyMode, SigningKey};

const SECRET: [u8; 40] = {
    let mut secret = [0; 40];
    let mut i = 0;
    while i < 40 {
        secret[i] = i as u8;
        i += 1;
    }
    secret
};
const SEED: [u8; 20] = [0x5c; 20];

fn messages() -> Vec<Vec<u8>> {
    (0..16u8).map(|i| vec![i; usize::from(i) * 7]).collect()
}

/// scheme-testing-26: keys built twice from the same inputs, a rebuilt key, one key shared by
/// eight threads, reverse order and signing after other messages give the same signatures,
/// and repeated calls on one message release one value.
#[test]
fn every_way_of_signing_gives_one_signature_per_message() {
    for (mode, repeats) in [(KeyMode::Regular, 64), (KeyMode::Custody, 8)] {
        let first = SigningKey::from_seed(mode, SECRET, SEED);
        let messages = messages();
        let expected: Vec<_> = messages.iter().map(|m| first.sign(m)).collect();
        drop(first);
        let second = SigningKey::from_seed(mode, SECRET, SEED);
        for (message, signature) in messages.iter().zip(&expected).rev() {
            assert_eq!(second.sign(message), *signature);
            assert!(verify(&second.public_key(), message, signature));
        }
        // Eight threads share the key, each signing two messages after the others' history.
        thread::scope(|scope| {
            for worker in 0..8 {
                let (key, messages, expected) = (&second, &messages, &expected);
                scope.spawn(move || {
                    for index in [2 * worker, 15 - 2 * worker] {
                        assert_eq!(key.sign(&messages[index]), expected[index]);
                    }
                });
            }
        });
        let repeated: std::collections::BTreeSet<_> = (0..repeats)
            .map(|_| second.sign(&messages[3]).to_vec())
            .collect();
        assert_eq!(repeated.len(), 1);
    }
}

/// scheme-testing-32: fourteen raw messages, signed under both profiles, verify only for their
/// own bytes.
#[test]
fn raw_messages_verify_only_for_themselves() {
    let pattern =
        |length: usize| -> Vec<u8> { (0..length).map(|i| (i * 31 % 251) as u8).collect() };
    let messages: Vec<Vec<u8>> = vec![
        Vec::new(),
        vec![0],
        vec![0, 0],
        b"zcash\0".to_vec(),
        b"\xEF\xBB\xBFzcash".to_vec(),
        b"zcash".to_vec(),
        b"zcash\n".to_vec(),
        b"zcash\r\n".to_vec(),
        b"line one\nline two".to_vec(),
        b"line one\r\nline two".to_vec(),
        vec![0xFF],
        vec![0xFF; 32],
        pattern(1024),
        pattern(1 << 20),
    ];
    for mode in [KeyMode::Regular, KeyMode::Custody] {
        let key = SigningKey::from_seed(mode, SECRET, SEED);
        let public_key = key.public_key();
        let signatures: Vec<_> = messages.iter().map(|m| key.sign(m)).collect();
        for (i, signature) in signatures.iter().enumerate() {
            for (j, message) in messages.iter().enumerate() {
                assert_eq!(
                    verify(&public_key, message, signature),
                    i == j,
                    "{i} under {j}"
                );
            }
        }
    }
}
