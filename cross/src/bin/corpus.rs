//! device-testing-25: honest signatures for the verifier corpus, made on the host.
//!
//! `corpus SAMPLES PADDING` writes two tab-separated files of `label, public key, message,
//! signature` in hexadecimal. SAMPLES holds 544 signatures: eight keys per mode, 34 messages per
//! key. PADDING holds 256 signatures: one key per mode and every message length from 4,032 to
//! 4,159 bytes, which covers each position of the message against BLAKE2's 64- and 128-byte
//! blocks.
use std::{env, fmt::Write as _, fs};
use zpq_blake2_160::{KeyMode, SigningKey};

const MODES: [(KeyMode, &str); 2] = [(KeyMode::Regular, "regular"), (KeyMode::Custody, "custody")];

fn hex(bytes: &[u8]) -> String {
    bytes.iter().fold(String::new(), |mut out, b| {
        let _ = write!(out, "{b:02x}");
        out
    })
}

fn key(mode: KeyMode, seed: u8) -> SigningKey {
    let secret = std::array::from_fn(|i| seed.wrapping_mul(53) ^ (i as u8).wrapping_mul(7));
    let pk_seed = std::array::from_fn(|i| seed.wrapping_add(0x80) ^ (i as u8).wrapping_mul(11));
    SigningKey::from_seed(mode, secret, pk_seed)
}

fn message(seed: u8, index: usize, len: usize) -> Vec<u8> {
    (0..len)
        .map(|i| (i as u8).wrapping_mul(31) ^ seed ^ (index as u8))
        .collect()
}

fn row(out: &mut String, label: &str, key: &SigningKey, message: &[u8]) {
    let signature = key.sign(message);
    let _ = writeln!(
        out,
        "{label}\t{}\t{}\t{}",
        hex(&key.public_key()),
        hex(message),
        hex(&signature)
    );
}

fn main() {
    let mut args = env::args().skip(1);
    let (samples, padding) = (args.next().expect("SAMPLES"), args.next().expect("PADDING"));
    let mut out = String::new();
    for seed in 0..8u8 {
        for (mode, name) in MODES {
            let key = key(mode, seed);
            for index in 0..34 {
                // Lengths 0 to 259, with the 52- and 55-byte spend messages included.
                let len = match index {
                    0 => 52,
                    1 => 55,
                    _ => (index * 61 + usize::from(seed) * 7) % 260,
                };
                row(
                    &mut out,
                    &format!("{name}-{seed}-{index}"),
                    &key,
                    &message(seed, index, len),
                );
            }
        }
    }
    fs::write(samples, out).unwrap();
    let mut out = String::new();
    for (mode, name) in MODES {
        let key = key(mode, 200);
        for len in 4032..4160 {
            row(
                &mut out,
                &format!("{name}-padding-{len}"),
                &key,
                &message(200, len, len),
            );
        }
    }
    fs::write(padding, out).unwrap();
}
