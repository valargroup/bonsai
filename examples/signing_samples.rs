//! Prints signatures for host/test_signers.py and host/test_check_signatures.py: one JSON
//! object per line with the key inputs, the public key, the message and the signature.
//!
//!     cargo run --example signing_samples -- regular|custody COUNT [FIRST]
use std::env;
use zpq_blake2_160::{KeyMode, SigningKey};

fn hex(bytes: &[u8]) -> String {
    bytes.iter().map(|byte| format!("{byte:02x}")).collect()
}

fn main() {
    let arguments: Vec<String> = env::args().skip(1).collect();
    let mode = match arguments.first().map(String::as_str) {
        Some("regular") => KeyMode::Regular,
        Some("custody") => KeyMode::Custody,
        _ => panic!("usage: signing_samples regular|custody COUNT [FIRST]"),
    };
    let count: u32 = arguments[1].parse().unwrap();
    let first: u32 = arguments.get(2).map_or(0, |text| text.parse().unwrap());
    let secret: [u8; 40] = core::array::from_fn(|i| i as u8);
    let pk_seed: [u8; 20] = core::array::from_fn(|i| (40 + i) as u8);
    let key = SigningKey::from_seed(mode, secret, pk_seed);
    let name = if mode == KeyMode::Regular {
        "regular"
    } else {
        "custody"
    };
    for number in first..first + count {
        let message = format!("signing sample {number}").into_bytes();
        let signature = key.sign(&message);
        println!(
            "{{\"mode\": \"{name}\", \"secret\": \"{}\", \"pk_seed\": \"{}\", \"public_key\": \"{}\", \"message\": \"{}\", \"signature\": \"{}\"}}",
            hex(&secret),
            hex(&pk_seed),
            hex(&key.public_key()),
            hex(&message),
            hex(&signature)
        );
    }
}
