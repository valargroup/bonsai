//! scheme-testing-60: times key setup, signing and verification of a valid, a random and a
//! root-reaching signature in both profiles at five message sizes, and checks the verifier's
//! hash counts against the hand-derived formulas.
//!
//!     cargo bench --features trace --bench scheme
//!
//! Checked signing (bonsai#42) is not on main. When it lands, this benchmark times it too and
//! flags checked signing above 2.1 times unchecked.
use std::time::Instant;
use zpq_blake2_160::{trace, verify, KeyMode, SigningKey, SIGNATURE_BYTES};

const SIZES: [usize; 5] = [32, 52, 1024, 65_536, 1 << 20];

/// Mean nanoseconds per call over `runs` calls.
fn time<T>(runs: u32, mut call: impl FnMut() -> T) -> f64 {
    let start = Instant::now();
    for _ in 0..runs {
        std::hint::black_box(call());
    }
    start.elapsed().as_nanos() as f64 / f64::from(runs)
}

/// F, H, T, digit hashes and message digests of one verification.
fn counts(key: &[u8], message: &[u8], signature: &[u8]) -> [u32; 5] {
    trace::reset();
    std::hint::black_box(verify(key, message, signature));
    let c = trace::counts();
    [c.f, c.h, c.t, c.digits, c.message_digests]
}

fn unhex(text: &str) -> Vec<u8> {
    (0..text.len())
        .step_by(2)
        .map(|i| u8::from_str_radix(&text[i..i + 2], 16).unwrap())
        .collect()
}

fn main() {
    println!("profile,operation,message_bytes,mean_ns");
    for (name, mode, runs) in [
        ("regular", KeyMode::Regular, 5),
        ("custody", KeyMode::Custody, 1),
    ] {
        let setup = time(runs, || SigningKey::from_seed(mode, [7; 40], [3; 20]));
        println!("{name},key setup,,{setup:.0}");
        let key = SigningKey::from_seed(mode, [7; 40], [3; 20]);
        let public_key = key.public_key();
        for size in SIZES {
            let message: Vec<u8> = (0..size).map(|i| (i * 31 % 251) as u8).collect();
            let signature = key.sign(&message);
            let sign = time(runs, || key.sign(&message));
            let valid = time(20, || verify(&public_key, &message, &signature));
            println!("{name},sign,{size},{sign:.0}");
            println!("{name},verify valid,{size},{valid:.0}");
            // 18 + 3 * 139 F, 180 + 32 H, 4 T, 3 digit hashes, 1 message digest.
            assert_eq!(
                counts(&public_key, &message, &signature),
                [435, 212, 4, 3, 1]
            );
        }
        let random: Vec<u8> = (0..SIGNATURE_BYTES)
            .map(|i| (i * 131 % 253) as u8)
            .collect();
        let reject = time(100, || verify(&public_key, b"random", &random));
        println!("{name},verify random,6,{reject:.0}");
    }
    // The root-reaching forgery of kat.json: every digit check passes, the root differs.
    let kat: serde_json::Value =
        serde_json::from_slice(include_bytes!("../vectors/kat.json")).unwrap();
    let case = kat["cases"]
        .as_array()
        .unwrap()
        .iter()
        .find(|case| case["name"] == "reground-randomizer-changed")
        .unwrap();
    let [key, message, signature] =
        ["public_key", "message", "signature"].map(|field| unhex(case[field].as_str().unwrap()));
    let forged = time(20, || verify(&key, &message, &signature));
    println!("regular,verify root-reaching,{},{forged:.0}", message.len());
    assert_eq!(counts(&key, &message, &signature), [435, 212, 4, 3, 1]);
}
