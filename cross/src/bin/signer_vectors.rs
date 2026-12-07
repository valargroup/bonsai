//! device-testing-22: the crate signer reproduces the published key and the ten numbered
//! signatures of `vectors/`. The scheduled job runs it under QEMU armv7 (Cortex-A15); the host
//! run is its control.
//!
//! The fixture key follows the Ledger fixture rule of `docs/ledger.md`: byte `i` of the block for
//! role `r` is `(r ^ 0xc0) ^ (29 * i)`. The secret is the blocks of roles 5 and 6, and the public
//! seed is the block of role 7.
use std::{env, fs, path::PathBuf, process::ExitCode};
use zpq_blake2_160::{verify, KeyMode, SigningKey};

fn block(role: u8) -> [u8; 20] {
    std::array::from_fn(|i| (role ^ 0xc0) ^ (i as u8).wrapping_mul(29))
}

fn main() -> ExitCode {
    let vectors = PathBuf::from(
        env::args_os()
            .nth(1)
            .expect("usage: signer-vectors VECTORS_DIR"),
    );
    let read = |name: &str| fs::read(vectors.join(name)).unwrap_or_else(|e| panic!("{name}: {e}"));
    let mut secret = [0; 40];
    secret[..20].copy_from_slice(&block(5));
    secret[20..].copy_from_slice(&block(6));
    let key = SigningKey::from_seed(KeyMode::Regular, secret, block(7));
    let mut failures = Vec::new();
    if key.public_key().as_slice() != read("pk.bin") {
        failures.push("pk.bin".to_string());
    }
    for number in 130..140 {
        let message = read(&format!("{number}.msg"));
        let signature = key.sign(&message);
        if signature.as_slice() != read(&format!("{number}.sig")) {
            failures.push(format!("{number}.sig"));
        }
        if !verify(&key.public_key(), &message, &signature) {
            failures.push(format!("{number}: own signature rejected"));
        }
    }
    if failures.is_empty() {
        println!("device-testing-22: the public key and all ten signatures match");
        ExitCode::SUCCESS
    } else {
        eprintln!("device-testing-22: mismatches: {failures:?}");
        ExitCode::FAILURE
    }
}
