//! Prints the reference signer's public key for fixture key 0, then its signature of each message
//! given in hex, one hex line each. The emulator checks compare the app's signatures with these:
//! `cargo run --manifest-path ledger/signer-tests/Cargo.toml --example reference_sign -- <hex>...`
use zpq_blake2_160::{KeyMode, SigningKey};
use zpq_fixture_signer_tests::fixture;

fn main() {
    let key = SigningKey::from_seed(
        KeyMode::Regular,
        fixture::secret(0),
        fixture::public_seed(0),
    );
    println!("{}", hex(&key.public_key()));
    for message in std::env::args().skip(1) {
        let message: Vec<u8> = (0..message.len())
            .step_by(2)
            .map(|i| u8::from_str_radix(&message[i..i + 2], 16).expect("messages are hex"))
            .collect();
        println!("{}", hex(&key.sign(&message)));
    }
}

fn hex(bytes: &[u8]) -> String {
    bytes.iter().map(|byte| format!("{byte:02x}")).collect()
}
