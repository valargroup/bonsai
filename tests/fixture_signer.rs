//! scheme-testing-58: the signer reproduces `pk.bin` and signatures 130 to 139 through the
//! public API. The scheduled workflow also runs this file on 32-bit ARM under QEMU.
#![cfg(feature = "sign")]
use std::{fs, path::Path};
use zpq_blake2_160::{KeyMode, SigningKey};

fn unhex(text: &str) -> Vec<u8> {
    (0..text.len())
        .step_by(2)
        .map(|i| u8::from_str_radix(&text[i..i + 2], 16).unwrap())
        .collect()
}

#[test]
fn the_fixture_key_reproduces_pk_bin_and_every_fixture_signature() {
    let vectors = Path::new(env!("CARGO_MANIFEST_DIR")).join("vectors");
    let kat: serde_json::Value =
        serde_json::from_slice(&fs::read(vectors.join("kat.json")).unwrap()).unwrap();
    let case = kat["cases"]
        .as_array()
        .unwrap()
        .iter()
        .find(|case| case["name"] == "fixture-key-message-130")
        .unwrap();
    let secret = unhex(case["secret"].as_str().unwrap()).try_into().unwrap();
    let pk_seed = unhex(case["pk_seed"].as_str().unwrap()).try_into().unwrap();
    let key = SigningKey::from_seed(KeyMode::Regular, secret, pk_seed);
    assert_eq!(
        key.public_key()[..],
        fs::read(vectors.join("pk.bin")).unwrap()[..]
    );
    for number in 130..140 {
        let message = fs::read(vectors.join(format!("{number}.msg"))).unwrap();
        let expected = fs::read(vectors.join(format!("{number}.sig"))).unwrap();
        assert_eq!(key.sign(&message)[..], expected[..], "signature {number}");
    }
}
