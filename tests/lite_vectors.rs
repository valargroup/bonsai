//! Reproducible, public test inputs. Set BONSAI_LITE_BLESS=1 to regenerate the four records.
#![cfg(all(feature = "lite", feature = "sign"))]

use std::path::Path;
use zpq_blake2_160::lite::{self, Error, KeyMode};

fn record(name: &str, bytes: &[u8]) {
    let path = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../vectors/lite")
        .join(name);
    if std::env::var("BONSAI_LITE_BLESS").as_deref() == Ok("1") {
        std::fs::write(&path, bytes).unwrap();
    }
    let expected = std::fs::read(&path).unwrap();
    assert_eq!(bytes.len(), expected.len(), "{name}");
    assert_eq!(
        bytes.iter().zip(expected).position(|(a, b)| *a != b),
        None,
        "first differing byte in {name}"
    );
}

fn restore(mode: KeyMode) -> lite::SigningKey {
    let mut secret = core::array::from_fn(|i| i as u8);
    let seed = core::array::from_fn(|i| i as u8 + 36 + 18 * mode as u8);
    let key = lite::SigningKey::from_seed(mode, &mut secret, seed);
    assert_eq!(key.mode(), mode);
    assert_eq!(secret, [0; 36]);
    key
}

#[test]
fn both_modes_restore_and_sign_ordinary_messages_and_the_hinoki_fixture() {
    for (mode, label) in [(KeyMode::Regular, "regular"), (KeyMode::Custody, "custody")] {
        let key = restore(mode);
        let pk = key.public_key();
        let restored = restore(mode);
        assert_eq!(pk, restored.public_key());
        for (name, msg, context) in [
            ("hinoki", &[0x5a; 32][..], b"ZcashT".as_slice()),
            ("message", b"Bonsai v2\0message", b"wallet"),
        ] {
            let sig = key.sign(msg, context).unwrap();
            assert!(lite::verify(&pk, msg, context, &sig));
            assert!(lite::is_canonical(&pk, msg, context, &sig));
            assert!(restored.sign(msg, context).unwrap() == sig);
            let bytes = [pk.as_slice(), msg, &sig].concat();
            record(&format!("{label}-{name}.bin"), &bytes);
        }
        for context in [b"".as_slice(), &[0xab; 255]] {
            let sig = key.sign(b"", context).unwrap();
            assert!(lite::verify(&pk, b"", context, &sig));
        }
        assert_eq!(key.sign(b"", &[0; 256]).unwrap_err(), Error::ContextTooLong);
    }
}
