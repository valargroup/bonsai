//! Checks of the public verifier against the checked-in signatures.
use std::{fs, path::Path};
use zpq_blake2_160::params::{FORS_PROOF_BYTES, FORS_TREES, N, WOTS_BYTES, WOTS_COUNTER_BYTES};
use zpq_blake2_160::{is_canonical, verify, PUBLIC_KEY_BYTES, SIGNATURE_BYTES};

fn vector(name: &str) -> Vec<u8> {
    fs::read(
        Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("vectors")
            .join(name),
    )
    .unwrap()
}

#[test]
fn accepts_the_ten_fixture_signatures() {
    let key = vector("pk.bin");
    for number in 130..140 {
        let message = vector(&format!("{number}.msg"));
        let signature = vector(&format!("{number}.sig"));
        assert!(verify(&key, &message, &[], &signature), "vector {number}");
        assert!(
            is_canonical(&key, &message, &[], &signature),
            "vector {number}"
        );
    }
}

#[test]
fn canonicality_checks_the_second_counter_group() {
    let key = vector("boundary.pk");
    let message = b"Bonsai canonical counter boundary";
    let start = N + FORS_TREES * FORS_PROOF_BYTES;
    // Both counters qualify in the second group. Skipping that group would
    // incorrectly accept the second signature as canonical.
    for (name, counter, canonical) in [
        ("boundary-first.sig", 78_822_u32, true),
        ("boundary-next.sig", 81_148_u32, false),
    ] {
        let signature = vector(name);
        assert_eq!(
            signature[start..start + WOTS_COUNTER_BYTES],
            counter.to_be_bytes(),
            "{name}"
        );
        assert!(verify(&key, message, &[], &signature), "{name}");
        assert_eq!(
            is_canonical(&key, message, &[], &signature),
            canonical,
            "{name}"
        );
    }
}

#[test]
fn rejects_a_change_to_any_byte() {
    let key = vector("pk.bin");
    let message = vector("130.msg");
    let signature = vector("130.sig");
    assert_eq!(key.len(), PUBLIC_KEY_BYTES);
    assert_eq!(signature.len(), SIGNATURE_BYTES);
    for position in 0..signature.len() {
        let mut changed = signature.clone();
        changed[position] ^= 1 << (position % 8);
        assert!(
            !verify(&key, &message, &[], &changed),
            "signature byte {position}"
        );
    }
    for position in 0..key.len() {
        let mut changed = key.clone();
        changed[position] ^= 1 << (position % 8);
        assert!(
            !verify(&changed, &message, &[], &signature),
            "public key byte {position}"
        );
    }
    for position in 0..message.len() {
        let mut changed = message.clone();
        changed[position] ^= 1 << (position % 8);
        assert!(
            !verify(&key, &changed, &[], &signature),
            "message byte {position}"
        );
    }
}

#[test]
fn rejects_wrong_lengths() {
    let key = vector("pk.bin");
    let message = vector("130.msg");
    let signature = vector("130.sig");
    for length in [0, 1, PUBLIC_KEY_BYTES - 1, PUBLIC_KEY_BYTES + 1] {
        let mut resized = key.clone();
        resized.resize(length, 0);
        assert!(!verify(&resized, &message, &[], &signature));
        assert!(!is_canonical(&resized, &message, &[], &signature));
    }
    for length in [0, 1, SIGNATURE_BYTES - 1, SIGNATURE_BYTES + 1] {
        let mut resized = signature.clone();
        resized.resize(length, 0);
        assert!(!verify(&key, &message, &[], &resized));
        assert!(!is_canonical(&key, &message, &[], &resized));
    }
    assert!(!verify(&key, &[], &[], &signature));
    assert!(!is_canonical(&key, &[], &[], &signature));
}

#[test]
fn rejects_another_context() {
    let key = vector("pk.bin");
    let message = vector("130.msg");
    let signature = vector("130.sig");
    // The fixtures are signed under the empty context. A context of one zero byte gives
    // different hashed bytes, and so does any context over 255 bytes, which no signer accepts.
    for context in [&[0][..], b"x", &[0; 255], &[0; 256]] {
        assert!(!verify(&key, &message, context, &signature));
        assert!(!is_canonical(&key, &message, context, &signature));
    }
    // Moving bytes between the context and the message changes the encoded context length byte.
    let (head, tail) = message.split_at(4);
    assert!(!verify(&key, tail, head, &signature));
    assert!(!is_canonical(&key, tail, head, &signature));
}

#[test]
fn is_canonical_rejects_tampered_inputs() {
    let key = vector("pk.bin");
    let message = vector("130.msg");
    let signature = vector("130.sig");
    let first_wots = N + FORS_TREES * FORS_PROOF_BYTES;
    for position in [
        0,
        N,
        2 * N,
        first_wots + WOTS_COUNTER_BYTES - 1,
        first_wots + WOTS_COUNTER_BYTES,
        first_wots + WOTS_BYTES,
        SIGNATURE_BYTES - 1,
    ] {
        let mut changed = signature.clone();
        changed[position] ^= 1;
        assert!(
            !is_canonical(&key, &message, &[], &changed),
            "signature byte {position}"
        );
    }
    for position in [0, N - 1, N, PUBLIC_KEY_BYTES - 1] {
        let mut changed = key.clone();
        changed[position] ^= 1;
        assert!(
            !is_canonical(&changed, &message, &[], &signature),
            "public key byte {position}"
        );
    }
    let mut changed_message = message.clone();
    changed_message[0] ^= 1;
    assert!(!is_canonical(&key, &changed_message, &[], &signature));
}
