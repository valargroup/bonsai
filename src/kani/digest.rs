//! The split of the message digest into FORS leaf indices and the position.
use super::spec;
use crate::hash::{message_digest, MessageDigest, MessageWithContext, Node};
use crate::params::{FORS_HEIGHT, FORS_TREES};

/// The crate's message digest for the 64-byte hash output `d`. Used with the
/// `message_hash_from_inputs` stub, which returns randomizer || public key || context[..4].
fn digest_of(d: &[u8; 64]) -> MessageDigest {
    let randomizer: Node = d[..20].try_into().unwrap();
    let public_key: [u8; 40] = d[20..60].try_into().unwrap();
    let context: [u8; 4] = d[60..].try_into().unwrap();
    message_digest(
        &randomizer,
        &public_key,
        MessageWithContext::new(&context, &[]).unwrap(),
    )
}

/// For any 64-byte D, leaf index t is bits [10t, 10t + 10), J is bits [180, 212) (ZIP 274 lines
/// 330-332, bit order "Notation"), every index is below 1,024, and no grinding check can
/// reject (the spec has none).
#[kani::proof]
#[kani::stub(
    crate::hash::message_hash,
    crate::hash::kani_stubs::message_hash_from_inputs
)]
fn digest_split() {
    assert_eq!((FORS_TREES, FORS_HEIGHT), (spec::K, spec::A));
    let d: [u8; 64] = kani::any();
    let digest = digest_of(&d);
    for t in 0..spec::K {
        assert_eq!(
            u64::from(digest.fors_leaves[t]),
            spec::int_from_bits(&d, spec::A * t, spec::A)
        );
        assert!(digest.fors_leaves[t] < 1024);
    }
    assert_eq!(u64::from(digest.index), spec::int_from_bits(&d, 180, 32));
    assert_eq!(digest.grind, 0);
    kani::cover!(digest.index >= 1 << 31, "top bit of J set");
    kani::cover!(digest.fors_leaves[12] == 1023, "index straddling bit 128");
    kani::cover!(
        digest.index & 0xFE00_8080 != 0,
        "a position no regular key signs"
    );
}

/// Bits 212..512 of D are never read: two digests that agree on bits 0..212 give the same
/// indices and position (ZIP 274 "Message digest").
#[kani::proof]
#[kani::stub(
    crate::hash::message_hash,
    crate::hash::kani_stubs::message_hash_from_inputs
)]
fn digest_tail_unread() {
    let d: [u8; 64] = kani::any();
    let mut other: [u8; 64] = kani::any();
    other[..26].copy_from_slice(&d[..26]);
    other[26] = (d[26] & 0xF0) | (other[26] & 0x0F);
    let (a, b) = (digest_of(&d), digest_of(&other));
    assert_eq!(a.fors_leaves, b.fors_leaves);
    assert_eq!(a.index, b.index);
    assert_eq!(a.grind, b.grind);
    kani::cover!(d != other, "digests differ after bit 212");
}

/// Flipping any one of bits 0..212 of D changes exactly one field: leaf index k / 10 for
/// k < 180, else J. So the 19 ranges neither overlap nor leave a gap.
#[kani::proof]
#[kani::stub(
    crate::hash::message_hash,
    crate::hash::kani_stubs::message_hash_from_inputs
)]
fn digest_bits_partition() {
    let d: [u8; 64] = kani::any();
    let k: usize = kani::any();
    kani::assume(k < 212);
    let mut flipped = d;
    flipped[k / 8] ^= 0x80 >> (k % 8);
    let (a, b) = (digest_of(&d), digest_of(&flipped));
    let mut changed = 0;
    for t in 0..spec::K {
        if a.fors_leaves[t] != b.fors_leaves[t] {
            assert!(k < 180 && k / 10 == t);
            changed += 1;
        }
    }
    if a.index != b.index {
        assert!(k >= 180);
        changed += 1;
    }
    assert_eq!(changed, 1);
}
