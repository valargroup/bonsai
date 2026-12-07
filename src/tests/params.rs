//! scheme-testing-5: every parameter, label and wire offset against the signature ZIP's
//! "Parameters", "Encoding" and label tables. The expected values are typed from the ZIP and
//! the hand derivations in the comments, never read from `params.rs`.
use crate::params::*;
use std::vec::Vec;

#[test]
fn parameters_equal_the_zip_table() {
    assert_eq!(N, 20);
    assert_eq!(FORS_TREES, 18); // k
    assert_eq!(FORS_HEIGHT, 10); // a
    assert_eq!(GRIND_BITS, 0);
    assert_eq!(HEIGHTS, [8, 8, 16]); // h_0, h_1, h_2, bottom first
    assert_eq!(TOTAL_HEIGHT, 32); // h = 8 + 8 + 16
    assert_eq!(LIVE_HEIGHTS, [7, 7, 9]); // g_0, g_1, g_2
    assert_eq!(LIVE_HEIGHT, 9);
    assert_eq!(WOTS_DIGIT_BITS, 3);
    assert_eq!(WOTS_MAX_DIGIT, 7); // digits 0 to 7, seven chain steps
    assert_eq!(WOTS_LEADING_ZERO_BITS, 1);
    assert_eq!(WOTS_CHAINS, 53); // l
    assert_eq!(WOTS_DIGIT_SUM, 232); // sigma
    assert_eq!(WOTS_COUNTER_BYTES, 4);
    assert_eq!(WOTS_BYTES, 4 + 53 * 20);
    assert_eq!(FORS_PROOF_BYTES, 11 * 20);
    assert_eq!(PUBLIC_KEY_BYTES, 40);
    // "Encoding": 20 + 20k(a + 1) + d(4 + 20l) + 20h = 20 + 3,960 + 3,192 + 640.
    assert_eq!(SIGNATURE_BYTES, 7812);
}

#[test]
fn labels_equal_the_zip_table() {
    for (label, text, length) in [
        (MESSAGE_LABEL, "ZPQ-B2SB-160/FORS/v1", 20),
        (DIGEST_LABEL, "ZPQ-B2SB-160/DGST/v1", 20),
        (WOTS_LABEL, "ZPQ-B2SB-160/WOTS/v1", 20),
        (PRUNED_NODE_LABEL, "ZPQ-B2SB-160/pruned-node/v1", 27),
        (KEY_LABEL, "ZPQ-B2SB-160/key/v1", 19),
    ] {
        assert_eq!(label, text.as_bytes());
        assert_eq!(label.len(), length, "{text}");
    }
}

/// The 393 fields of a signature, in wire order: R, then per FORS tree a secret and ten
/// siblings, then per layer a counter, 53 chain values and the path.
fn fields() -> Vec<(&'static str, usize)> {
    let mut fields = Vec::from([("randomizer", N)]);
    for _ in 0..FORS_TREES {
        fields.push(("fors secret", N));
        fields.extend([("fors sibling", N); FORS_HEIGHT]);
    }
    for height in HEIGHTS {
        fields.push(("counter", WOTS_COUNTER_BYTES));
        fields.extend([("chain value", N); WOTS_CHAINS]);
        fields.extend(core::iter::repeat_n(("path node", N), height));
    }
    fields
}

#[test]
fn signature_fields_tile_the_encoding_table() {
    let fields = fields();
    // 1 + 18 * 11 + 3 * (1 + 53) + 32 = 393.
    assert_eq!(fields.len(), 393);
    let mut starts = Vec::new();
    let mut at = 0;
    for (_, length) in &fields {
        starts.push(at);
        at += length;
    }
    assert_eq!(at, SIGNATURE_BYTES);
    // The section boundaries of "Encoding" are field boundaries, and each starts its field.
    for (boundary, name) in [
        (0, "randomizer"),
        (20, "fors secret"),
        (3980, "counter"),
        (5044, "path node"),
        (5204, "counter"),
        (6268, "path node"),
        (6428, "counter"),
        (7492, "path node"),
    ] {
        let index = starts.iter().position(|&start| start == boundary).unwrap();
        assert_eq!(fields[index].0, name, "byte {boundary}");
    }
}

#[test]
fn derived_widths_match_the_hand_derivations() {
    // "Message digest": eighteen ten-bit indices and a 32-bit position, 212 of 512 bits.
    assert_eq!(
        FORS_TREES * FORS_HEIGHT + GRIND_BITS + TOTAL_HEIGHT,
        18 * 10 + 32
    );
    // "Digit hash": one leading bit and 53 three-bit digits fill the 160-bit G.
    assert_eq!(
        WOTS_LEADING_ZERO_BITS + WOTS_CHAINS * WOTS_DIGIT_BITS,
        3 * 53 + 1
    );
    assert_eq!(3 * 53 + 1, 8 * N);
    // "Verification": each layer advances its chains 53 * 7 - 232 = 139 steps.
    assert_eq!(WOTS_CHAINS as u32 * WOTS_MAX_DIGIT - WOTS_DIGIT_SUM, 139);
}

#[test]
fn pruned_position_bits_are_the_bits_above_each_live_height() {
    // Bottom layer: positions bits 0 to 7, live below bit 7. Middle: bits 8 to 15, live
    // below bit 15. Top: bits 16 to 31, live below bit 25.
    let expected = (1 << 7) | (1 << 15) | (25..32).fold(0u32, |mask, bit| mask | 1 << bit);
    assert_eq!(expected, 0xFE00_8080);
    assert_eq!(PRUNED_POSITION_BITS, expected);
    assert_eq!(PRUNED_POSITION_BITS.count_ones(), 9);
}
