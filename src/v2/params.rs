//! Version 2. The full tree and wire format are shared by both signing modes.
pub use super::layout::*;

/// Bytes per tree node.
pub const N: usize = 18;
/// The v2 parameter block commits to the compact hash address size.
pub(super) const ADDRESS_BYTES: usize = 10;
/// BLAKE2s-256 hashes the v2 public key lists.
pub(super) const LIST_BLOCK_BYTES: usize = 64;
/// Number of FORS openings.
pub const FORS_TREES: usize = 16;
/// Each of the seven levels contributes two ordered siblings.
pub const FORS_HEIGHT: usize = 7;
/// The digest chooses one of the first 2,048 leaves of each 2,187-leaf tree.
pub const FORS_LEAF_BITS: usize = 11;
/// Three children and a compact address fill one BLAKE2s block.
pub const FORS_CHILDREN: usize = 3;
/// Extra words after the counter length in the key derivation parameters.
pub(super) const LAYOUT_PARAMETERS: &[usize] = &[
    FORS_LEAF_BITS,
    FORS_CHILDREN,
    ADDRESS_BYTES,
    LIST_BLOCK_BYTES,
];
/// Required zero bits after the position in the message digest.
pub const GRIND_BITS: usize = 6;
/// Full layer heights in signing order, bottom first.
pub const HEIGHTS: [usize; 2] = [9, 11];
/// Number of position bits.
pub const TOTAL_HEIGHT: usize = 20;
/// Regular keys build the left subtree of each layer.
pub const LIVE_HEIGHTS: [usize; 2] = [7, 10];
/// Each chain has a single step.
pub const WOTS_DIGIT_BITS: usize = 1;
/// Every bit of the truncated digest is a digit.
pub const WOTS_LEADING_ZERO_BITS: usize = 0;
/// Required number of set bits in the digit string.
pub const WOTS_DIGIT_SUM: u32 = 91;

// Pinned independently of the computed block so an edit cannot silently change recovery.
pub(super) const PUBLISHED_PARAMETER_BLOCK: &[u8; PARAMETER_BLOCK_BYTES] = b"\
    \x00\x00\x00\x12\
    \x00\x00\x00\x10\
    \x00\x00\x00\x07\
    \x00\x00\x00\x06\
    \x00\x00\x00\x02\
    \x00\x00\x00\x09\
    \x00\x00\x00\x07\
    \x00\x00\x00\x0b\
    \x00\x00\x00\x0a\
    \x00\x00\x00\x01\
    \x00\x00\x00\x90\
    \x00\x00\x00\x5b\
    \x00\x00\x00\x00\
    \x00\x00\x00\x04\
    \x00\x00\x00\x0b\
    \x00\x00\x00\x03\
    \x00\x00\x00\x0a\
    \x00\x00\x00\x40\
    \x00\x00\x00\x10ZPQMSGv1\0\0\0\0\0\0\0\0\
    \x00\x00\x00\x10ZPQDGSv1\0\0\0\0\0\0\0\0\
    \x00\x00\x00\x10ZPQRNDv1\0\0\0\0\0\0\0\0\
    \x00\x00\x00\x08ZPQWOTv1\
    \x00\x00\x00\x10ZPQPRNv1\0\0\0\0\0\0\0\0\
    \x00\x00\x00\x0bBLAKE2s-256";

const _: () = {
    assert!(WOTS_CHAINS == 144);
    assert!(PRUNED_POSITION_BITS == 0x80180);
    assert!(FORS_PROOF_BYTES == 270);
    assert!(SIGNATURE_BYTES == 9890);
};
