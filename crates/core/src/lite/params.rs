//! Bonsai Lite. The full tree and wire format are shared by both signing modes.
pub use super::layout::*;

/// The sentences that differ by profile in the documentation of the shared signer and verifiers.
macro_rules! profile_doc {
    (sizes) => {
        "A public key is 36 bytes and a signature 8,954 bytes."
    };
    (budget) => {
        "See `docs/lite.md` for the Lite specification's per-key signing limits in the ideal compression model."
    };
    (canonical_cost) => {
        "That is about 4,600 digit hashes for an average signature."
    };
}
pub(crate) use profile_doc;

/// Bytes per tree node.
pub const N: usize = 18;
/// Number of FORS openings.
pub const FORS_TREES: usize = 17;
/// Authentication path length per opening.
pub const FORS_HEIGHT: usize = 10;
/// Required zero bits after the position in the message digest.
pub const GRIND_BITS: usize = 5;
/// Full layer heights in signing order, bottom first.
pub const HEIGHTS: [usize; 2] = [9, 12];
/// Number of position bits.
pub const TOTAL_HEIGHT: usize = 21;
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
    \x00\x00\x00\x11\
    \x00\x00\x00\x0a\
    \x00\x00\x00\x05\
    \x00\x00\x00\x02\
    \x00\x00\x00\x09\
    \x00\x00\x00\x07\
    \x00\x00\x00\x0c\
    \x00\x00\x00\x0a\
    \x00\x00\x00\x01\
    \x00\x00\x00\x90\
    \x00\x00\x00\x5b\
    \x00\x00\x00\x00\
    \x00\x00\x00\x04\
    \x00\x00\x00\x10ZPQMSGv1\0\0\0\0\0\0\0\0\
    \x00\x00\x00\x10ZPQDGSv1\0\0\0\0\0\0\0\0\
    \x00\x00\x00\x10ZPQRNDv1\0\0\0\0\0\0\0\0\
    \x00\x00\x00\x08ZPQWOTv1\
    \x00\x00\x00\x10ZPQPRNv1\0\0\0\0\0\0\0\0\
    \x00\x00\x00\x0bBLAKE2s-256";

const _: () = {
    assert!(WOTS_CHAINS == 144);
    assert!(PRUNED_POSITION_BITS == 0x180180);
    assert!(SIGNATURE_BYTES == 8954);
};
