//! Parameters of ZPQ-B2SB-160. Every size below follows from these.

pub use super::layout::*;

/// Bytes in a tree node, a secret value and each half of the public key.
pub const N: usize = 20;

/// Number of FORS trees opened by one signature.
pub const FORS_TREES: usize = 18;
/// Height of each FORS tree: the parents between a leaf and its root.
pub const FORS_HEIGHT: usize = 10;
/// Message-digest bits that select a leaf in one FORS tree.
pub const FORS_LEAF_BITS: usize = FORS_HEIGHT;
/// Children of a FORS parent.
pub const FORS_CHILDREN: usize = 2;
/// Bytes of a hash address.
pub const ADDRESS_BYTES: usize = 22;
/// Block size of the hash that compresses public key lists: BLAKE2b-512.
pub const LIST_BLOCK_BYTES: usize = 128;
/// Parameters later versions added. They follow the integers of the parameter block, and this
/// version has none.
pub(super) const LAYOUT_PARAMETERS: &[usize] = &[];
/// Message-digest bits that must be zero. The signer searches for a randomizer that meets this.
pub const GRIND_BITS: usize = 0;

/// Height of each hypertree layer, bottom layer first.
pub const HEIGHTS: [usize; 3] = [8, 8, 16];
/// Height of the whole hypertree: a signature selects one of `2^32` FORS keys.
pub const TOTAL_HEIGHT: usize = 32;
/// Height of the live subtree of each layer in a regular key, bottom layer first. A regular key
/// builds only these leaves and derives the omitted right sibling at every height above them.
pub const LIVE_HEIGHTS: [usize; 3] = [7, 7, 9];
/// Bits per one-time-signature digit. Chains have `2^3 - 1 = 7` steps.
pub const WOTS_DIGIT_BITS: usize = 3;
/// Leading bits of the digit hash that must be zero. The digits follow them.
pub const WOTS_LEADING_ZERO_BITS: usize = 1;
/// Required sum of the digits, which replaces a checksum.
pub const WOTS_DIGIT_SUM: u32 = 232;
/// The parameter block as `docs/spec.md` publishes it. Changing it on purpose means new keys for
/// every input: update this copy, the specification, the vectors and any device signer that pins
/// the same bytes together.
pub(super) const PUBLISHED_PARAMETER_BLOCK: &[u8; PARAMETER_BLOCK_BYTES] = b"\
    \x00\x00\x00\x14\
    \x00\x00\x00\x12\
    \x00\x00\x00\x0a\
    \x00\x00\x00\x00\
    \x00\x00\x00\x03\
    \x00\x00\x00\x08\
    \x00\x00\x00\x07\
    \x00\x00\x00\x08\
    \x00\x00\x00\x07\
    \x00\x00\x00\x10\
    \x00\x00\x00\x09\
    \x00\x00\x00\x03\
    \x00\x00\x00\x35\
    \x00\x00\x00\xe8\
    \x00\x00\x00\x01\
    \x00\x00\x00\x04\
    \x00\x00\x00\x10ZPQMSGv1\0\0\0\0\0\0\0\0\
    \x00\x00\x00\x10ZPQDGSv1\0\0\0\0\0\0\0\0\
    \x00\x00\x00\x10ZPQRNDv1\0\0\0\0\0\0\0\0\
    \x00\x00\x00\x08ZPQWOTv1\
    \x00\x00\x00\x10ZPQPRNv1\0\0\0\0\0\0\0\0\
    \x00\x00\x00\x0bBLAKE2s-256";

const _: () = {
    assert!(WOTS_CHAINS == 53);
    assert!(PRUNED_POSITION_BITS == 0xFE00_8080);
    assert!(SIGNATURE_BYTES == 7812);
};
