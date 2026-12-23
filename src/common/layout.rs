//! Wire sizes and the parameter commitment, specialized by each enclosing version.
use super::params::{
    ADDRESS_BYTES, FORS_CHILDREN, FORS_HEIGHT, FORS_LEAF_BITS, FORS_TREES, GRIND_BITS, HEIGHTS,
    LAYOUT_PARAMETERS, LIVE_HEIGHTS, N, PUBLISHED_PARAMETER_BLOCK, TOTAL_HEIGHT, WOTS_DIGIT_BITS,
    WOTS_DIGIT_SUM, WOTS_LEADING_ZERO_BITS,
};
/// Height of the live subtree of the top layer in a regular key.
pub const LIVE_HEIGHT: usize = LIVE_HEIGHTS[HEIGHTS.len() - 1];
/// Position bits a regular key's randomizer must leave zero: in each layer, the bits that would
/// select a leaf outside the live subtree.
#[cfg_attr(not(feature = "sign"), allow(dead_code))]
pub(crate) const PRUNED_POSITION_BITS: u32 = {
    let mut mask = 0u32;
    let (mut layer, mut shift) = (0, 0);
    while layer < HEIGHTS.len() {
        let mut bit = LIVE_HEIGHTS[layer];
        while bit < HEIGHTS[layer] {
            mask |= 1 << (shift + bit);
            bit += 1;
        }
        shift += HEIGHTS[layer];
        layer += 1;
    }
    mask
};
/// Largest digit, and the number of hash steps in a full chain.
pub const WOTS_MAX_DIGIT: u32 = (1 << WOTS_DIGIT_BITS) - 1;
/// Chains in a one-time signature. There are no checksum chains.
pub const WOTS_CHAINS: usize = (8 * N - WOTS_LEADING_ZERO_BITS) / WOTS_DIGIT_BITS;
/// Bytes of the counter the signer searches to reach [`WOTS_DIGIT_SUM`].
pub const WOTS_COUNTER_BYTES: usize = 4;
/// Bytes of one one-time signature: the counter, then one value per chain.
pub const WOTS_BYTES: usize = WOTS_COUNTER_BYTES + WOTS_CHAINS * N;

/// Bytes of one FORS proof: a secret and its sibling path.
pub const FORS_PROOF_BYTES: usize = (1 + FORS_HEIGHT * (FORS_CHILDREN - 1)) * N;

/// Bytes of a public key: the public seed followed by the hypertree root.
pub const PUBLIC_KEY_BYTES: usize = 2 * N;
/// Bytes of a signature.
pub const SIGNATURE_BYTES: usize =
    N + FORS_TREES * FORS_PROOF_BYTES + HEIGHTS.len() * WOTS_BYTES + TOTAL_HEIGHT * N;

/// Bytes in the BLAKE2b personalization field.
pub(crate) const PERSONALIZATION_BYTES: usize = 16;
/// BLAKE2b personalization of the first stage of the message digest. Personalization changes the
/// initial state, separating this stage from other BLAKE2b roles even for identical input bytes.
pub(crate) const MESSAGE_PERSONALIZATION: &[u8; PERSONALIZATION_BYTES] =
    b"ZPQMSGv1\0\0\0\0\0\0\0\0";
/// BLAKE2b personalization of the second stage of the message digest.
pub(crate) const DIGEST_PERSONALIZATION: &[u8; PERSONALIZATION_BYTES] = b"ZPQDGSv1\0\0\0\0\0\0\0\0";
/// BLAKE2b personalization of the keyed randomizer derivation.
#[cfg_attr(not(feature = "sign"), allow(dead_code))]
pub(crate) const RANDOMIZER_PERSONALIZATION: &[u8; PERSONALIZATION_BYTES] =
    b"ZPQRNDv1\0\0\0\0\0\0\0\0";
/// Longest signing context, in bytes. Its length is encoded as one byte before it, as in FIPS 205.
pub const MAX_CONTEXT_BYTES: usize = 255;
/// BLAKE2s personalization for deriving one-time-signature digits.
pub(crate) const WOTS_PERSONALIZATION: &[u8; 8] = b"ZPQWOTv1";
/// Personalization for the derived right siblings that stand in for a regular key's omitted subtrees.
pub(crate) const PRUNED_NODE_PERSONALIZATION: &[u8; PERSONALIZATION_BYTES] =
    b"ZPQPRNv1\0\0\0\0\0\0\0\0";

/// The hash personalizations and the parent hash name in
/// [`PARAMETER_BLOCK`], in order.
const PARAMETER_LABELS: [&[u8]; 6] = [
    MESSAGE_PERSONALIZATION,
    DIGEST_PERSONALIZATION,
    RANDOMIZER_PERSONALIZATION,
    WOTS_PERSONALIZATION,
    PRUNED_NODE_PERSONALIZATION,
    b"BLAKE2s-256",
];
/// The version's layout words follow the original parameter words.
const PARAMETER_INTEGERS: usize = 5 + 2 * HEIGHTS.len() + 5 + LAYOUT_PARAMETERS.len();
/// Bytes of [`PARAMETER_BLOCK`].
pub(crate) const PARAMETER_BLOCK_BYTES: usize = {
    let mut bytes = 4 * PARAMETER_INTEGERS;
    let mut label = 0;
    while label < PARAMETER_LABELS.len() {
        bytes += 4 + PARAMETER_LABELS[label].len();
        label += 1;
    }
    bytes
};

/// Every parameter and label that decides what a one-time key signs, in one encoding. The
/// derivation of both secret seeds hashes it, so a change to any of them gives unrelated
/// secrets instead of letting the same one-time keys sign other nodes or other digits.
///
/// Each integer is four bytes big-endian. Each label is its length as four bytes big-endian,
/// then its bytes. This is the only place the block is built, and it must equal
/// the published bytes for this version.
#[cfg_attr(not(feature = "sign"), allow(dead_code))]
pub(crate) const PARAMETER_BLOCK: [u8; PARAMETER_BLOCK_BYTES] = {
    let mut block = BlockWriter {
        bytes: [0; PARAMETER_BLOCK_BYTES],
        len: 0,
    };
    block.integer(N);
    block.integer(FORS_TREES);
    block.integer(FORS_HEIGHT);
    block.integer(GRIND_BITS);
    block.integer(HEIGHTS.len());
    let mut layer = 0;
    while layer < HEIGHTS.len() {
        block.integer(HEIGHTS[layer]);
        block.integer(LIVE_HEIGHTS[layer]);
        layer += 1;
    }
    block.integer(WOTS_DIGIT_BITS);
    block.integer(WOTS_CHAINS);
    block.integer(WOTS_DIGIT_SUM as usize);
    block.integer(WOTS_LEADING_ZERO_BITS);
    block.integer(WOTS_COUNTER_BYTES);
    let mut parameter = 0;
    while parameter < LAYOUT_PARAMETERS.len() {
        block.integer(LAYOUT_PARAMETERS[parameter]);
        parameter += 1;
    }
    let mut label = 0;
    while label < PARAMETER_LABELS.len() {
        block.label(PARAMETER_LABELS[label]);
        label += 1;
    }
    assert!(block.len == PARAMETER_BLOCK_BYTES);
    let mut at = 0;
    while at < PARAMETER_BLOCK_BYTES {
        assert!(
            block.bytes[at] == PUBLISHED_PARAMETER_BLOCK[at],
            "a parameter or label changed: that changes every key, see PUBLISHED_PARAMETER_BLOCK"
        );
        at += 1;
    }
    block.bytes
};

struct BlockWriter {
    bytes: [u8; PARAMETER_BLOCK_BYTES],
    len: usize,
}

impl BlockWriter {
    const fn integer(&mut self, value: usize) {
        assert!(value <= u32::MAX as usize);
        let bytes = (value as u32).to_be_bytes();
        let mut i = 0;
        while i < bytes.len() {
            self.bytes[self.len] = bytes[i];
            self.len += 1;
            i += 1;
        }
    }

    const fn label(&mut self, label: &[u8]) {
        self.integer(label.len());
        let mut i = 0;
        while i < label.len() {
            self.bytes[self.len] = label[i];
            self.len += 1;
            i += 1;
        }
    }
}

const _: () = {
    let mut total = 0;
    let mut layer = 0;
    while layer < HEIGHTS.len() {
        assert!(LIVE_HEIGHTS[layer] <= HEIGHTS[layer]);
        if ADDRESS_BYTES == 10 {
            assert!(HEIGHTS[layer] <= 16);
        }
        total += HEIGHTS[layer];
        layer += 1;
    }
    assert!(total == TOTAL_HEIGHT);
    assert!(ADDRESS_BYTES == 22 || ADDRESS_BYTES == 10);
    assert!(matches!(super::params::LIST_BLOCK_BYTES, 64 | 128));
    if ADDRESS_BYTES == 10 {
        // Four layer bits, sixteen tree bits and sixteen leaf bits. The first
        // layer has the most tree bits. The middle byte holds a chain or height.
        assert!(HEIGHTS.len() <= 16 && TOTAL_HEIGHT - HEIGHTS[0] <= 16);
        assert!(WOTS_CHAINS <= 256 && FORS_HEIGHT <= 255);
    }
    assert!(WOTS_LEADING_ZERO_BITS + WOTS_CHAINS * WOTS_DIGIT_BITS == N * 8);

    assert!(WOTS_DIGIT_SUM <= WOTS_CHAINS as u32 * WOTS_MAX_DIGIT);

    // The message digest is one BLAKE2b-512 output.
    assert!(FORS_TREES * FORS_LEAF_BITS + GRIND_BITS + TOTAL_HEIGHT <= 512);
    // Every selected leaf exists, and each parent fits one final BLAKE2s block.
    assert!(FORS_CHILDREN == 2 || FORS_CHILDREN == 3);
    assert!(ADDRESS_BYTES + FORS_CHILDREN * N <= 64);
    let leaves = FORS_CHILDREN.pow(FORS_HEIGHT as u32);
    assert!(1 << FORS_LEAF_BITS <= leaves);
    // The tree number and the position within a tree share a 32-bit index.
    assert!((FORS_TREES as u64) * (leaves.next_power_of_two() as u64) <= 1 << 32);
};
