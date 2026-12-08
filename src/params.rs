//! Parameters of ZPQ-B2SB-160. Every size below follows from these.

/// Bytes in a tree node, a secret value and each half of the public key.
pub const N: usize = 20;

/// Number of FORS trees opened by one signature.
pub const FORS_TREES: usize = 15;
/// Height of each FORS tree.
pub const FORS_HEIGHT: usize = 11;
/// Message-digest bits that must be zero. The signer searches for a randomizer that meets this.
pub const GRIND_BITS: usize = 0;

/// Height of each hypertree layer, bottom layer first.
pub const HEIGHTS: [usize; 3] = [9, 9, 16];
/// Height of the whole hypertree: a signature selects one of `2^34` FORS keys.
pub const TOTAL_HEIGHT: usize = 34;
/// Live heights that [`PARAMETER_BLOCK`] binds, bottom layer first: the live height of each lower
/// layer in a key that prunes, and the smallest top live height a key may declare
/// ([`PruningSize::REGULAR`]).
///
/// This is the one definition of a pruned key's shape. The bottom layer prunes two bits and the
/// middle layer one, so a regular key signs at `2^(7 + 8 + 9)` positions. Every other value here,
/// the position mask and the published parameter block follow from it.
pub(crate) const PRUNED_LIVE_HEIGHTS: [usize; 3] = [7, 8, 9];

const TOP: usize = HEIGHTS.len() - 1;

/// How much of each hypertree layer a key builds. The value `b` is the height of the slice of
/// the top tree that the signer builds: leaves `0` to `2^b - 1`. Above that slice the signer
/// derives each omitted right sibling from `SK.prf`. A key with `b < 16` also builds only the
/// leftmost `2^7` leaves of each bottom tree and `2^8` of each middle tree it signs through
/// ([`PRUNED_LIVE_HEIGHTS`]), and searches randomizers until the signed position falls inside the
/// built parts. Whether the lower layers prune depends only on `b`, and key derivation hashes both
/// `b` and the parameter block, so one top key never signs lower roots pruned two ways. Key derivation hashes `b`, so each value gives an
/// unrelated key. Verification does not depend on it.
///
/// Valid values are 9 to 16. [`Self::REGULAR`] (9) suits hardware wallets and phones;
/// [`Self::HIGH_VOLUME`] (16) builds every tree in full. Values between them trade setup time
/// for a larger signing budget, for signers that cannot build the full top tree.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct PruningSize(u8);

impl PruningSize {
    /// Builds 512 top leaves: about ten seconds of setup on a hardware wallet. Budget 2^21
    /// signatures.
    pub const REGULAR: Self = Self(PRUNED_LIVE_HEIGHTS[TOP] as u8);
    /// Builds every tree in full. Budget 2^28 signatures.
    pub const HIGH_VOLUME: Self = Self(HEIGHTS[TOP] as u8);

    /// The pruning size `b`, or `None` outside 9 to 16.
    #[must_use]
    pub const fn new(b: u8) -> Option<Self> {
        if b >= Self::REGULAR.0 && b <= Self::HIGH_VOLUME.0 {
            Some(Self(b))
        } else {
            None
        }
    }

    /// The pruning size `b`: the byte that key derivation hashes.
    #[must_use]
    pub const fn get(self) -> u8 {
        self.0
    }

    /// Height of the built part of each layer, bottom layer first.
    #[must_use]
    pub const fn live_heights(self) -> [usize; 3] {
        if self.0 == Self::HIGH_VOLUME.0 {
            HEIGHTS
        } else {
            [
                PRUNED_LIVE_HEIGHTS[0],
                PRUNED_LIVE_HEIGHTS[1],
                self.0 as usize,
            ]
        }
    }

    /// Position bits the signer's randomizer must leave zero: in each layer, the bits that would
    /// select a leaf outside the built part.
    #[must_use]
    pub const fn position_mask(self) -> u64 {
        let live = self.live_heights();
        let mut mask = 0u64;
        let (mut layer, mut shift) = (0, 0);
        while layer < HEIGHTS.len() {
            let mut bit = live[layer];
            while bit < HEIGHTS[layer] {
                mask |= 1 << (shift + bit);
                bit += 1;
            }
            shift += HEIGHTS[layer];
            layer += 1;
        }
        mask
    }
}

/// Bits per one-time-signature digit. Chains have `2^3 - 1 = 7` steps.
pub const WOTS_DIGIT_BITS: usize = 3;
/// Largest digit, and the number of hash steps in a full chain.
pub const WOTS_MAX_DIGIT: u32 = (1 << WOTS_DIGIT_BITS) - 1;
/// Leading bits of the digit hash that must be zero. The digits follow them.
pub const WOTS_LEADING_ZERO_BITS: usize = 1;
/// Chains in a one-time signature: `159 / 3`. There are no checksum chains.
pub const WOTS_CHAINS: usize = (8 * N - WOTS_LEADING_ZERO_BITS) / WOTS_DIGIT_BITS;
/// Required sum of the digits, which replaces a checksum.
pub const WOTS_DIGIT_SUM: u32 = 232;
/// Bytes of the counter the signer searches to reach [`WOTS_DIGIT_SUM`].
pub const WOTS_COUNTER_BYTES: usize = 4;
/// Bytes of one one-time signature: the counter, then one value per chain.
pub const WOTS_BYTES: usize = WOTS_COUNTER_BYTES + WOTS_CHAINS * N;

/// Bytes of one FORS proof: a secret and its sibling path.
pub const FORS_PROOF_BYTES: usize = (1 + FORS_HEIGHT) * N;

/// Bytes of a public key: the public seed followed by the hypertree root.
pub const PUBLIC_KEY_BYTES: usize = 2 * N;
/// Bytes of a signature.
pub const SIGNATURE_BYTES: usize =
    N + FORS_TREES * FORS_PROOF_BYTES + HEIGHTS.len() * WOTS_BYTES + TOTAL_HEIGHT * N;

/// Label of the message hash. It opens the first stage of the message digest and follows the
/// public seed in the randomizer derivation.
pub(crate) const MESSAGE_LABEL: &[u8] = b"ZPQ-B2SB-160/FORS/v1";
/// Label of the second stage of the message digest. A label of its own keeps the two stages
/// apart whatever the message length.
pub(crate) const DIGEST_LABEL: &[u8] = b"ZPQ-B2SB-160/DGST/v1";
/// Label hashed when deriving one-time-signature digits.
pub(crate) const WOTS_LABEL: &[u8] = b"ZPQ-B2SB-160/WOTS/v1";
/// Label of the derived right siblings that stand in for a pruned key's omitted subtrees.
pub(crate) const PRUNED_NODE_LABEL: &[u8] = b"ZPQ-B2SB-160/pruned-node/v1";
/// Label of the secret seed derivation. After release, change its version for changes to the
/// construction that [`PARAMETER_BLOCK`] does not describe, such as the hash functions, the
/// address layout or how digits are read.
#[cfg_attr(not(feature = "sign"), allow(dead_code))]
pub(crate) const KEY_LABEL: &[u8] = b"ZPQ-B2SB-160/key/v1";

/// The scheme labels and parent hash name in [`PARAMETER_BLOCK`], in order.
const PARAMETER_LABELS: [&[u8]; 5] = [
    MESSAGE_LABEL,
    DIGEST_LABEL,
    WOTS_LABEL,
    PRUNED_NODE_LABEL,
    b"BLAKE2s-256",
];
/// Integers in [`PARAMETER_BLOCK`]: five, then two per layer, then five.
const PARAMETER_INTEGERS: usize = 5 + 2 * HEIGHTS.len() + 5;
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
/// [`PUBLISHED_PARAMETER_BLOCK`].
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
        block.integer(PRUNED_LIVE_HEIGHTS[layer]);
        layer += 1;
    }
    block.integer(WOTS_DIGIT_BITS);
    block.integer(WOTS_CHAINS);
    block.integer(WOTS_DIGIT_SUM as usize);
    block.integer(WOTS_LEADING_ZERO_BITS);
    block.integer(WOTS_COUNTER_BYTES);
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

/// The parameter block as `docs/spec.md` publishes it. The Ledger signer pins the same bytes.
/// Changing it on purpose means new keys for every input: update this copy, the Ledger copy,
/// the specification and the vectors together.
const PUBLISHED_PARAMETER_BLOCK: &[u8; PARAMETER_BLOCK_BYTES] = b"\
    \x00\x00\x00\x14\
    \x00\x00\x00\x0f\
    \x00\x00\x00\x0b\
    \x00\x00\x00\x00\
    \x00\x00\x00\x03\
    \x00\x00\x00\x09\
    \x00\x00\x00\x07\
    \x00\x00\x00\x09\
    \x00\x00\x00\x08\
    \x00\x00\x00\x10\
    \x00\x00\x00\x09\
    \x00\x00\x00\x03\
    \x00\x00\x00\x35\
    \x00\x00\x00\xe8\
    \x00\x00\x00\x01\
    \x00\x00\x00\x04\
    \x00\x00\x00\x14ZPQ-B2SB-160/FORS/v1\
    \x00\x00\x00\x14ZPQ-B2SB-160/DGST/v1\
    \x00\x00\x00\x14ZPQ-B2SB-160/WOTS/v1\
    \x00\x00\x00\x1bZPQ-B2SB-160/pruned-node/v1\
    \x00\x00\x00\x0bBLAKE2s-256";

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
        total += HEIGHTS[layer];
        layer += 1;
    }
    assert!(total == TOTAL_HEIGHT);
    assert!(WOTS_CHAINS == 53);
    // A pruned key keeps at least one leaf in each lower tree and builds no more than the full
    // tree, and the smallest pruning size fits the top tree.
    let mut layer = 0;
    while layer < TOP {
        assert!(PRUNED_LIVE_HEIGHTS[layer] <= HEIGHTS[layer]);
        layer += 1;
    }
    assert!(PRUNED_LIVE_HEIGHTS[TOP] < HEIGHTS[TOP]);
    // Positions are read into 64 bits.
    assert!(TOTAL_HEIGHT <= 64);
    assert!(PruningSize::REGULAR.position_mask() == 0x3_F802_0180);
    assert!(PruningSize::HIGH_VOLUME.position_mask() == 0);
    assert!(PruningSize::new(15).unwrap().position_mask() == 0x2_0002_0180);
    assert!(WOTS_DIGIT_SUM <= WOTS_CHAINS as u32 * WOTS_MAX_DIGIT);
    assert!(SIGNATURE_BYTES == 7492);
    // The message digest is one BLAKE2b-512 output.
    assert!(FORS_TREES * FORS_HEIGHT + GRIND_BITS + TOTAL_HEIGHT <= 512);
};
