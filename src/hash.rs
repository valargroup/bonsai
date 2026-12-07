//! Hash functions, hash addresses and the Merkle path fold shared by signing and verification.
use crate::params::{
    DIGEST_LABEL, FORS_HEIGHT, FORS_TREES, GRIND_BITS, HEIGHTS, MESSAGE_LABEL, N, PUBLIC_KEY_BYTES,
    TOTAL_HEIGHT,
};
use blake2::{
    digest::{
        consts::{U32, U64},
        core_api::UpdateCore,
    },
    Blake2b512, Blake2bCore, Blake2s256, Blake2sCore, Digest,
};

pub(crate) type Node = [u8; N];
pub(crate) type Address = [u8; 22];

/// What a hash call computes, stored in the address. Every tree hash and chain step has its own
/// address. The one exception is the digit hash, which also uses kind 0 with chain and step zero:
/// it is kept apart from chain steps by its label prefix and its input length, not its address.
#[derive(Clone, Copy)]
pub(crate) enum Kind {
    WotsChain = 0,
    WotsPublicKey = 1,
    Tree = 2,
    Fors = 3,
    ForsRoots = 4,
    #[cfg_attr(not(feature = "sign"), allow(dead_code))]
    WotsSecret = 5,
    #[cfg_attr(not(feature = "sign"), allow(dead_code))]
    ForsSecret = 6,
}

/// One leaf of one hypertree tree: a one-time key, or at the bottom layer also a FORS key.
#[derive(Clone, Copy)]
pub(crate) struct Position {
    pub layer: usize,
    pub tree: u32,
    pub leaf: u32,
}

impl Position {
    /// Splits the index of a node within `layer` into its tree and its leaf in that tree.
    pub(crate) fn new(layer: usize, index: u32) -> Self {
        let height = HEIGHTS[layer];
        Self {
            layer,
            tree: index >> height,
            leaf: index & ((1 << height) - 1),
        }
    }

    /// The 22-byte address: layer, tree as eight bytes, kind, then three big-endian words.
    pub(crate) fn address(self, kind: Kind, words: [u32; 3]) -> Address {
        let mut out = [0; 22];
        out[0] = self.layer as u8;
        out[1..9].copy_from_slice(&u64::from(self.tree).to_be_bytes());
        out[9] = kind as u8;
        for (slot, word) in out[10..].chunks_exact_mut(4).zip(words) {
            slot.copy_from_slice(&word.to_be_bytes());
        }
        out
    }

    /// Address of a parent node in this position's tree.
    pub(crate) fn tree_node(self, height: u32, index: u32) -> Address {
        self.address(Kind::Tree, [0, height, index])
    }

    /// Address of a FORS node. `index` counts across all FORS trees at that height.
    pub(crate) fn fors_node(self, height: u32, index: u32) -> Address {
        self.address(Kind::Fors, [self.leaf, height, index])
    }
}

/// The two tree hashes, each started from the public seed padded to one hash block.
pub(crate) struct Hashes {
    pub pk_seed: Node,
    short: Blake2sCore<U32>,
    long: Blake2bCore<U64>,
}

impl Hashes {
    pub(crate) fn new(pk_seed: &Node) -> Self {
        // Every tree input continues with a 22-byte address. Only that guarantee
        // lets us compress the full seed block now with BLAKE2's final flag clear.
        let mut padded = [0; 128];
        padded[..N].copy_from_slice(pk_seed);
        let mut short = Blake2sCore::<U32>::default();
        let mut long = Blake2bCore::<U64>::default();
        short.update_blocks(core::slice::from_ref((&padded[..64]).into()));
        long.update_blocks(&[padded.into()]);
        Self {
            pk_seed: *pk_seed,
            short,
            long,
        }
    }

    /// F: one node to one node, with BLAKE2s-256. Used for chain steps, FORS leaves and secrets.
    pub(crate) fn f(&self, address: Address, value: &Node) -> Node {
        #[cfg(feature = "trace")]
        crate::trace::count_f();
        #[cfg(all(test, feature = "sign"))]
        crate::record::seeded(crate::record::Role::F, &self.pk_seed, 64, address, &[value]);
        truncate(
            &Blake2s256::from_core(self.short.clone())
                .chain_update(address)
                .chain_update(value)
                .finalize(),
        )
    }

    /// H hashes the address and both children in one final BLAKE2s block.
    pub(crate) fn h(&self, address: Address, left: &Node, right: &Node) -> Node {
        #[cfg(feature = "trace")]
        crate::trace::count_h();
        #[cfg(all(test, feature = "sign"))]
        crate::record::seeded(
            crate::record::Role::H,
            &self.pk_seed,
            64,
            address,
            &[left, right],
        );
        truncate(
            &Blake2s256::from_core(self.short.clone())
                .chain_update(address)
                .chain_update(left)
                .chain_update(right)
                .finalize(),
        )
    }

    /// T compresses the FORS roots or WOTS chain ends with BLAKE2b-512.
    pub(crate) fn t(&self, address: Address, nodes: &[Node]) -> Node {
        #[cfg(feature = "trace")]
        crate::trace::count_t(address.len() + nodes.len() * N);
        #[cfg(all(test, feature = "sign"))]
        crate::record::seeded(
            crate::record::Role::T,
            &self.pk_seed,
            128,
            address,
            &[nodes.as_flattened()],
        );
        truncate(
            &Blake2b512::from_core(self.long.clone())
                .chain_update(address)
                .chain_update(nodes.as_flattened())
                .finalize(),
        )
    }
}

fn truncate(digest: &[u8]) -> Node {
    let mut node = [0; N];
    node.copy_from_slice(&digest[..N]);
    node
}

/// Reads `count` bits starting at bit `start`, most significant bit of each byte first.
pub(crate) fn bits(data: &[u8], start: usize, count: usize) -> u32 {
    (start..start + count).fold(0, |value, bit| {
        (value << 1) | u32::from(data[bit / 8] >> (7 - bit % 8) & 1)
    })
}

/// What the message hash selects: a leaf in each FORS tree and a FORS key in the hypertree.
#[cfg_attr(test, derive(Clone, Copy, Debug, PartialEq, Eq))]
pub(crate) struct MessageDigest {
    pub fors_leaves: [u32; FORS_TREES],
    /// A signature is valid only if these bits are zero.
    pub grind: u32,
    /// Index of the FORS key among the `2^32` bottom leaves.
    pub index: u32,
}

/// The first stage of the message digest: BLAKE2b-512 over the message label, the randomizer, the
/// public key and the message.
pub(crate) fn inner_hash(
    randomizer: &Node,
    public_key: &[u8; PUBLIC_KEY_BYTES],
    message: &[u8],
) -> [u8; 64] {
    #[cfg(all(test, feature = "sign"))]
    crate::record::call(
        crate::record::Role::First,
        &[MESSAGE_LABEL, randomizer, public_key, message],
    );
    Blake2b512::new()
        .chain_update(MESSAGE_LABEL)
        .chain_update(randomizer)
        .chain_update(public_key)
        .chain_update(message)
        .finalize()
        .into()
}

/// The message digest D: BLAKE2b-512 over the digest label, the randomizer, the public seed, the
/// first stage and four zero bytes. Its input is always 128 bytes, and its label differs from the
/// first stage's, so the two stages never share an input.
pub(crate) fn message_hash(
    randomizer: &Node,
    public_key: &[u8; PUBLIC_KEY_BYTES],
    message: &[u8],
) -> [u8; 64] {
    #[cfg(all(test, feature = "sign"))]
    crate::record::digest(randomizer, public_key, message);
    Blake2b512::new()
        .chain_update(DIGEST_LABEL)
        .chain_update(randomizer)
        .chain_update(&public_key[..N])
        .chain_update(inner_hash(randomizer, public_key, message))
        .chain_update([0; 4])
        .finalize()
        .into()
}

/// Reads the FORS leaves and the hypertree position from the message digest.
pub(crate) fn message_digest(
    randomizer: &Node,
    public_key: &[u8; PUBLIC_KEY_BYTES],
    message: &[u8],
) -> MessageDigest {
    #[cfg(feature = "trace")]
    crate::trace::count_message_digest();
    let digest = message_hash(randomizer, public_key, message);
    let fors_bits = FORS_TREES * FORS_HEIGHT;
    MessageDigest {
        fors_leaves: core::array::from_fn(|tree| bits(&digest, tree * FORS_HEIGHT, FORS_HEIGHT)),
        grind: bits(&digest, fors_bits + TOTAL_HEIGHT, GRIND_BITS),
        index: bits(&digest, fors_bits, TOTAL_HEIGHT),
    }
}

/// The fields of a given message digest D, decoded as [`message_digest`] decodes them. Tests use
/// it to feed chosen digests to the decoding; `digest_decoding_matches_message_digest` ties it
/// to [`message_digest`].
#[cfg(test)]
pub(crate) fn decode_digest(digest: &[u8; 64]) -> MessageDigest {
    let fors_bits = FORS_TREES * FORS_HEIGHT;
    MessageDigest {
        fors_leaves: core::array::from_fn(|tree| bits(digest, tree * FORS_HEIGHT, FORS_HEIGHT)),
        grind: bits(digest, fors_bits + TOTAL_HEIGHT, GRIND_BITS),
        index: bits(digest, fors_bits, TOTAL_HEIGHT),
    }
}

/// Recomputes a Merkle root from a node, its index and its sibling path, lowest sibling first.
/// `address_at(height, index)` addresses the parent at that height.
pub(crate) fn fold_path(
    hashes: &Hashes,
    mut node: Node,
    mut index: u32,
    path: &[u8],
    address_at: impl Fn(u32, u32) -> Address,
) -> Node {
    for (height, sibling) in (1..).zip(path.chunks_exact(N)) {
        let sibling = truncate(sibling);
        let pair = if index & 1 == 0 {
            [node, sibling]
        } else {
            [sibling, node]
        };
        index >>= 1;
        node = hashes.h(address_at(height, index), &pair[0], &pair[1]);
    }
    node
}

/// Reads fixed-size fields off the front of a signature.
pub(crate) struct Reader<'a>(pub &'a [u8]);

impl<'a> Reader<'a> {
    pub(crate) fn take(&mut self, len: usize) -> &'a [u8] {
        let (head, rest) = self.0.split_at(len);
        self.0 = rest;
        head
    }

    pub(crate) fn node(&mut self) -> Node {
        truncate(self.take(N))
    }
}

#[cfg(test)]
mod tests {
    use super::{
        decode_digest, fold_path, message_digest, message_hash, Hashes, MessageDigest, Node,
        Position,
    };
    use crate::params::{FORS_TREES, N, PUBLIC_KEY_BYTES};
    use blake2::{Blake2b512, Digest};
    use std::{vec, vec::Vec};

    /// scheme-testing-23: `fold_path` rebuilds the root of a tree built level by level, from
    /// every leaf of trees of height 7, 8 and 10 and from edge leaves of a height-16 tree.
    #[test]
    fn fold_path_rebuilds_the_root_of_a_naive_tree() {
        let hashes = Hashes::new(&[0x2d; N]);
        let key = Position::new(1, 0x0305);
        for (height, leaves) in [
            (7, (0..128).collect::<Vec<u32>>()),
            (8, (0..256).collect()),
            (10, (0..1024).collect()),
            (16, vec![0, 1, 511, 512, 32_767, 32_768, 65_534, 65_535]),
        ] {
            let mut levels: Vec<Vec<Node>> = vec![(0..1u32 << height)
                .map(|i| {
                    let digest = Blake2b512::digest(i.to_be_bytes());
                    digest[..N].try_into().unwrap()
                })
                .collect()];
            for level in 1..=height {
                let below = &levels[level as usize - 1];
                let next = (0..below.len() / 2)
                    .map(|i| {
                        let address = key.tree_node(level, i as u32);
                        hashes.h(address, &below[2 * i], &below[2 * i + 1])
                    })
                    .collect();
                levels.push(next);
            }
            let root = levels[height as usize][0];
            for leaf in leaves {
                let path: Vec<u8> = (0..height as usize)
                    .flat_map(|level| levels[level][((leaf >> level) ^ 1) as usize])
                    .collect();
                let rebuilt = fold_path(&hashes, levels[0][leaf as usize], leaf, &path, |h, i| {
                    key.tree_node(h, i)
                });
                assert_eq!(rebuilt, root, "height {height}, leaf {leaf}");
            }
        }
    }

    /// The decoding of a chosen D, with every field written out.
    fn expect(leaves: [u32; FORS_TREES], index: u32) -> MessageDigest {
        MessageDigest {
            fors_leaves: leaves,
            grind: 0,
            index,
        }
    }

    /// scheme-testing-13: the ZIP's "Message digest" reads bits from the most significant bit
    /// of byte 0: eighteen ten-bit indices in bits 0 to 179, then the 32-bit position. Bits 212
    /// to 511 select nothing.
    #[test]
    fn each_digest_bit_selects_one_field() {
        for bit in 0..512 {
            let mut digest = [0; 64];
            digest[bit / 8] = 0x80 >> (bit % 8);
            let mut leaves = [0; FORS_TREES];
            let mut index = 0;
            match bit {
                0..180 => leaves[bit / 10] = 1 << (9 - bit % 10),
                180..212 => index = 1 << (211 - bit),
                _ => {}
            }
            assert_eq!(decode_digest(&digest), expect(leaves, index), "bit {bit}");
        }
        let single = |bit: usize| {
            let mut digest = [0; 64];
            digest[bit / 8] = 0x80 >> (bit % 8);
            decode_digest(&digest)
        };
        assert_eq!(single(0).fors_leaves[0], 512);
        assert_eq!(single(179).fors_leaves[17], 1);
        assert_eq!(single(180).index, 0x8000_0000);
        assert_eq!(single(211).index, 1);
        assert_eq!(
            decode_digest(&[0xff; 64]),
            expect([1023; FORS_TREES], u32::MAX)
        );
        assert_eq!(decode_digest(&[0; 64]), expect([0; FORS_TREES], 0));
    }

    /// The test-only decoding equals the decoding inside `message_digest` for 1,000 seeded
    /// digests, so the bit tests above test the production decoding.
    #[test]
    fn digest_decoding_matches_message_digest() {
        let mut state: [u8; 64] = Blake2b512::digest(b"digest decoding").into();
        for length in 0..1000usize {
            state = Blake2b512::digest(state).into();
            let randomizer = state[..20].try_into().unwrap();
            let public_key: [u8; PUBLIC_KEY_BYTES] = state[20..60].try_into().unwrap();
            let message: Vec<u8> = state.iter().cycle().take(length % 300).copied().collect();
            assert_eq!(
                decode_digest(&message_hash(&randomizer, &public_key, &message)),
                message_digest(&randomizer, &public_key, &message)
            );
        }
    }
}
