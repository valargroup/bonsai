//! Hash functions, hash addresses and the Merkle path fold shared by signing and verification.
use super::params::{
    DIGEST_PERSONALIZATION, FORS_HEIGHT, FORS_TREES, GRIND_BITS, HEIGHTS, MESSAGE_PERSONALIZATION,
    N, PERSONALIZATION_BYTES, PUBLIC_KEY_BYTES, TOTAL_HEIGHT,
};
use crate::blake2_core::{Blake2b, Blake2s};

pub(crate) type Node = [u8; N];
pub(crate) type Address = [u8; 22];

/// What a hash call computes, stored in the address. Every tree hash and chain step has its own
/// address. The one exception is the digit hash, which also uses kind 0 with chain and step zero:
/// its BLAKE2s personalization and input length separate it from chain steps.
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
        out[10..14].copy_from_slice(&words[0].to_be_bytes());
        out[14..18].copy_from_slice(&words[1].to_be_bytes());
        out[18..22].copy_from_slice(&words[2].to_be_bytes());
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
    short: Blake2s,
    long: Blake2b,
    /// The BLAKE2s state of `short` for the multi-lane kernel.
    #[cfg(feature = "simd")]
    lanes: crate::lanes::Prefix,
}

impl Hashes {
    pub(crate) fn new(pk_seed: &Node) -> Self {
        // Every tree input continues with a 22-byte address. Only that guarantee
        // lets us compress the full seed block now with BLAKE2's final flag clear.
        let mut padded = [0; 128];
        padded[..N].copy_from_slice(pk_seed);
        let mut short = Blake2s::personalized(&[]);
        let mut long = Blake2b::new(0, &[]);
        short.compress(padded[..64].try_into().unwrap());
        long.compress(&padded);
        #[cfg(feature = "simd")]
        let lanes = {
            let mut lanes = crate::lanes::Prefix::new(&[0; 8]);
            lanes.absorb(padded[..64].try_into().unwrap());
            lanes
        };
        Self {
            pk_seed: *pk_seed,
            short,
            long,
            #[cfg(feature = "simd")]
            lanes,
        }
    }

    /// F of every input in `inputs`, each written by [`write_input`] with one node, in SIMD
    /// lanes. `out[i]` receives the digest of `inputs[i]`, of which F keeps the first `N` bytes.
    #[cfg(feature = "simd")]
    pub(crate) fn f_many(&self, inputs: &[[u8; 64]], out: &mut [[u8; 32]]) {
        #[cfg(feature = "trace")]
        inputs.iter().for_each(|_| super::trace::count_f());
        self.lanes.finalize_many(inputs, 22 + N, out);
    }

    /// H of every input in `inputs`, each written by [`write_input`] with two nodes, in SIMD
    /// lanes. `out[i]` receives the digest of `inputs[i]`, of which H keeps the first `N` bytes.
    #[cfg(feature = "simd")]
    pub(crate) fn h_many(&self, inputs: &[[u8; 64]], out: &mut [[u8; 32]]) {
        #[cfg(feature = "trace")]
        inputs.iter().for_each(|_| super::trace::count_h());
        self.lanes.finalize_many(inputs, 22 + 2 * N, out);
    }

    /// F with a public result, such as a FORS leaf or a verifier's chain step.
    pub(crate) fn f(&self, address: Address, value: &Node) -> Node {
        #[cfg(feature = "sign")]
        let mut digest = zeroize::Zeroizing::new([0; 32]);
        #[cfg(not(feature = "sign"))]
        let mut digest = [0; 32];
        self.f_into(address, value, &mut digest);
        truncate(&digest[..])
    }

    /// Write all of BLAKE2s-256 directly into the caller's buffer so the signer
    /// can wipe the digest, including the bytes beyond the node.
    pub(crate) fn f_into(&self, address: Address, value: &Node, digest: &mut [u8; 32]) {
        #[cfg(feature = "trace")]
        super::trace::count_f();
        #[cfg(feature = "sign")]
        let mut last = zeroize::Zeroizing::new([0; 22 + N]);
        #[cfg(not(feature = "sign"))]
        let mut last = [0; 22 + N];
        last[..22].copy_from_slice(&address);
        last[22..].copy_from_slice(value);
        self.short.finalize_into(&last[..], digest);
    }

    /// H hashes the address and both children in one final BLAKE2s block.
    pub(crate) fn h(&self, address: Address, left: &Node, right: &Node) -> Node {
        #[cfg(feature = "trace")]
        super::trace::count_h();
        let mut last = [0; 22 + 2 * N];
        last[..22].copy_from_slice(&address);
        last[22..22 + N].copy_from_slice(left);
        last[22 + N..].copy_from_slice(right);
        let mut digest = [0; 32];
        self.short.finalize_into(&last, &mut digest);
        truncate(&digest)
    }

    /// T compresses the FORS roots or WOTS chain ends with BLAKE2b-512.
    pub(crate) fn t(&self, address: Address, nodes: &[Node]) -> Node {
        #[cfg(feature = "trace")]
        super::trace::count_t(address.len() + nodes.len() * N);
        let mut long = self.long.clone();
        long.update(&address);
        long.update(nodes.as_flattened());
        let mut digest = [0; 64];
        long.finalize_into(&mut digest);
        truncate(&digest)
    }
}

/// Writes the address followed by one node (F) or two (H) into a lane block.
#[cfg(feature = "simd")]
pub(crate) fn write_input(block: &mut [u8; 64], address: &Address, nodes: &[&[u8]]) {
    block[..address.len()].copy_from_slice(address);
    block[address.len()..address.len() + N].copy_from_slice(&nodes[0][..N]);
    if nodes.len() == 2 {
        block[address.len() + N..address.len() + 2 * N].copy_from_slice(&nodes[1][..N]);
    }
}

pub(crate) fn truncate(digest: &[u8]) -> Node {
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
pub(crate) struct MessageDigest {
    pub fors_leaves: [u32; FORS_TREES],
    /// A signature is valid only if these bits are zero.
    pub grind: u32,
    /// Index of the FORS key among the bottom leaves.
    pub index: u32,
}

/// Unkeyed BLAKE2b-512 with a 16-byte personalization. The personalization enters the parameter
/// block, so it changes the initial state and adds no input bytes.
pub(crate) struct PersonalizedBlake2b512(Blake2b);

impl PersonalizedBlake2b512 {
    pub(crate) fn new(personalization: &[u8; PERSONALIZATION_BYTES]) -> Self {
        Self(Blake2b::new(0, personalization))
    }

    pub(crate) fn chain_update(mut self, input: &[u8]) -> Self {
        self.0.update(input);
        self
    }

    pub(crate) fn finalize(mut self) -> [u8; 64] {
        let mut out = [0; 64];
        self.0.finalize_into(&mut out);
        out
    }
}

/// A message bound to its signing context: the bytes the message digest and the randomizer
/// actually hash, called M' in the specification. As in FIPS 205 pure SLH-DSA, they are a zero
/// byte, the context length as one byte, the context, then the message. The three parts are kept
/// separate and hashed one after another, so nothing is copied or allocated.
#[derive(Clone, Copy)]
pub(crate) struct MessageWithContext<'a> {
    /// The zero byte, then the context length.
    header: [u8; 2],
    context: &'a [u8],
    message: &'a [u8],
}

impl<'a> MessageWithContext<'a> {
    /// `None` if the context is longer than [`MAX_CONTEXT_BYTES`](super::params::MAX_CONTEXT_BYTES).
    pub(crate) fn new(context: &'a [u8], message: &'a [u8]) -> Option<Self> {
        Some(Self {
            header: [0, u8::try_from(context.len()).ok()?],
            context,
            message,
        })
    }

    /// The header, the context and the message, in the order they are hashed.
    pub(crate) fn parts_in_order(&self) -> [&[u8]; 3] {
        [&self.header, self.context, self.message]
    }
}

/// The first stage of the message digest: BLAKE2b-512, personalized for this stage, over the
/// randomizer, the public key and the message with its context.
pub(crate) fn inner_hash(
    randomizer: &Node,
    public_key: &[u8; PUBLIC_KEY_BYTES],
    message_with_context: MessageWithContext,
) -> [u8; 64] {
    let [header, context, message] = message_with_context.parts_in_order();
    PersonalizedBlake2b512::new(MESSAGE_PERSONALIZATION)
        .chain_update(randomizer)
        .chain_update(public_key)
        .chain_update(header)
        .chain_update(context)
        .chain_update(message)
        .finalize()
}

/// The message digest D: BLAKE2b-512, personalized for the second stage, over the randomizer, the
/// public seed and the first stage. Its input is always one block.
pub(crate) fn message_hash(
    randomizer: &Node,
    public_key: &[u8; PUBLIC_KEY_BYTES],
    message_with_context: MessageWithContext,
) -> [u8; 64] {
    PersonalizedBlake2b512::new(DIGEST_PERSONALIZATION)
        .chain_update(randomizer)
        .chain_update(&public_key[..N])
        .chain_update(&inner_hash(randomizer, public_key, message_with_context))
        .finalize()
}

/// Reads the FORS leaves and the hypertree position from the message digest.
pub(crate) fn message_digest(
    randomizer: &Node,
    public_key: &[u8; PUBLIC_KEY_BYTES],
    message_with_context: MessageWithContext,
) -> MessageDigest {
    #[cfg(feature = "trace")]
    super::trace::count_message_digest();
    let digest = message_hash(randomizer, public_key, message_with_context);
    let fors_bits = FORS_TREES * FORS_HEIGHT;
    MessageDigest {
        fors_leaves: core::array::from_fn(|tree| bits(&digest, tree * FORS_HEIGHT, FORS_HEIGHT)),
        grind: bits(&digest, fors_bits + TOTAL_HEIGHT, GRIND_BITS),
        index: bits(&digest, fors_bits, TOTAL_HEIGHT),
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
