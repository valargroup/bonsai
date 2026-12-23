//! Hash functions, hash addresses and the Merkle path fold shared by signing and verification.
use super::params::{
    ADDRESS_BYTES, DIGEST_PERSONALIZATION, FORS_CHILDREN, FORS_LEAF_BITS, FORS_TREES, GRIND_BITS,
    HEIGHTS, LIST_BLOCK_BYTES, MESSAGE_PERSONALIZATION, N, PERSONALIZATION_BYTES, PUBLIC_KEY_BYTES,
    TOTAL_HEIGHT,
};
use blake2::{
    digest::block_api::{Buffer, UpdateCore, VariableOutputCore},
    Blake2bVarCore, Blake2sVarCore,
};

pub(crate) type Node = [u8; N];
pub(crate) type Address = [u8; ADDRESS_BYTES];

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

    /// The address of one hash call. The 22-byte form is the layer, the tree as eight bytes,
    /// the kind, then three big-endian words. The 10-byte form packs the same fields so that
    /// three children fit one BLAKE2s block beside it: the kind and the layer in one byte, the
    /// tree and the first word in two bytes each, the second word in one byte, then the third
    /// word. The layout checks that every field of this version fits.
    pub(crate) fn address(self, kind: Kind, words: [u32; 3]) -> Address {
        let mut out = [0; ADDRESS_BYTES];
        let bytes = out.as_mut_slice();
        if ADDRESS_BYTES == 22 {
            bytes[0] = self.layer as u8;
            bytes[1..9].copy_from_slice(&u64::from(self.tree).to_be_bytes());
            bytes[9] = kind as u8;
            for (slot, word) in bytes[10..].chunks_exact_mut(4).zip(words) {
                slot.copy_from_slice(&word.to_be_bytes());
            }
        } else {
            debug_assert!(self.tree <= 0xffff && words[0] <= 0xffff && words[1] <= 0xff);
            bytes[0] = (kind as u8) << 4 | self.layer as u8;
            bytes[1..3].copy_from_slice(&(self.tree as u16).to_be_bytes());
            bytes[3..5].copy_from_slice(&(words[0] as u16).to_be_bytes());
            bytes[5] = words[1] as u8;
            bytes[6..].copy_from_slice(&words[2].to_be_bytes());
        }
        out
    }

    /// Address of a parent node in this position's tree.
    pub(crate) fn tree_node(self, height: u32, index: u32) -> Address {
        self.address(Kind::Tree, [0, height, index])
    }

    /// Address of a FORS node. `index` is unique among the nodes of all FORS trees at that height.
    pub(crate) fn fors_node(self, height: u32, index: u32) -> Address {
        self.address(Kind::Fors, [self.leaf, height, index])
    }
}

/// The tree hashes, each started from the public seed padded to one hash block.
pub(crate) struct Hashes {
    pub pk_seed: Node,
    short: Blake2sVarCore,
    /// Present when this version hashes public key lists with BLAKE2b.
    long: Option<Blake2bVarCore>,
}

impl Hashes {
    pub(crate) fn new(pk_seed: &Node) -> Self {
        // Every tree input continues with a 22-byte address. Only that guarantee
        // lets us compress the full seed block now with BLAKE2's final flag clear.
        let mut padded = [0; 128];
        padded[..N].copy_from_slice(pk_seed);
        let mut short = Blake2sVarCore::new_with_params(&[], &[], 0, 32);
        short.update_blocks(core::slice::from_ref(
            padded.first_chunk::<64>().unwrap().into(),
        ));
        let long = (LIST_BLOCK_BYTES == 128).then(|| {
            let mut long = Blake2bVarCore::new_with_params(&[], &[], 0, 64);
            long.update_blocks(&[padded.into()]);
            long
        });
        Self {
            pk_seed: *pk_seed,
            short,
            long,
        }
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
        let mut core = self.short.clone();
        let mut buffer = Buffer::<Blake2sVarCore>::new(&address);
        buffer.digest_blocks(value, |blocks| core.update_blocks(blocks));
        core.finalize_variable_core(&mut buffer, digest.into());
    }

    /// H hashes the address and every child of one parent, in order, in one final BLAKE2s
    /// block: two children, or three in a FORS tree of a version that has them.
    pub(crate) fn h(&self, address: Address, children: &[Node]) -> Node {
        #[cfg(feature = "trace")]
        super::trace::count_h();
        debug_assert!(children.len() == 2 || children.len() == FORS_CHILDREN);
        let mut core = self.short.clone();
        let mut buffer = Buffer::<Blake2sVarCore>::new(&address);
        for child in children {
            buffer.digest_blocks(child, |blocks| core.update_blocks(blocks));
        }
        let mut digest = [0; 32];
        core.finalize_variable_core(&mut buffer, (&mut digest).into());
        truncate(&digest)
    }

    /// T compresses the FORS roots or WOTS chain ends: with BLAKE2b-512 where the version
    /// prepared it, otherwise with BLAKE2s-256 from the same seeded state as H.
    pub(crate) fn t(&self, address: Address, nodes: &[Node]) -> Node {
        #[cfg(feature = "trace")]
        super::trace::count_t(address.len() + nodes.len() * N);
        let Some(long) = &self.long else {
            let mut core = self.short.clone();
            let mut buffer = Buffer::<Blake2sVarCore>::new(&address);
            buffer.digest_blocks(nodes.as_flattened(), |blocks| core.update_blocks(blocks));
            let mut digest = [0; 32];
            core.finalize_variable_core(&mut buffer, (&mut digest).into());
            return truncate(&digest);
        };
        let mut core = long.clone();
        let mut buffer = Buffer::<Blake2bVarCore>::new(&address);
        buffer.digest_blocks(nodes.as_flattened(), |blocks| core.update_blocks(blocks));
        let mut digest = [0; 64];
        core.finalize_variable_core(&mut buffer, (&mut digest).into());
        truncate(&digest)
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
pub(crate) struct MessageDigest {
    pub fors_leaves: [u32; FORS_TREES],
    /// A signature is valid only if these bits are zero.
    pub grind: u32,
    /// Index of the FORS key among the bottom leaves.
    pub index: u32,
}

/// Unkeyed BLAKE2b-512 with a 16-byte personalization. The personalization enters the parameter
/// block, so it changes the initial state and adds no input bytes.
pub(crate) struct PersonalizedBlake2b512 {
    core: Blake2bVarCore,
    buffer: Buffer<Blake2bVarCore>,
}

impl PersonalizedBlake2b512 {
    pub(crate) fn new(personalization: &[u8; PERSONALIZATION_BYTES]) -> Self {
        Self {
            core: Blake2bVarCore::new_with_params(&[], personalization, 0, 64),
            buffer: Buffer::<Blake2bVarCore>::default(),
        }
    }

    pub(crate) fn chain_update(mut self, input: &[u8]) -> Self {
        self.buffer
            .digest_blocks(input, |blocks| self.core.update_blocks(blocks));
        self
    }

    pub(crate) fn finalize(mut self) -> [u8; 64] {
        let mut out = [0; 64];
        self.core
            .finalize_variable_core(&mut self.buffer, (&mut out).into());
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
    let fors_bits = FORS_TREES * FORS_LEAF_BITS;
    MessageDigest {
        fors_leaves: core::array::from_fn(|tree| {
            bits(&digest, tree * FORS_LEAF_BITS, FORS_LEAF_BITS)
        }),
        grind: bits(&digest, fors_bits + TOTAL_HEIGHT, GRIND_BITS),
        index: bits(&digest, fors_bits, TOTAL_HEIGHT),
    }
}

/// Recomputes a Merkle root from a node, its index in its tree and its sibling path, lowest
/// level first. Each parent has `children` children. A level of the path holds the node's
/// siblings in order, and the node takes the place its index names among them.
/// `address_at(height, index)` addresses the parent at that height.
pub(crate) fn fold_path(
    hashes: &Hashes,
    mut node: Node,
    mut index: u32,
    path: &[u8],
    children: usize,
    address_at: impl Fn(u32, u32) -> Address,
) -> Node {
    for (height, siblings) in (1..).zip(path.chunks_exact((children - 1) * N)) {
        let place = index as usize % children;
        index /= children as u32;
        let mut siblings = siblings.chunks_exact(N);
        let mut group = [[0; N]; FORS_CHILDREN];
        for (slot, child) in group[..children].iter_mut().enumerate() {
            *child = if slot == place {
                node
            } else {
                // The chunk holds one sibling for each other place.
                siblings.next().map_or(node, truncate)
            };
        }
        node = hashes.h(address_at(height, index), &group[..children]);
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
