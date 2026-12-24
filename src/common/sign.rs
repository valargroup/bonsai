//! Reference key generation and signing.
//!
//! Signing is deterministic: the same key, message and context always give the same signature.
//! The signer retains its prepared top tree and rebuilds the selected lower trees. It wipes its
//! seeds on drop but is not hardened against side channels or fault injection.
use super::backend::KeyedBlake2b;
use super::hash::{
    message_digest, Address, Hashes, Kind, MessageDigest, MessageWithContext, Node, Position,
};
use super::params::{
    FORS_HEIGHT, FORS_TREES, HEIGHTS, LIVE_HEIGHTS, N, PARAMETER_BLOCK,
    PRUNED_NODE_PERSONALIZATION, PRUNED_POSITION_BITS, PUBLIC_KEY_BYTES,
    RANDOMIZER_PERSONALIZATION, SIGNATURE_BYTES, WOTS_CHAINS, WOTS_DIGIT_SUM, WOTS_MAX_DIGIT,
};
use super::trace::{KeygenTrace, Nanos, SignTrace, Stopwatch, TreeTrace};
use super::{fors, wots};
use crate::blake2_core::Blake2b;
use crate::{Error, KeyMode};
use alloc::{boxed::Box, vec, vec::Vec};
use zeroize::{Zeroize, Zeroizing};

/// Every level of a Merkle tree, leaves first, root last.
type Levels = Vec<Vec<Node>>;

const TOP_LAYER: usize = HEIGHTS.len() - 1;

/// Derives SK.seed (role 0) and SK.prf (role 1) from the entire secret. Mode, role and
/// the parameter hash separate their outputs.
///
/// The keyed BLAKE2b states and tags and both returned secrets are wiped when they go out of
/// scope.
pub(crate) fn derive_secrets(
    key: &[u8; 2 * N],
    mode: KeyMode,
) -> (Zeroizing<Node>, Zeroizing<Node>) {
    let mut parameters = [0; 64];
    let mut hash = Blake2b::new(0, &[]);
    hash.update(&PARAMETER_BLOCK);
    hash.finalize_into(&mut parameters);
    let derive = |role: u8| {
        let mut mac = KeyedBlake2b::new(&key[..], &[mode as u8, role]);
        mac.update(&parameters);
        let mut tag = Zeroizing::new([0; 64]);
        mac.finalize_into(&mut tag);
        let mut secret = Zeroizing::new([0; N]);
        secret.copy_from_slice(&tag[..N]);
        secret
    };
    (derive(0), derive(1))
}

// Never grow the allocation. Reallocating could free a partial signature before it is wiped.
fn append(out: &mut &mut [u8], field: &[u8]) {
    let Some(head) = out.split_off_mut(..field.len()) else {
        panic!("signature field exceeds the remaining space");
    };
    head.copy_from_slice(field);
}

/// A signing key: two secret seeds, the public seed and the prepared top tree.
pub struct SigningKey {
    mode: KeyMode,
    sk_seed: Box<Node>,
    sk_prf: Box<Node>,
    public_key: [u8; PUBLIC_KEY_BYTES],
    hashes: Hashes,
    top: Levels,
}

/// Borrow the original argument so unwinding wipes it in place, even if the
/// first clock read panics before key generation starts.
struct SecretInput<'a>(&'a mut [u8; 2 * N]);

impl Drop for SecretInput<'_> {
    fn drop(&mut self) {
        self.0.zeroize();
    }
}

impl SigningKey {
    /// Derives both `SK.seed` and `SK.prf` from the full `secret` and the selected mode.
    /// Use this secret exclusively for Bonsai seed derivation. Generate it uniformly at random
    /// or derive it with a keyed pseudorandom function on a Bonsai-specific path.
    /// Retain the mode for recovery. Choose a fresh uniform public seed `pk_seed` for each
    /// key, or derive it with a keyed pseudorandom function on a path unique to that key.
    /// Use separate paths across modes and scheme revisions. Key derivation uses
    /// `pk_seed` unchanged, even when the signing secrets change.
    ///
    /// Regular setup builds the live top subtree. Custody setup distributes the full top
    /// tree across available CPUs when built with the default standard-library support.
    ///
    /// The constructor wipes `secret` in place on return or unwind. The key wipes both derived
    /// seeds on drop.
    #[must_use]
    pub fn from_seed(mode: KeyMode, secret: &mut [u8; 2 * N], pk_seed: Node) -> Self {
        Self::build(mode, secret, pk_seed, default_workers, Stopwatch::off).0
    }

    /// [`Self::from_seed`], also timing each phase of the key setup with `clock`, which
    /// returns nanoseconds. Gives the same key.
    #[cfg(feature = "trace")]
    #[must_use]
    pub fn from_seed_traced(
        mode: KeyMode,
        secret: &mut [u8; 2 * N],
        pk_seed: Node,
        clock: &mut dyn FnMut() -> u64,
    ) -> (Self, KeygenTrace) {
        Self::build(mode, secret, pk_seed, default_workers, || {
            Stopwatch::new(clock)
        })
    }

    pub(crate) fn build<'a>(
        mode: KeyMode,
        secret: &mut [u8; 2 * N],
        pk_seed: Node,
        workers: impl FnOnce() -> usize,
        start: impl FnOnce() -> Stopwatch<'a>,
    ) -> (Self, KeygenTrace) {
        let input = SecretInput(secret);
        let workers = workers();
        let stopwatch = &mut start();
        let secrets_ns;
        let mut key = {
            let (seed, prf) = derive_secrets(input.0, mode);
            drop(input);
            secrets_ns = stopwatch.lap();
            Self {
                mode,
                hashes: Hashes::new(&pk_seed),
                sk_seed: boxed(&seed),
                sk_prf: boxed(&prf),
                public_key: [0; PUBLIC_KEY_BYTES],
                top: Vec::new(),
            }
        };
        let top = Position::new(TOP_LAYER, 0);
        key.public_key[..N].copy_from_slice(&pk_seed);
        let workers = if mode == KeyMode::Custody { workers } else { 1 };
        let (levels, top) = key.tree(top, workers, stopwatch);
        key.top = levels;
        key.public_key[N..].copy_from_slice(root(&key.top));
        (key, KeygenTrace { secrets_ns, top })
    }

    /// Rebuilds the key that [`Self::from_seed`] gives for `mode`, `secret` and the public seed
    /// in `public_key`, from the leaves [`Self::top_leaves`] returned for that key. It skips
    /// computing the leaves, which is nearly all of key generation. It still computes the first
    /// leaf, derives the omitted right siblings and hashes the tree. It returns
    /// [`Error::TopLeavesMismatch`] unless the first leaf is this secret's and the root equals
    /// the one in `public_key`.
    ///
    /// These checks catch a wrong secret, mode or stored value. They don't authenticate
    /// `public_key` against someone who can change what the signer stored, since signatures
    /// reveal both the leaves they use and the omitted siblings. A signer that stores
    /// `public_key` must authenticate it itself before it signs, for example with a MAC under a
    /// key derived from its seed.
    ///
    /// The constructor wipes `secret` in place on return or unwind, as [`Self::from_seed`]
    /// does.
    pub fn from_seed_and_top_leaves(
        mode: KeyMode,
        secret: &mut [u8; 2 * N],
        public_key: &[u8; PUBLIC_KEY_BYTES],
        leaves: &[Node],
    ) -> Result<Self, Error> {
        let input = SecretInput(secret);
        let mut key = {
            let (seed, prf) = derive_secrets(input.0, mode);
            drop(input);
            let pk_seed: Node = public_key[..N].try_into().unwrap();
            Self {
                mode,
                hashes: Hashes::new(&pk_seed),
                sk_seed: boxed(&seed),
                sk_prf: boxed(&prf),
                public_key: *public_key,
                top: Vec::new(),
            }
        };
        let top = Position::new(TOP_LAYER, 0);
        let (live, full) = key.live_and_full_heights(top);
        // The root check alone never reads the secret of a custody key.
        if leaves.len() != 1 << live || leaves[0] != key.wots_public_key(top) {
            return Err(Error::TopLeavesMismatch);
        }
        let mut levels = merkle_levels(&key.hashes, leaves.to_vec(), |h, i| top.tree_node(h, i));
        key.fold_pruned_siblings(top, &mut levels, live, full);
        if root(&levels)[..] != public_key[N..] {
            return Err(Error::TopLeavesMismatch);
        }
        key.top = levels;
        Ok(key)
    }

    /// The leaves of the prepared top tree, which are the top layer's one-time public keys: the
    /// live ones of a regular key, or all of a custody key's. They aren't secret, since anyone
    /// can recompute a leaf from a one-time signature it made, so a signer can store them and
    /// pass them to [`Self::from_seed_and_top_leaves`] to restore the key quickly.
    #[must_use]
    pub fn top_leaves(&self) -> &[Node] {
        &self.top[0]
    }

    /// The public seed followed by the hypertree root.
    #[must_use]
    pub fn public_key(&self) -> [u8; PUBLIC_KEY_BYTES] {
        self.public_key
    }

    /// The mode the key was generated in.
    #[must_use]
    pub fn mode(&self) -> KeyMode {
        self.mode
    }

    /// Signs the exact `message` bytes under the signing `context`, as FIPS 205 pure SLH-DSA
    /// does: the signature binds both, and verification needs the same context. The context
    /// separates uses of one key, such as protocols or message types. Pass an empty one when
    /// there is no need. A context longer than 255 bytes is an error.
    ///
    /// The caller enforces the lifetime budget across all copies and restores of this key.
    // The closure calls `honest_counter` rather than passing the function: the Aeneas model of
    // the crate starts from `sign`, and Aeneas does not translate a function passed as a value.
    #[allow(clippy::redundant_closure)]
    #[doc = super::params::profile_doc!(budget)]
    pub fn sign(&self, message: &[u8], context: &[u8]) -> Result<[u8; SIGNATURE_BYTES], Error> {
        let message_with_context =
            MessageWithContext::new(context, message).ok_or(Error::ContextTooLong)?;
        let mut timing = SignTrace::default();
        Ok(self.sign_choosing(
            message_with_context,
            |layer, clear, sum| honest_counter(layer, clear, sum),
            &mut Stopwatch::off(),
            &mut timing,
        ))
    }

    /// [`Self::sign`], also timing each phase of the signature with `clock`, which returns
    /// nanoseconds. Gives the same signature.
    #[cfg(feature = "trace")]
    pub fn sign_traced(
        &self,
        message: &[u8],
        context: &[u8],
        clock: &mut dyn FnMut() -> u64,
    ) -> Result<([u8; SIGNATURE_BYTES], SignTrace), Error> {
        let message_with_context =
            MessageWithContext::new(context, message).ok_or(Error::ContextTooLong)?;
        let mut trace = SignTrace::default();
        let signature = self.sign_choosing(
            message_with_context,
            honest_counter,
            &mut Stopwatch::new(clock),
            &mut trace,
        );
        Ok((signature, trace))
    }

    /// Every level of the prepared top tree, leaves first.
    #[cfg(test)]
    pub(crate) fn top_levels(&self) -> &[Vec<Node>] {
        &self.top
    }

    /// Signs with another rule for accepting a one-time counter, so tests can build signatures
    /// that break or bend that rule in one layer. Only test builds have it: an honest signer
    /// always takes the smallest qualifying counter.
    #[cfg(test)]
    pub(crate) fn sign_with(
        &self,
        message: &[u8],
        context: &[u8],
        sum_ok: impl Fn(usize, bool, u32) -> bool,
    ) -> [u8; SIGNATURE_BYTES] {
        let message_with_context = MessageWithContext::new(context, message).unwrap();
        let mut trace = SignTrace::default();
        self.sign_choosing(
            message_with_context,
            sum_ok,
            &mut Stopwatch::off(),
            &mut trace,
        )
    }

    /// Signs as if the key's public key were `public_key`, which must keep this key's public
    /// seed: the randomizer and the message digest take `public_key`, but the top tree, and so
    /// the root the signature leads to, stay this key's. Only test builds have it, to build a
    /// signature that is consistent for `public_key` everywhere except its final root.
    #[cfg(test)]
    pub(crate) fn sign_as(
        &mut self,
        public_key: [u8; PUBLIC_KEY_BYTES],
        message: &[u8],
        context: &[u8],
    ) -> [u8; SIGNATURE_BYTES] {
        assert_eq!(public_key[..N], self.public_key[..N], "same public seed");
        let own = core::mem::replace(&mut self.public_key, public_key);
        let signature = self.sign(message, context);
        self.public_key = own;
        signature.unwrap()
    }

    /// Signs, giving each layer the first counter from zero upward that `sum_ok` accepts,
    /// and times each phase with `stopwatch` into `timing`. Returning only the signature keeps
    /// one copy of it on the stack, which small devices need.
    fn sign_choosing(
        &self,
        message_with_context: MessageWithContext,
        sum_ok: impl Fn(usize, bool, u32) -> bool,
        stopwatch: &mut Stopwatch,
        timing: &mut SignTrace,
    ) -> [u8; SIGNATURE_BYTES] {
        let (randomizer, digest, tries) = self.randomizer(message_with_context);
        timing.randomizer_ns = stopwatch.lap();
        timing.randomizer_tries = tries;
        let mut candidate = Zeroizing::new(vec![0; SIGNATURE_BYTES]);
        let mut out = candidate.as_mut_slice();
        append(&mut out, &randomizer);

        let mut signed = self.fors_sign(&digest, &mut out);
        timing.fors_ns = stopwatch.lap();
        let mut index = digest.index;
        for layer in 0..HEIGHTS.len() {
            let key = Position::new(layer, index);
            let (search_ns, tries) = self.wots_sign(
                key,
                &signed,
                |clear, sum| sum_ok(layer, clear, sum),
                &mut out,
                stopwatch,
            );
            timing.wots_search_ns[layer] = search_ns;
            timing.wots_tries[layer] = tries;
            timing.wots_chains_ns[layer] = stopwatch.lap();
            let rebuilt = if layer == TOP_LAYER {
                None
            } else {
                let (levels, tree) = self.tree(key, 1, stopwatch);
                timing.lower_trees[layer] = tree;
                Some(levels)
            };
            let levels = rebuilt.as_ref().unwrap_or(&self.top);
            for height in 0..levels.len() - 1 {
                append(&mut out, sibling(levels, height, key.leaf));
            }
            signed = *root(levels);
            index = key.tree;
            timing.paths_ns += stopwatch.lap();
        }
        assert!(out.is_empty(), "incomplete signature");
        candidate.as_slice().try_into().unwrap()
    }

    /// Tries counters from zero until the position belongs to the prepared top tree. The BLAKE2b
    /// takes the message with its context, so the randomizer depends on it through the secret key. The
    /// counter comes last, so the BLAKE2b state after the message is computed once and each trial
    /// appends four bytes.
    /// Returns the randomizer, its message digest and how many randomizers it tried.
    fn randomizer(&self, message_with_context: MessageWithContext) -> (Node, MessageDigest, u32) {
        let mut mac = KeyedBlake2b::personalized(
            &self.sk_prf[..],
            &RANDOMIZER_PERSONALIZATION,
            &self.public_key[..N],
        );
        update_parts(&mut mac, &message_with_context);
        for counter in 0..=u32::MAX {
            let mut attempt = mac.clone();
            attempt.update(&counter.to_be_bytes());
            let mut tag = Zeroizing::new([0; 64]);
            attempt.finalize_into(&mut tag);
            let mut randomizer = [0; N];
            randomizer.copy_from_slice(&tag[..N]);
            let digest = message_digest(&randomizer, &self.public_key, message_with_context);
            if self.accepts(&digest) {
                return (randomizer, digest, counter.saturating_add(1));
            }
        }
        unreachable!("randomizer counter exhausted")
    }

    /// Whether a randomizer with this message digest signs: the grinding bits are zero and the
    /// position lies in the prepared trees.
    fn accepts(&self, digest: &MessageDigest) -> bool {
        digest.grind == 0
            && (self.mode == KeyMode::Custody || digest.index & PRUNED_POSITION_BITS == 0)
    }

    /// Appends eighteen FORS proofs and returns the FORS public key.
    fn fors_sign(&self, digest: &MessageDigest, out: &mut &mut [u8]) -> Node {
        #[cfg(feature = "simd")]
        if crate::lanes::available() {
            return self.fors_sign_in_lanes(digest, out);
        }
        let key = Position::new(0, digest.index);
        let mut roots = [[0; N]; FORS_TREES];
        for tree in 0..FORS_TREES {
            let first = fors::first_leaf(tree);
            let chosen = digest.fors_leaves[tree];
            let (tree_root, path) = self.fors_tree(key, first, chosen);
            append(out, &self.fors_secret(key, first, chosen)[..]);
            append(out, path.as_flattened());
            roots[tree] = tree_root;
        }
        fors::compress_roots(&self.hashes, key, &roots)
    }

    /// [`Self::fors_sign`] from every level of all eighteen trees, built in SIMD lanes. It
    /// appends the same secrets and sibling paths in the same order.
    #[cfg(feature = "simd")]
    fn fors_sign_in_lanes(&self, digest: &MessageDigest, out: &mut &mut [u8]) -> Node {
        let key = Position::new(0, digest.index);
        let levels = self.fors_levels(key);
        let mut roots = [[0; N]; FORS_TREES];
        for (tree, root_slot) in roots.iter_mut().enumerate() {
            let first = fors::first_leaf(tree);
            let chosen = first + digest.fors_leaves[tree];
            append(
                out,
                &self.fors_secret(key, first, digest.fors_leaves[tree])[..],
            );
            for (height, nodes) in levels[..FORS_HEIGHT].iter().enumerate() {
                append(out, &nodes[((chosen >> height) ^ 1) as usize]);
            }
            *root_slot = levels[FORS_HEIGHT][tree];
        }
        fors::compress_roots(&self.hashes, key, &roots)
    }

    /// Every level of all eighteen FORS trees of the FORS key at `key`, leaves first. Level `h`
    /// holds the nodes at height `h` of every tree, in the order [`Position::fors_node`] numbers
    /// them, so the children of node `i` are nodes `2i` and `2i + 1` of the level below. Leaves
    /// and parents run in SIMD lanes through the same hashes at the same addresses as
    /// [`Self::fors_tree`]. The lane buffers hold leaf secrets and are wiped on drop.
    #[cfg(feature = "simd")]
    fn fors_levels(&self, key: Position) -> Levels {
        use super::hash::{truncate, write_input};
        use crate::lanes::LANES;
        let mut leaves = vec![[0; N]; FORS_TREES << FORS_HEIGHT];
        let mut inputs = Zeroizing::new([[0; 64]; LANES]);
        let mut digests = Zeroizing::new([[0; 32]; LANES]);
        for (group, nodes) in leaves.chunks_mut(LANES).enumerate() {
            let (inputs, digests) = (&mut inputs[..nodes.len()], &mut digests[..nodes.len()]);
            let index = |lane: usize| (group * LANES + lane) as u32;
            for (lane, input) in inputs.iter_mut().enumerate() {
                let address = key.address(Kind::ForsSecret, [key.leaf, 0, index(lane)]);
                write_input(input, &address, &[&self.sk_seed[..]]);
            }
            self.hashes.f_many(inputs, digests);
            for (lane, (input, secret)) in inputs.iter_mut().zip(&*digests).enumerate() {
                write_input(input, &key.fors_node(0, index(lane)), &[&secret[..]]);
            }
            self.hashes.f_many(inputs, digests);
            for (node, digest) in nodes.iter_mut().zip(&*digests) {
                *node = truncate(digest);
            }
        }
        let mut levels = vec![leaves];
        for height in 1..=FORS_HEIGHT as u32 {
            let below = &levels[levels.len() - 1];
            let parents =
                parents_in_lanes(&self.hashes, below, |index| key.fors_node(height, index));
            levels.push(parents);
        }
        levels
    }

    /// Keep both the full digest and its secret prefix in buffers that wipe on drop.
    fn secret_node(&self, address: Address) -> Zeroizing<Node> {
        let mut digest = Zeroizing::new([0; 32]);
        self.hashes.f_into(address, &self.sk_seed, &mut digest);
        let mut node = Zeroizing::new([0; N]);
        node.copy_from_slice(&digest[..N]);
        node
    }

    /// Wipe the selected leaf secret after its last use.
    fn fors_secret(&self, key: Position, first: u32, leaf: u32) -> Zeroizing<Node> {
        let address = key.address(Kind::ForsSecret, [key.leaf, 0, first + leaf]);
        self.secret_node(address)
    }

    /// Builds the FORS tree whose first leaf is `first` one leaf at a time, holding one waiting
    /// left node per height instead of every level, and returns its root and the sibling path
    /// of leaf `chosen`, lowest sibling first. It hashes the same nodes at the same addresses as
    /// building every level, only in a different order, so the output is the same.
    fn fors_tree(&self, key: Position, first: u32, chosen: u32) -> (Node, [Node; FORS_HEIGHT]) {
        let mut path = [[0; N]; FORS_HEIGHT];
        let mut waiting = [[0; N]; FORS_HEIGHT];
        let mut tree_root = [0; N];
        for leaf in 0..1u32 << FORS_HEIGHT {
            let secret = self.fors_secret(key, first, leaf);
            let mut node = self.hashes.f(key.fors_node(0, first + leaf), &secret);
            let (mut height, mut index) = (0, leaf);
            loop {
                if height == FORS_HEIGHT {
                    tree_root = node;
                    break;
                }
                if index == (chosen >> height) ^ 1 {
                    path[height] = node;
                }
                if index & 1 == 0 {
                    waiting[height] = node;
                    break;
                }
                index >>= 1;
                height += 1;
                node = self.hashes.h(
                    key.fors_node(height as u32, (first >> height) + index),
                    &waiting[height - 1],
                    &node,
                );
            }
        }
        (tree_root, path)
    }

    fn wots_secret(&self, key: Position, chain: usize) -> Zeroizing<Node> {
        let address = key.address(Kind::WotsSecret, [key.leaf, chain as u32, 0]);
        self.secret_node(address)
    }

    /// Chain `chain` of the one-time key at `key` from its secret start to step `to`, by the
    /// steps of [`wots::chain`]. Every value below the step a signature reveals is secret, so the
    /// value stays in one place that is wiped when it goes out of scope.
    fn secret_chain(&self, key: Position, chain: usize, to: u32) -> Zeroizing<Node> {
        let mut value = self.wots_secret(key, chain);
        let mut digest = Zeroizing::new([0; 32]);
        for step in 0..to {
            let address = key.address(Kind::WotsChain, [key.leaf, chain as u32, step]);
            self.hashes.f_into(address, &value, &mut digest);
            value.copy_from_slice(&digest[..N]);
        }
        value
    }

    fn wots_public_key(&self, key: Position) -> Node {
        let endpoints: [Node; WOTS_CHAINS] =
            core::array::from_fn(|chain| *self.secret_chain(key, chain, WOTS_MAX_DIGIT));
        wots::compress_endpoints(&self.hashes, key, &endpoints)
    }

    /// [`Self::wots_public_key`] of each leaf from `key.leaf` on, one per slot of `out`. The
    /// chains of these keys run in SIMD lanes, each through the same hashes at the same
    /// addresses as [`Self::secret_chain`]. The lane buffers hold secret chain values and are
    /// wiped when they go out of scope.
    ///
    /// The keys are built [`LANES`](crate::lanes::LANES) at a time. The chains of that many keys
    /// fill whole groups of lanes, so only the last batch of a call can leave lanes idle, and
    /// the chain ends in memory are those of one batch, not of the whole tree.
    #[cfg(feature = "simd")]
    fn wots_public_keys(&self, key: Position, out: &mut [Node]) {
        use super::hash::{truncate, write_input};
        use crate::lanes::LANES;
        let mut endpoints = vec![[0; N]; out.len().min(LANES) * WOTS_CHAINS];
        let mut inputs = Zeroizing::new([[0; 64]; LANES]);
        let mut digests = Zeroizing::new([[0; 32]; LANES]);
        for (batch, nodes) in out.chunks_mut(LANES).enumerate() {
            let first = key.leaf + (batch * LANES) as u32;
            let job = |index: usize| {
                let leaf = Position {
                    leaf: first + (index / WOTS_CHAINS) as u32,
                    ..key
                };
                (leaf, (index % WOTS_CHAINS) as u32)
            };
            let endpoints = &mut endpoints[..nodes.len() * WOTS_CHAINS];
            for (group, ends) in endpoints.chunks_mut(LANES).enumerate() {
                let (inputs, digests) = (&mut inputs[..ends.len()], &mut digests[..ends.len()]);
                for (lane, input) in inputs.iter_mut().enumerate() {
                    let (leaf, chain) = job(group * LANES + lane);
                    let address = leaf.address(Kind::WotsSecret, [leaf.leaf, chain, 0]);
                    write_input(input, &address, &[&self.sk_seed[..]]);
                }
                self.hashes.f_many(inputs, digests);
                for step in 0..WOTS_MAX_DIGIT {
                    for (lane, (input, digest)) in inputs.iter_mut().zip(&*digests).enumerate() {
                        let (leaf, chain) = job(group * LANES + lane);
                        let address = leaf.address(Kind::WotsChain, [leaf.leaf, chain, step]);
                        write_input(input, &address, &[&digest[..]]);
                    }
                    self.hashes.f_many(inputs, digests);
                }
                for (end, digest) in ends.iter_mut().zip(&*digests) {
                    *end = truncate(digest);
                }
            }
            for (offset, (node, ends)) in nodes
                .iter_mut()
                .zip(endpoints.chunks_exact(WOTS_CHAINS))
                .enumerate()
            {
                let leaf = Position {
                    leaf: first + offset as u32,
                    ..key
                };
                *node = wots::compress_endpoints(&self.hashes, leaf, ends.try_into().unwrap());
            }
        }
    }

    /// Appends the one-time signature of `message` under the key at `key`, trying counters
    /// from zero until the digit sum satisfies `sum_ok`. The search runs in order on one
    /// thread, so the honest signer always emits the smallest qualifying counter. A one-time
    /// key that released a second set of digits would be close to forgeable.
    ///
    /// Returns the time the search took by `stopwatch`, and how many counters it tried.
    fn wots_sign(
        &self,
        key: Position,
        message: &Node,
        sum_ok: impl Fn(bool, u32) -> bool,
        out: &mut &mut [u8],
        stopwatch: &mut Stopwatch,
    ) -> (Nanos, u32) {
        let (counter, digits) = super::digits::find_counter(&self.hashes, key, message, sum_ok);
        let search_ns = stopwatch.lap();
        append(out, &counter);
        for (chain, digit) in digits.into_iter().enumerate() {
            append(out, &self.secret_chain(key, chain, digit)[..]);
        }
        (search_ns, u32::from_be_bytes(counter).saturating_add(1))
    }

    /// Build the live part of this tree, then fold in each omitted right sibling, timing each
    /// of the three with `stopwatch`.
    fn tree(
        &self,
        key: Position,
        workers: usize,
        stopwatch: &mut Stopwatch,
    ) -> (Levels, TreeTrace) {
        let (live, full) = self.live_and_full_heights(key);
        let leaves = self.leaves(key, live, workers);
        let leaves_ns = stopwatch.lap();
        let mut levels = merkle_levels(&self.hashes, leaves, |h, i| key.tree_node(h, i));
        let merkle_ns = stopwatch.lap();
        self.fold_pruned_siblings(key, &mut levels, live, full);
        let trace = TreeTrace {
            leaves_ns,
            merkle_ns,
            pruned_ns: stopwatch.lap(),
        };
        (levels, trace)
    }

    /// The height of the part of the tree at `key` that this key builds, and the tree's full
    /// height.
    fn live_and_full_heights(&self, key: Position) -> (usize, usize) {
        let full = HEIGHTS[key.layer];
        let live = match self.mode {
            KeyMode::Regular => LIVE_HEIGHTS[key.layer],
            KeyMode::Custody => full,
        };
        (live, full)
    }

    /// Grows `levels`, the built part of the tree at `key`, from height `live` to `full`: at
    /// each height the omitted right sibling comes from `SK.prf`, and their parent is the next
    /// level.
    fn fold_pruned_siblings(&self, key: Position, levels: &mut Levels, live: usize, full: usize) {
        for h in live..full {
            let mut mac = KeyedBlake2b::personalized(
                &self.sk_prf[..],
                &PRUNED_NODE_PERSONALIZATION,
                &self.public_key[..N],
            );
            mac.update(&key.tree_node(h as u32, 1));
            let last = levels.len() - 1;
            let pair = &mut levels[last];
            let mut tag = Zeroizing::new([0; 64]);
            mac.finalize_into(&mut tag);
            pair.push(tag[..N].try_into().unwrap());
            let parent = self
                .hashes
                .h(key.tree_node(h as u32 + 1, 0), &pair[0], &pair[1]);
            levels.push(vec![parent]);
        }
    }

    fn leaves(&self, key: Position, height: usize, workers: usize) -> Vec<Node> {
        let mut leaves = vec![[0; N]; 1 << height];
        let fill = |signer: &Self, key: Position, start: usize, chunk: &mut [Node]| {
            #[cfg(feature = "simd")]
            if crate::lanes::available() {
                let first = Position {
                    leaf: start as u32,
                    ..key
                };
                return signer.wots_public_keys(first, chunk);
            }
            for leaf in start..start + chunk.len() {
                chunk[leaf - start] = signer.wots_public_key(Position {
                    leaf: leaf as u32,
                    ..key
                });
            }
        };
        #[cfg(feature = "std")]
        if workers > 1 {
            let chunk_size = leaves.len().div_ceil(workers);
            std::thread::scope(|scope| {
                for (i, chunk) in leaves.chunks_mut(chunk_size).enumerate() {
                    scope.spawn(move || fill(self, key, i * chunk_size, chunk));
                }
            });
            return leaves;
        }
        #[cfg(not(feature = "std"))]
        let _ = workers;
        fill(self, key, 0, &mut leaves);
        leaves
    }
}

/// Writes the header, the context and the message to `mac`, in the order they are hashed.
fn update_parts(mac: &mut KeyedBlake2b, message_with_context: &MessageWithContext) {
    let [header, context, message] = message_with_context.parts_in_order();
    mac.update(header);
    mac.update(context);
    mac.update(message);
}

/// The rule an honest signer applies in every layer: the required prefix and the digits at
/// the required sum.
fn honest_counter(_layer: usize, clear: bool, sum: u32) -> bool {
    clear && sum == WOTS_DIGIT_SUM
}

/// The threads a custody build uses: every available CPU.
#[cfg(feature = "std")]
fn default_workers() -> usize {
    std::thread::available_parallelism().map_or(1, usize::from)
}

/// The threads a custody build uses: one, without the standard library.
#[cfg(not(feature = "std"))]
fn default_workers() -> usize {
    1
}

/// A heap copy of a secret seed, written in place so that no stack temporary holds it.
fn boxed(secret: &Node) -> Box<Node> {
    let mut boxed = Box::new([0; N]);
    boxed.copy_from_slice(secret);
    boxed
}

impl Drop for SigningKey {
    fn drop(&mut self) {
        self.sk_seed.zeroize();
        self.sk_prf.zeroize();
    }
}

fn merkle_levels(
    hashes: &Hashes,
    leaves: Vec<Node>,
    address_at: impl Fn(u32, u32) -> Address,
) -> Levels {
    let mut levels = vec![leaves];
    for height in 1.. {
        let below = &levels[levels.len() - 1];
        if below.len() == 1 {
            break;
        }
        let mut parents = Vec::with_capacity(below.len() / 2);
        for (pair, index) in below.chunks_exact(2).zip(0..) {
            parents.push(hashes.h(address_at(height, index), &pair[0], &pair[1]));
        }
        levels.push(parents);
    }
    levels
}

/// The parents of the nodes in `below`, pair by pair, hashed in SIMD lanes. `address_at(i)`
/// addresses parent `i`.
#[cfg(feature = "simd")]
fn parents_in_lanes(
    hashes: &Hashes,
    below: &[Node],
    address_at: impl Fn(u32) -> Address,
) -> Vec<Node> {
    use super::hash::{truncate, write_input};
    use crate::lanes::LANES;
    let mut parents = vec![[0; N]; below.len() / 2];
    let mut inputs = [[0; 64]; LANES];
    let mut digests = [[0; 32]; LANES];
    for (group, nodes) in parents.chunks_mut(LANES).enumerate() {
        let (inputs, digests) = (&mut inputs[..nodes.len()], &mut digests[..nodes.len()]);
        for (lane, input) in inputs.iter_mut().enumerate() {
            let index = group * LANES + lane;
            let children = [&below[2 * index][..], &below[2 * index + 1][..]];
            write_input(input, &address_at(index as u32), &children);
        }
        hashes.h_many(inputs, digests);
        for (node, digest) in nodes.iter_mut().zip(&*digests) {
            *node = truncate(digest);
        }
    }
    parents
}

/// The sibling of the ancestor of `leaf` at `height` (`leaf` itself at height 0).
fn sibling(levels: &Levels, height: usize, leaf: u32) -> &Node {
    &levels[height][((leaf >> height) ^ 1) as usize]
}

/// The sibling of `leaf` and of each of its ancestors below the root, lowest first.
#[cfg(test)]
fn sibling_path(levels: &Levels, leaf: u32) -> impl Iterator<Item = &Node> {
    (0..levels.len() - 1).map(move |height| sibling(levels, height, leaf))
}

fn root(levels: &Levels) -> &Node {
    &levels[levels.len() - 1][0]
}

#[cfg(test)]
mod tests {
    use super::*;

    // Exercise the std dispatch even on a single-CPU runner. Eight leaves split 3, 3, 2.
    #[cfg(feature = "std")]
    #[test]
    fn uneven_parallel_chunks_match_serial_leaves() {
        let key = SigningKey::from_seed(KeyMode::Regular, &mut [1; 2 * N], [3; N]);
        let top = Position::new(TOP_LAYER, 0);
        assert_eq!(key.leaves(top, 3, 3), key.leaves(top, 3, 1));
    }

    #[test]
    fn signature_fields_must_fit_in_the_remaining_space() {
        let mut candidate = [0; 4];
        let mut remaining = candidate.as_mut_slice();
        append(&mut remaining, &[1, 2]);
        let result = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            append(&mut remaining, &[3, 4, 5]);
        }));
        assert!(result.is_err());
        assert_eq!(remaining, &[0, 0]);
        append(&mut remaining, &[3, 4]);
        assert!(remaining.is_empty());
        assert_eq!(candidate, [1, 2, 3, 4]);
    }

    #[test]
    fn key_generation_wipes_the_secret_if_the_first_clock_read_panics() {
        let mut secret = [0x55; 2 * N];
        let result = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            SigningKey::build(
                KeyMode::Regular,
                &mut secret,
                [0; N],
                default_workers,
                || panic!("clock failed"),
            )
        }));
        assert!(result.is_err());
        assert_eq!(secret, [0; 2 * N]);
    }

    /// One-time keys built in lanes equal the scalar ones in every layer, for calls of less than
    /// one batch of keys, exactly one, and several with a short last batch.
    #[cfg(feature = "simd")]
    #[test]
    fn lane_built_one_time_keys_match_the_scalar_ones() {
        let key = SigningKey::from_seed(KeyMode::Regular, &mut [1; 2 * N], [3; N]);
        let top = HEIGHTS.len() - 1;
        let cases = [
            (0, 0x1234_5678, 1),
            (1, 77, 3),
            (top, 0, 16),
            (top, 0, 17),
            (top, 5, 37),
            (0, 254, 2),
        ];
        for (layer, index, count) in cases {
            let first = Position::new(layer, index);
            let mut lanes = vec![[0; N]; count];
            key.wots_public_keys(first, &mut lanes);
            for (offset, node) in lanes.iter().enumerate() {
                let leaf = Position {
                    leaf: first.leaf + offset as u32,
                    ..first
                };
                assert_eq!(
                    *node,
                    key.wots_public_key(leaf),
                    "layer {layer}, leaf {}",
                    leaf.leaf
                );
            }
        }
    }

    /// The FORS levels built in lanes give the root and sibling path of the streamed scalar
    /// tree, for every tree and for leaves at both ends and in between.
    #[cfg(feature = "simd")]
    #[test]
    fn lane_built_fors_levels_match_the_streamed_trees() {
        let key = SigningKey::from_seed(KeyMode::Regular, &mut [1; 2 * N], [3; N]);
        let position = Position::new(0, 0x1234_5678);
        let levels = key.fors_levels(position);
        for tree in 0..FORS_TREES {
            let first = fors::first_leaf(tree);
            for chosen in [0, 1, 0x2a5, (1 << FORS_HEIGHT) - 1] {
                let (tree_root, path) = key.fors_tree(position, first, chosen);
                assert_eq!(tree_root, levels[FORS_HEIGHT][tree], "tree {tree}");
                for (height, sibling) in path.iter().enumerate() {
                    let index = ((first + chosen) >> height) ^ 1;
                    assert_eq!(*sibling, levels[height][index as usize], "tree {tree}");
                }
            }
        }
    }

    /// Streaming a FORS tree gives the root and sibling path that building every level gives,
    /// for every leaf a signature can choose.
    #[test]
    fn streamed_fors_tree_matches_every_level_built() {
        let key = SigningKey::from_seed(KeyMode::Regular, &mut [1; 2 * N], [3; N]);
        for (tree, index) in [(0, 0x1234_5678), (FORS_TREES - 1, 0xffff_ff00)] {
            let position = Position::new(0, index);
            let first = fors::first_leaf(tree);
            let leaves = (0..1 << FORS_HEIGHT)
                .map(|leaf| {
                    let secret = key.fors_secret(position, first, leaf);
                    key.hashes.f(position.fors_node(0, first + leaf), &secret)
                })
                .collect();
            let levels = merkle_levels(&key.hashes, leaves, |height, index| {
                position.fors_node(height, (first >> height) + index)
            });
            for chosen in 0..1 << FORS_HEIGHT {
                let (tree_root, path) = key.fors_tree(position, first, chosen);
                assert_eq!(tree_root, *root(&levels), "leaf {chosen}");
                assert!(
                    path.iter().eq(sibling_path(&levels, chosen)),
                    "leaf {chosen}"
                );
            }
        }
    }
}
