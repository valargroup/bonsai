//! Reference key generation and signing.
//!
//! Signing is deterministic: the same key and message always give the same signature. The
//! signer retains its prepared top tree and rebuilds the selected lower trees. It wipes its seeds on
//! drop, and wipes every other secret value it computes when that value goes out of scope, but is
//! not hardened against side channels. [`SigningKey::from_seeds`] and [`SigningKey::sign`]
//! withhold their output unless two computations agree, which guards against a single computation
//! fault. No public function returns a key or a signature from one unchecked computation.
use crate::backend::KeyedBlake2b;
use crate::hash::{message_digest, Address, Hashes, Kind, MessageDigest, Node, Position};
use crate::params::{
    FORS_HEIGHT, FORS_TREES, HEIGHTS, KEY_LABEL, LIVE_HEIGHTS, MESSAGE_LABEL, N, PARAMETER_BLOCK,
    PRUNED_NODE_LABEL, PRUNED_POSITION_BITS, PUBLIC_KEY_BYTES, SIGNATURE_BYTES, WOTS_CHAINS,
    WOTS_DIGIT_SUM, WOTS_MAX_DIGIT,
};
use crate::trace::{KeygenTrace, SignTrace, Stopwatch, TreeTrace};
use crate::{fors, verify, wots};
use alloc::{boxed::Box, vec, vec::Vec};
use blake2::{Blake2b512, Blake2s256, Digest};
use core::{fmt, ops::RangeInclusive};
use zeroize::{Zeroize, Zeroizing};

/// Every level of a Merkle tree, leaves first, root last.
type Levels = Vec<Vec<Node>>;

const TOP_LAYER: usize = HEIGHTS.len() - 1;

/// Selects the top tree built from the input seeds. Both modes share a verifier.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[repr(u8)]
pub enum KeyMode {
    Regular = 0,
    Custody = 1,
}

/// Derives SK.seed (role 0) and SK.prf (role 1) from both secret inputs. The BLAKE2b key is the
/// first input followed by the second, so changing either input changes both secrets. The BLAKE2b
/// message is the key label, the mode and role bytes, then the BLAKE2b-512 hash of the parameter
/// block, so a change to any parameter or label also gives unrelated secrets.
///
/// The concatenated key, the keyed BLAKE2b states and tags, and both returned secrets are wiped
/// when they go out of scope.
pub(crate) fn derive_secrets(
    first: &Node,
    second: &Node,
    mode: KeyMode,
) -> (Zeroizing<Node>, Zeroizing<Node>) {
    let mut key = Zeroizing::new([0; 2 * N]);
    key[..N].copy_from_slice(first);
    key[N..].copy_from_slice(second);
    let parameters = Blake2b512::digest(PARAMETER_BLOCK);
    let derive = |role: u8| {
        let mut mac = KeyedBlake2b::new(&key[..], KEY_LABEL);
        mac.update(&[mode as u8, role]);
        mac.update(&parameters);
        let tag = Zeroizing::new(mac.finalize());
        // The fault hook taps only the bytes the secret keeps.
        let kept: &Node = tag.first_chunk().expect("the tag is longer than a node");
        let mut secret = Zeroizing::new([0; N]);
        *secret = tap!(Secret, *kept);
        secret
    };
    (derive(0), derive(1))
}

/// Why [`SigningKey::sign`] released no signature, or why [`SigningKey::from_seeds`] returned no
/// key.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[non_exhaustive]
pub enum SignError {
    /// The mode, a secret seed, the public seed, a hash state prepared from it or the public key
    /// differs from the value the key recorded when it was generated.
    KeyMaterialChanged,
    /// No randomizer counter in the 32-bit range selects a position the key can sign at.
    RandomizerExhausted,
    /// No one-time counter in the 32-bit range qualifies in this hypertree layer (0 is the
    /// bottom layer).
    CounterExhausted { layer: usize },
    /// Two computations that must agree gave different bytes.
    Mismatch,
    /// The signature does not verify under the key's own public key.
    DoesNotVerify,
    /// A one-time signature used a qualifying counter larger than the smallest one.
    NotCanonical,
    /// The randomizer search accepted a position outside a regular key's live subtrees. The
    /// honest search rejects every such position, so only a fault causes this.
    OutsideLiveSubtrees,
}

impl fmt::Display for SignError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::KeyMaterialChanged => f.write_str("key material changed since key generation"),
            Self::RandomizerExhausted => f.write_str("randomizer counter exhausted"),
            Self::CounterExhausted { layer } => {
                write!(f, "one-time counter exhausted in layer {layer}")
            }
            Self::Mismatch => f.write_str("two computations gave different bytes"),
            Self::DoesNotVerify => f.write_str("signature does not verify under its public key"),
            Self::NotCanonical => f.write_str("signature skipped a qualifying counter"),
            Self::OutsideLiveSubtrees => {
                f.write_str("selected position lies outside the key's live subtrees")
            }
        }
    }
}

impl core::error::Error for SignError {}

/// Checks the agreed candidate with the public key before the signer releases its bytes.
pub(crate) fn check_signature_for_release(
    public_key: &[u8; PUBLIC_KEY_BYTES],
    message: &[u8],
    signature: &[u8; SIGNATURE_BYTES],
) -> Result<(), SignError> {
    if !verify(public_key, message, signature) {
        return Err(SignError::DoesNotVerify);
    }
    let canonical = crate::canonical::smallest_counters(public_key, message, signature);
    if !tap!(CanonicalCounters, canonical) {
        return Err(SignError::NotCanonical);
    }
    Ok(())
}

/// A signing key: two secret seeds, the public seed and the prepared top tree.
///
/// The key wipes both secret seeds on drop. Each sits in a heap allocation of its own, so moving
/// the key copies a pointer and leaves no copy of a seed behind.
pub struct SigningKey {
    mode: KeyMode,
    sk_seed: Box<Node>,
    sk_prf: Box<Node>,
    public_key: [u8; PUBLIC_KEY_BYTES],
    hashes: Hashes,
    top: Levels,
    /// [`Self::material_digest`] when the key was generated.
    key_digest: [u8; 32],
}

/// Borrow the original arguments so unwinding wipes them in place, even if the
/// first clock read panics before key generation starts.
struct SecretInputs<'a> {
    first: &'a mut Node,
    second: &'a mut Node,
}

impl Drop for SecretInputs<'_> {
    fn drop(&mut self) {
        self.first.zeroize();
        self.second.zeroize();
    }
}

impl SigningKey {
    /// Derives both `SK.seed` and `SK.prf` from the ordered pair (`first_secret`, `second_secret`)
    /// and the selected mode, and builds the key twice. Returns the key only if both builds agree
    /// on the public key, the digest of the key material and every node of the top tree. Choose
    /// a fresh uniform public seed `pk_seed` for each key, or derive it with a keyed pseudorandom
    /// function on a path unique to that key. Use separate paths across modes and scheme
    /// revisions. Key derivation uses `pk_seed` unchanged, even when the signing secrets change.
    ///
    /// One wrong value during key generation gives a public key that the honest key cannot sign
    /// for: after a restart the signer derives the honest key again, and funds sent to the
    /// faulty public key are lost. Each build derives `SK.seed` and `SK.prf` from the two secret
    /// inputs, prepares its own hash states and builds its own top tree, so the two share no
    /// intermediate value.
    ///
    /// Each regular build computes 512 leaves. Each custody build computes all 65,536 and
    /// distributes them across available CPUs when built with the default standard-library
    /// support. The builds run one after the other, so key generation costs about twice one
    /// build.
    ///
    /// The function wipes its own copies of `first_secret` and `second_secret` and every value it
    /// derives from them, except the secret seeds the key keeps and wipes on drop. The arrays are
    /// `Copy`: the caller wipes the ones it holds. The input copies in this function are
    /// wiped on success, on error and when a panic unwinds through the function.
    ///
    /// # Errors
    ///
    /// [`SignError::Mismatch`] if the two builds differ.
    pub fn from_seeds(
        mode: KeyMode,
        mut first_secret: Node,
        mut second_secret: Node,
        pk_seed: Node,
    ) -> Result<Self, SignError> {
        Self::build_checked(
            mode,
            &mut first_secret,
            &mut second_secret,
            pk_seed,
            Stopwatch::off,
        )
        .map(|(key, _)| key)
    }

    /// [`Self::from_seeds`], also timing each phase of the first build and then the second
    /// build and comparison with `clock`, which returns nanoseconds. Gives the same key.
    ///
    /// # Errors
    ///
    /// [`SignError::Mismatch`] if the two builds differ.
    #[cfg(feature = "trace")]
    pub fn from_seeds_traced(
        mode: KeyMode,
        mut first_secret: Node,
        mut second_secret: Node,
        pk_seed: Node,
        clock: &mut dyn FnMut() -> u64,
    ) -> Result<(Self, KeygenTrace), SignError> {
        Self::build_checked(mode, &mut first_secret, &mut second_secret, pk_seed, || {
            Stopwatch::new(clock)
        })
    }

    /// Start timing only after both inputs are guarded. Return a key only if both builds agree.
    fn build_checked<'a>(
        mode: KeyMode,
        first: &mut Node,
        second: &mut Node,
        pk_seed: Node,
        start: impl FnOnce() -> Stopwatch<'a>,
    ) -> Result<(Self, KeygenTrace), SignError> {
        let inputs = SecretInputs { first, second };
        let workers = default_workers();
        let stopwatch = &mut start();
        let (sk_seed, sk_prf) = derive_secrets(inputs.first, inputs.second, mode);
        let secrets_ns = stopwatch.lap();
        let (first, top) =
            Self::build_derived(mode, &sk_seed, &sk_prf, pk_seed, workers, stopwatch);
        let second = Self::build(mode, inputs.first, inputs.second, pk_seed, workers);
        // No public key leaves before two computations of it agree.
        if first.public_key != second.public_key
            || first.key_digest != second.key_digest
            || first.top != second.top
        {
            return Err(SignError::Mismatch);
        }
        let checks_ns = stopwatch.lap();
        let trace = KeygenTrace {
            secrets_ns,
            top,
            checks_ns,
        };
        Ok((first, trace))
    }

    /// Builds the key once and checks nothing. Only [`Self::build_checked`] and tests call it.
    pub(crate) fn build(
        mode: KeyMode,
        first_secret: &Node,
        second_secret: &Node,
        pk_seed: Node,
        workers: usize,
    ) -> Self {
        let (sk_seed, sk_prf) = derive_secrets(first_secret, second_secret, mode);
        Self::build_derived(
            mode,
            &sk_seed,
            &sk_prf,
            pk_seed,
            workers,
            &mut Stopwatch::off(),
        )
        .0
    }

    /// Builds the key from the derived secret seeds, timing the top tree with `stopwatch`. The
    /// key keeps its own copies of the seeds.
    fn build_derived(
        mode: KeyMode,
        sk_seed: &Node,
        sk_prf: &Node,
        pk_seed: Node,
        workers: usize,
        stopwatch: &mut Stopwatch,
    ) -> (Self, TreeTrace) {
        let mut key = Self {
            mode,
            sk_seed: boxed(sk_seed),
            sk_prf: boxed(sk_prf),
            public_key: [0; PUBLIC_KEY_BYTES],
            hashes: Hashes::new(&pk_seed),
            top: Vec::new(),
            key_digest: [0; 32],
        };
        let top = Position::new(TOP_LAYER, 0);
        key.public_key[..N].copy_from_slice(&pk_seed);
        let workers = if mode == KeyMode::Custody { workers } else { 1 };
        let (levels, trace) = key.tree(top, workers, stopwatch);
        key.top = levels;
        key.public_key[N..].copy_from_slice(root(&key.top));
        key.key_digest = key.material_digest();
        (key, trace)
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

    /// Signs the exact `message` bytes. The caller enforces the lifetime budget across all
    /// copies and restores of this key: 2^21 signatures in regular mode or 2^28 in custody mode.
    ///
    /// `sign` checks the following before releasing a signature.
    ///
    /// 1. The key material still matches the digest recorded at key generation: the mode, both
    ///    secret seeds, the public seed, the hash states prepared from it and the public key. A
    ///    changed value would make every later signature wrong, and both computations below
    ///    would agree on it.
    /// 2. Two computations of the whole signature agree on every byte. Besides the key
    ///    material, they share only the top tree and the hash states from key generation. Each
    ///    derives the randomizer, builds the FORS trees and both lower trees, and runs every
    ///    serial counter search again.
    /// 3. The signature verifies under the key's public key, by code that shares no state with
    ///    the two computations.
    /// 4. Every one-time signature uses the smallest qualifying counter for its layer.
    ///
    /// One wrong value in a FORS tree, a lower tree or a counter search gives a signature that
    /// verifies and whose one-time key has signed a second value, which brings a forgery within
    /// reach. Verification alone misses it, and the comparison of step 2 catches it.
    /// Verification catches a wrong value common to both computations in code the verifier
    /// does not share, such as a corrupted top-tree node on the signature's path.
    ///
    /// A skipped randomizer counter gives a valid signature at another position, and the
    /// comparison withholds it too. A randomizer counter that a fault accepts although the search
    /// rejects it selects a position outside a regular key's live subtrees, and that computation
    /// returns [`SignError::OutsideLiveSubtrees`]. If a fault makes a computation panic instead,
    /// the panic releases nothing.
    ///
    /// The checks assume one fault per call. Two faults, such as one that corrupts a
    /// computation and one that skips the comparison, can release a faulty signature.
    ///
    /// The key-material check runs before the two computations and again after them, before
    /// verification. So a change during either computation fails the second check.
    ///
    /// # Errors
    ///
    /// [`SignError::KeyMaterialChanged`], [`SignError::Mismatch`],
    /// [`SignError::DoesNotVerify`] or [`SignError::NotCanonical`] when a check fails,
    /// [`SignError::RandomizerExhausted`] or
    /// [`SignError::CounterExhausted`] when a counter search exhausts its range, which no key
    /// reaches in practice, and [`SignError::OutsideLiveSubtrees`] as above. No signature byte
    /// leaves on any error, and `sign` wipes both computations on every exit.
    pub fn sign(&self, message: &[u8]) -> Result<[u8; SIGNATURE_BYTES], SignError> {
        self.checked_signature(message, &mut Stopwatch::off(), &mut SignTrace::default())
    }

    /// [`Self::sign`], also timing each phase of the first computation and then the checks with
    /// `clock`, which returns nanoseconds. Gives the same signature.
    ///
    /// # Errors
    ///
    /// The errors of [`Self::sign`].
    #[cfg(feature = "trace")]
    pub fn sign_traced(
        &self,
        message: &[u8],
        clock: &mut dyn FnMut() -> u64,
    ) -> Result<([u8; SIGNATURE_BYTES], SignTrace), SignError> {
        let mut trace = SignTrace::default();
        let signature = self.checked_signature(message, &mut Stopwatch::new(clock), &mut trace)?;
        Ok((signature, trace))
    }

    /// Runs the checks of [`Self::sign`], timing the phases of the first computation and then
    /// the checks with `stopwatch` into `trace`.
    fn checked_signature(
        &self,
        message: &[u8],
        stopwatch: &mut Stopwatch,
        trace: &mut SignTrace,
    ) -> Result<[u8; SIGNATURE_BYTES], SignError> {
        // Keep both candidate signatures in wiping buffers until every release check passes.
        self.check_key_material()?;
        let checks_ns = stopwatch.lap();
        let first = self.sign_choosing(message, honest_counter, stopwatch, trace)?;
        // A faster first computation, such as a parallel counter search, must keep this second
        // one on the serial search, so that the two do not share a scheduling bug.
        let second = self.sign_choosing(
            message,
            honest_counter,
            &mut Stopwatch::off(),
            &mut SignTrace::default(),
        )?;
        if first != second {
            return Err(SignError::Mismatch);
        }
        // Before verification, so that the check, not verification, withholds a signature
        // made with key material that changed after the first check.
        self.check_key_material()?;
        let signature: &[u8; SIGNATURE_BYTES] = first
            .as_slice()
            .try_into()
            .map_err(|_| SignError::DoesNotVerify)?;
        check_signature_for_release(&self.public_key, message, signature)?;
        trace.checks_ns = checks_ns + stopwatch.lap();
        Ok(*signature)
    }

    /// BLAKE2s-256 of the long-lived values that every signature depends on and that no
    /// signature recomputes: the mode, `SK.seed`, `SK.prf`, the public seed the hash functions
    /// start from, the hash states prepared from it, and the public key. The digest starts from
    /// a fresh BLAKE2s state, not from the prepared state of F. It covers each prepared state
    /// through the output of that state with nothing appended.
    ///
    /// The digest leaves out the top tree, which both computations also share. A changed node
    /// on the signature's path makes the signature fail verification, because the verifier
    /// rebuilds the top root from the sibling path. A changed node off the path stays out of the
    /// signature. Covering the tree would hash 2.6 MB of a custody key's nodes at each check.
    fn material_digest(&self) -> [u8; 32] {
        let (short, long) = self.hashes.prepared_outputs();
        Blake2s256::new()
            .chain_update([self.mode as u8])
            .chain_update(&self.sk_seed[..])
            .chain_update(&self.sk_prf[..])
            .chain_update(self.hashes.pk_seed)
            .chain_update(short)
            .chain_update(long)
            .chain_update(self.public_key)
            .finalize()
            .into()
    }

    /// Fails unless the key material still matches the digest recorded at key generation.
    fn check_key_material(&self) -> Result<(), SignError> {
        let intact = self.material_digest() == self.key_digest;
        if tap!(KeyMaterialCheck, intact) {
            Ok(())
        } else {
            Err(SignError::KeyMaterialChanged)
        }
    }

    /// Every level of the prepared top tree, leaves first.
    #[cfg(test)]
    pub(crate) fn top_levels(&self) -> &[Vec<Node>] {
        &self.top
    }

    /// Computes the signature once and checks nothing, so tests can compare a single computation
    /// with [`Self::sign`]. Only test builds have it.
    #[cfg(test)]
    pub(crate) fn sign_once(&self, message: &[u8]) -> Result<[u8; SIGNATURE_BYTES], SignError> {
        let mut trace = SignTrace::default();
        let out = self.sign_choosing(message, honest_counter, &mut Stopwatch::off(), &mut trace)?;
        Ok(to_signature(&out))
    }

    /// Signs once with another rule for accepting a one-time counter, so tests can build
    /// signatures that break or bend that rule in one layer. Only test builds have it: an honest
    /// signer always takes the smallest qualifying counter.
    #[cfg(test)]
    pub(crate) fn sign_with(
        &self,
        message: &[u8],
        sum_ok: impl Fn(usize, bool, u32) -> bool,
    ) -> [u8; SIGNATURE_BYTES] {
        let mut trace = SignTrace::default();
        let out = self
            .sign_choosing(message, sum_ok, &mut Stopwatch::off(), &mut trace)
            .unwrap_or_else(|error| panic!("{error}"));
        to_signature(&out)
    }

    /// Computes one signature and checks nothing, giving each layer the first counter from zero
    /// upward that `sum_ok` accepts, and times each phase with `stopwatch` into `trace`. Fails if
    /// a counter search exhausts its range or the position lies outside the live subtrees, before
    /// any part of the signature leaves.
    ///
    /// The signature stays in one heap buffer that wipes itself on drop, so a partial,
    /// rejected or copied-out signature leaves no bytes behind on any exit. The buffer starts
    /// at its final size and never grows, so no reallocation leaves a copy, and the stack holds
    /// no copy of the signature until a caller takes one.
    fn sign_choosing(
        &self,
        message: &[u8],
        sum_ok: impl Fn(usize, bool, u32) -> bool,
        stopwatch: &mut Stopwatch,
        trace: &mut SignTrace,
    ) -> Result<Zeroizing<Vec<u8>>, SignError> {
        let (randomizer, digest, tries) = self.randomizer(message)?;
        trace.randomizer_ns = stopwatch.lap();
        trace.randomizer_tries = tries;
        let mut out = Zeroizing::new(Vec::with_capacity(SIGNATURE_BYTES));
        out.extend(tap!(RandomizerOut, randomizer));

        let mut signed = self.fors_sign(&digest, &mut out);
        trace.fors_ns = stopwatch.lap();
        let mut index = digest.index;
        for layer in 0..HEIGHTS.len() {
            let key = Position::new(layer, index);
            let (search_ns, tries) = self.wots_sign(
                key,
                &signed,
                |clear, sum| sum_ok(layer, clear, sum),
                &mut out,
                stopwatch,
            )?;
            trace.wots_search_ns[layer] = search_ns;
            trace.wots_tries[layer] = tries;
            trace.wots_chains_ns[layer] = stopwatch.lap();
            let rebuilt;
            let levels = if layer == TOP_LAYER {
                &self.top
            } else {
                let (levels, tree) = self.tree(key, 1, stopwatch);
                trace.lower_trees[layer] = tree;
                rebuilt = levels;
                &rebuilt
            };
            for node in sibling_path(levels, key.leaf)? {
                out.extend(tap!(PathOut(layer), *node));
            }
            signed = *root(levels);
            index = key.tree;
            trace.paths_ns += stopwatch.lap();
        }
        Ok(out)
    }

    /// Tries counters from zero until the position belongs to the prepared top tree. The BLAKE2b
    /// takes the message, so the randomizer depends on it through the secret key. The counter
    /// comes last, so the BLAKE2b state after the message is computed once and each trial appends
    /// four bytes.
    /// Returns the randomizer, its message digest and how many randomizers it tried.
    fn randomizer(&self, message: &[u8]) -> Result<(Node, MessageDigest, u32), SignError> {
        let mut mac = KeyedBlake2b::new(&self.sk_prf[..], &self.public_key[..N]);
        mac.update(MESSAGE_LABEL);
        mac.update(message);
        let exhausted = SignError::RandomizerExhausted;
        for counter in counters(exhausted) {
            let mut attempt = mac.clone();
            attempt.update(&counter.to_be_bytes());
            let tag = attempt.finalize();
            let mut randomizer = [0; N];
            randomizer.copy_from_slice(&tag[..N]);
            let digest = message_digest(&randomizer, &self.public_key, message);
            let accepted = digest.grind == 0
                && (self.mode == KeyMode::Custody || digest.index & PRUNED_POSITION_BITS == 0);
            if tap!(RandomizerSearch(accepted), accepted) {
                return Ok((randomizer, tap!(Digest, digest), counter.saturating_add(1)));
            }
        }
        Err(exhausted)
    }

    /// Appends eighteen FORS proofs and returns the FORS public key.
    fn fors_sign(&self, digest: &MessageDigest, out: &mut Vec<u8>) -> Node {
        let key = Position::new(0, digest.index);
        let mut roots = [[0; N]; FORS_TREES];
        for (tree, root_slot) in roots.iter_mut().enumerate() {
            let first = fors::first_leaf(tree);
            let chosen = digest.fors_leaves[tree];
            let (tree_root, path) = self.fors_tree(key, first, chosen);
            // Copied from the wiped value without a stack copy, as are the chain values below.
            out.extend_from_slice(&tap!(ForsSecretOut, *self.fors_secret(key, first, chosen)));
            out.extend(tap!(ForsPathOut, path).iter().flatten());
            *root_slot = tree_root;
        }
        fors::compress_roots(&self.hashes, key, &roots)
    }

    /// The secret value of leaf `leaf` of the FORS tree whose first leaf is `first`, wiped when
    /// it goes out of scope.
    fn fors_secret(&self, key: Position, first: u32, leaf: u32) -> Zeroizing<Node> {
        let address = key.address(Kind::ForsSecret, [key.leaf, 0, first + leaf]);
        Zeroizing::new(self.hashes.f(address, &self.sk_seed))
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

    /// The secret start of chain `chain` of the one-time key at `key`, wiped when it goes out
    /// of scope.
    fn wots_secret(&self, key: Position, chain: usize) -> Zeroizing<Node> {
        let address = key.address(Kind::WotsSecret, [key.leaf, chain as u32, 0]);
        Zeroizing::new(self.hashes.f(address, &self.sk_seed))
    }

    /// Chain `chain` of the one-time key at `key` from its secret start to step `to`, by the
    /// steps of [`wots::chain`]. Every value below the step a signature reveals is secret, so the
    /// value stays in one place that is wiped when it goes out of scope.
    fn secret_chain(&self, key: Position, chain: usize, to: u32) -> Zeroizing<Node> {
        let mut value = self.wots_secret(key, chain);
        for step in 0..to {
            let address = key.address(Kind::WotsChain, [key.leaf, chain as u32, step]);
            *value = self.hashes.f(address, &value);
        }
        value
    }

    fn wots_public_key(&self, key: Position) -> Node {
        let endpoints: [Node; WOTS_CHAINS] =
            core::array::from_fn(|chain| *self.secret_chain(key, chain, WOTS_MAX_DIGIT));
        wots::compress_endpoints(&self.hashes, key, &endpoints)
    }

    /// Appends the one-time signature of `message` under the key at `key`, trying counters
    /// from zero until the digit sum satisfies `sum_ok`. The search runs in order on one
    /// thread, so the honest signer always emits the smallest qualifying counter. A one-time
    /// key that released a second set of digits would be close to forgeable.
    ///
    /// Returns the time the search took by `stopwatch`, and how many counters it tried. Fails
    /// without appending anything if no counter qualifies.
    fn wots_sign(
        &self,
        key: Position,
        message: &Node,
        sum_ok: impl Fn(bool, u32) -> bool,
        out: &mut Vec<u8>,
        stopwatch: &mut Stopwatch,
    ) -> Result<(u64, u32), SignError> {
        let search = wots::DigitSearch::new(&self.hashes.pk_seed, key, message);
        let exhausted = SignError::CounterExhausted { layer: key.layer };
        let (counter, words) = counters(exhausted)
            .find_map(|counter| {
                let counter = counter.to_be_bytes();
                let (clear, sum, words) = search.try_counter(&counter);
                let qualifies = sum_ok(clear, sum);
                tap!(Search(key.layer, qualifies), qualifies).then_some((counter, words))
            })
            .ok_or(exhausted)?;
        let search_ns = stopwatch.lap();
        out.extend(tap!(CounterOut(key.layer), counter));
        // The fault hook taps the digits, all of whose bits the signature uses.
        let digits = tap!(Digits(key.layer), wots::digits_from_words(&words));
        for (chain, digit) in digits.into_iter().enumerate() {
            let value = self.secret_chain(key, chain, digit);
            out.extend_from_slice(&tap!(ChainOut(key.layer), *value));
        }
        Ok((search_ns, u32::from_be_bytes(counter).saturating_add(1)))
    }

    /// Build the live part of this tree, then fold in each omitted right sibling, timing each
    /// of the three with `stopwatch`.
    fn tree(
        &self,
        key: Position,
        workers: usize,
        stopwatch: &mut Stopwatch,
    ) -> (Levels, TreeTrace) {
        let full = HEIGHTS[key.layer];
        let live = match self.mode {
            KeyMode::Regular => LIVE_HEIGHTS[key.layer],
            KeyMode::Custody => full,
        };
        let leaves = self.leaves(key, live, workers);
        let leaves_ns = stopwatch.lap();
        let mut levels = merkle_levels(&self.hashes, leaves, |h, i| key.tree_node(h, i));
        let merkle_ns = stopwatch.lap();
        for h in live..full {
            let mut mac = KeyedBlake2b::new(&self.sk_prf[..], &self.public_key[..N]);
            mac.update(PRUNED_NODE_LABEL);
            mac.update(&key.tree_node(h as u32, 1));
            let pair = levels.last_mut().unwrap();
            pair.push(tap!(
                Derived(key.layer),
                mac.finalize()[..N].try_into().unwrap()
            ));
            let parent = self
                .hashes
                .h(key.tree_node(h as u32 + 1, 0), &pair[0], &pair[1]);
            levels.push(vec![parent]);
        }
        let trace = TreeTrace {
            leaves_ns,
            merkle_ns,
            pruned_ns: stopwatch.lap(),
        };
        (levels, trace)
    }
    fn leaves(&self, key: Position, height: usize, workers: usize) -> Vec<Node> {
        let mut leaves = vec![[0; N]; 1 << height];
        let fill = |start: usize, chunk: &mut [Node]| {
            for (offset, node) in chunk.iter_mut().enumerate() {
                *node = self.wots_public_key(Position {
                    leaf: (start + offset) as u32,
                    ..key
                });
            }
        };
        #[cfg(feature = "std")]
        if workers > 1 {
            let chunk_size = leaves.len().div_ceil(workers);
            std::thread::scope(|scope| {
                for (i, chunk) in leaves.chunks_mut(chunk_size).enumerate() {
                    scope.spawn(move || fill(i * chunk_size, chunk));
                }
            });
            return leaves;
        }
        #[cfg(not(feature = "std"))]
        let _ = workers;
        fill(0, &mut leaves);
        leaves
    }
}

/// The rule an honest signer applies in every layer: the leading bit clear and the digits at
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

/// Every counter a search tries, in order. A search that tries them all without success fails
/// with `exhausted`. Test builds can narrow the range to reach that failure.
fn counters(exhausted: SignError) -> RangeInclusive<u32> {
    #[cfg(test)]
    if let Some(range) = crate::fault::bound(exhausted) {
        return range;
    }
    let _ = exhausted;
    0..=u32::MAX
}

/// Copies a finished signature out of the buffer that [`SigningKey::sign_choosing`] returns.
#[cfg(test)]
fn to_signature(out: &[u8]) -> [u8; SIGNATURE_BYTES] {
    out.try_into().expect("the fields add up to a signature")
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
        let parents = below
            .chunks_exact(2)
            .zip(0..)
            .map(|(pair, index)| hashes.h(address_at(height, index), &pair[0], &pair[1]))
            .collect();
        levels.push(parents);
    }
    levels
}

/// The sibling of `leaf` and of each of its ancestors below the root, lowest first.
///
/// Fails if `leaf` lies outside the tree's live leaves, which only a fault in the randomizer
/// search causes. Every index the path reads is then in range: below the live height the levels
/// halve, and above it each level holds the live root and its derived sibling.
fn sibling_path(levels: &Levels, leaf: u32) -> Result<impl Iterator<Item = &Node>, SignError> {
    if leaf as usize >= levels[0].len() {
        return Err(SignError::OutsideLiveSubtrees);
    }
    Ok(levels[..levels.len() - 1]
        .iter()
        .enumerate()
        .map(move |(height, nodes)| &nodes[((leaf >> height) ^ 1) as usize]))
}

fn root(levels: &Levels) -> &Node {
    &levels[levels.len() - 1][0]
}

#[cfg(test)]
mod checked_tests;
#[cfg(test)]
mod release_tests;

#[cfg(test)]
mod streamed_fors_tests {
    use super::*;

    /// Streaming a FORS tree gives the root and sibling path that building every level gives,
    /// for every leaf a signature can choose.
    #[test]
    fn streamed_fors_tree_matches_every_level_built() {
        let key = SigningKey::from_seeds(KeyMode::Regular, [1; N], [2; N], [3; N]).unwrap();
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
                    path.iter().eq(sibling_path(&levels, chosen).unwrap()),
                    "leaf {chosen}"
                );
            }
        }
    }
}
