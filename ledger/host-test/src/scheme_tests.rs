//! Tests of the app's scheme module, built for the host, against the reference signer and the
//! formulas of `docs/spec.md`.
use super::*;
use crate::support::reference;

impl Key {
    /// SK.seed and SK.prf, for the tests that search memory for them.
    pub(crate) fn secret_seeds(&self) -> [[u8; N]; 2] {
        [self.sk_seed.0, self.sk_prf.0]
    }
}

/// Fixture key 0, set up as the app sets it up.
fn fixture_key() -> Key {
    let mut setup = KeySetup::new(crate::fixture::secret(0), crate::fixture::public_seed(0));
    while setup.next_leaves(&mut [0; 12 * N]) != 0 {}
    setup.finish().unwrap()
}

pub(crate) struct TopWots {
    pub(crate) message: Node,
    pub(crate) digits: [u32; WOTS_CHAINS],
    #[cfg_attr(not(feature = "scheduled"), allow(dead_code))]
    pub(crate) counter: [u8; WOTS_COUNTER_BYTES],
    pub(crate) leaf: u32,
    pub(crate) smallest_counters: bool,
}

fn counter_qualifies(
    pk_seed: &[u8; N],
    address: &WotsHash,
    message: &Node,
    counter: [u8; WOTS_COUNTER_BYTES],
) -> bool {
    let digest = Blake2s256::new()
        .chain_update(WOTS_LABEL)
        .chain_update(pk_seed)
        .chain_update(address.compressed())
        .chain_update(message)
        .chain_update(counter)
        .finalize();
    digest[0] & 0x80 == 0 && wots_digits(&digest).iter().sum::<u32>() == WOTS_DIGIT_SUM
}

fn counter_is_smallest(
    pk_seed: &[u8; N],
    address: &WotsHash,
    message: &Node,
    counter: [u8; WOTS_COUNTER_BYTES],
) -> bool {
    !(0..u32::from_be_bytes(counter))
        .any(|smaller| counter_qualifies(pk_seed, address, message, smaller.to_be_bytes()))
}

fn take_node(signature: &[u8], at: &mut usize) -> Node {
    let node = Node::try_from(&signature[*at..*at + N]).unwrap();
    *at += N;
    node
}

fn fold(
    hash: &TreeHash,
    address: &WotsHash,
    mut node: Node,
    mut index: u32,
    height: u32,
    signature: &[u8],
    at: &mut usize,
) -> Node {
    for level in 1..=height {
        let sibling = take_node(signature, at);
        let (left, right) = if index & 1 == 0 {
            (&node, &sibling)
        } else {
            (&sibling, &node)
        };
        index >>= 1;
        let mut parent = address.tree_adrs();
        parent.tree_height.set(level);
        parent.tree_index.set(index);
        node = hash.h(&parent, left, right);
    }
    node
}

fn wots_leaf(
    hash: &TreeHash,
    pk_seed: &[u8; N],
    address: &WotsHash,
    message: &Node,
    signature: &[u8],
    at: &mut usize,
) -> (Node, bool) {
    let counter: [u8; WOTS_COUNTER_BYTES] =
        signature[*at..*at + WOTS_COUNTER_BYTES].try_into().unwrap();
    *at += WOTS_COUNTER_BYTES;
    let digest = Blake2s256::new()
        .chain_update(WOTS_LABEL)
        .chain_update(pk_seed)
        .chain_update(address.compressed())
        .chain_update(message)
        .chain_update(counter)
        .finalize();
    let digits = wots_digits(&digest);
    assert_eq!(digest[0] & 0x80, 0);
    assert_eq!(digits.iter().sum::<u32>(), WOTS_DIGIT_SUM);
    let mut ends = [0; WOTS_CHAINS * N];
    for (chain, (end, digit)) in ends.chunks_exact_mut(N).zip(digits).enumerate() {
        let value = take_node(signature, at);
        end.copy_from_slice(&hash.chain(address, chain as u32, value, digit..WOTS_STEPS));
    }
    (
        hash.t(&address.pk_adrs(), &ends),
        counter_is_smallest(pk_seed, address, message, counter),
    )
}

/// The top-WOTS message, digits and address reconstructed from public signature data. A fault
/// schedule can wrap this function to reconstruct the exact node a faulted signer used.
pub(crate) fn top_wots(public_key: &[u8; 2 * N], message: &[u8], signature: &[u8]) -> TopWots {
    let pk_seed: [u8; N] = public_key[..N].try_into().unwrap();
    let root: [u8; N] = public_key[N..].try_into().unwrap();
    let randomizer: [u8; N] = signature[..N].try_into().unwrap();
    let inner = Blake2b512::new()
        .chain_update(MESSAGE_LABEL)
        .chain_update(randomizer)
        .chain_update(pk_seed)
        .chain_update(root)
        .chain_update(message)
        .finalize();
    let digest = Blake2b512::new()
        .chain_update(DIGEST_LABEL)
        .chain_update(randomizer)
        .chain_update(pk_seed)
        .chain_update(inner)
        .chain_update([0; 4])
        .finalize();
    let fors_bits = FORS_TREES * FORS_HEIGHT as usize;
    let position = bits(&digest, fors_bits, TOTAL_HEIGHT as usize);
    let hash = TreeHash::new(&pk_seed);
    let tree_index = position >> HEIGHTS[0];
    let leaf_index = position & ((1 << HEIGHTS[0]) - 1);
    let fors_address = ForsTree::new(tree_index.into(), leaf_index);
    let mut roots: Array<Node, U18> = Array::default();
    let mut at = N;
    for (tree, root) in roots.iter_mut().enumerate() {
        let secret = take_node(signature, &mut at);
        let first = (tree as u32) << FORS_HEIGHT;
        let leaf = bits(&digest, tree * FORS_HEIGHT as usize, FORS_HEIGHT as usize);
        let global = first + leaf;
        let mut leaf_address = fors_address.clone();
        leaf_address.tree_height.set(0);
        leaf_address.tree_index.set(global);
        let mut node = hash.f(&leaf_address, &secret);
        let mut index = global;
        for level in 1..=FORS_HEIGHT {
            let sibling = take_node(signature, &mut at);
            let (left, right) = if index & 1 == 0 {
                (&node, &sibling)
            } else {
                (&sibling, &node)
            };
            index >>= 1;
            let mut parent = fors_address.clone();
            parent.tree_height.set(level);
            parent.tree_index.set(index);
            node = hash.h(&parent, left, right);
        }
        *root = node;
    }
    let mut signed = hash.t(
        &fors_address.fors_roots(),
        roots.map(|node| node.0).as_flattened(),
    );
    let mut index = position;
    let mut smallest_counters = true;
    for (layer, &height) in HEIGHTS.iter().enumerate().take(2) {
        let height = u32::from(height);
        let leaf = index & ((1 << height) - 1);
        let tree = index >> height;
        let mut address = tree_address(layer as u32, tree);
        address.key_pair_adrs.set(leaf);
        let (node, smallest) =
            wots_leaf(&hash, &pk_seed, &address, &signed, signature, &mut at);
        smallest_counters &= smallest;
        signed = fold(&hash, &address, node, leaf, height, signature, &mut at);
        index = tree;
    }
    assert_eq!(at, 6428);
    let mut address = tree_address(2, 0);
    address.key_pair_adrs.set(index);
    let counter: [u8; WOTS_COUNTER_BYTES] =
        signature[at..at + WOTS_COUNTER_BYTES].try_into().unwrap();
    let digit_hash = Blake2s256::new()
        .chain_update(WOTS_LABEL)
        .chain_update(pk_seed)
        .chain_update(address.compressed())
        .chain_update(signed)
        .chain_update(counter)
        .finalize();
    let digits = wots_digits(&digit_hash);
    assert_eq!(digit_hash[0] & 0x80, 0);
    assert_eq!(digits.iter().sum::<u32>(), WOTS_DIGIT_SUM);
    TopWots {
        message: signed,
        digits,
        counter,
        leaf: index,
        smallest_counters: smallest_counters
            && counter_is_smallest(&pk_seed, &address, &signed, counter),
    }
}

fn h_site(mut occurrence: u64) -> (u32, u32) {
    for height in 1..=7 {
        let count = 128 >> height;
        if occurrence < count {
            return (height, occurrence as u32);
        }
        occurrence -= count;
    }
    assert_eq!(occurrence, 0);
    (8, 0)
}

/// Reconstructs the layer-2 WOTS message from the ordinary signature prefix and public H fault
/// schedule. The returned Fill path already carries faults outside the selected branch.
pub(crate) fn middle_message_from_prefix(
    public_key: &[u8; 2 * N],
    message: &[u8],
    signature: &[u8],
    h_fault: Option<(u64, u8)>,
) -> ([u8; N], u32) {
    const MIDDLE_LAYER_END: usize = 6428;
    assert!(signature.len() >= MIDDLE_LAYER_END);
    let pk_seed: [u8; N] = public_key[..N].try_into().unwrap();
    let root: [u8; N] = public_key[N..].try_into().unwrap();
    let randomizer: [u8; N] = signature[..N].try_into().unwrap();
    let inner = Blake2b512::new()
        .chain_update(MESSAGE_LABEL)
        .chain_update(randomizer)
        .chain_update(pk_seed)
        .chain_update(root)
        .chain_update(message)
        .finalize();
    let digest = Blake2b512::new()
        .chain_update(DIGEST_LABEL)
        .chain_update(randomizer)
        .chain_update(pk_seed)
        .chain_update(inner)
        .chain_update([0; 4])
        .finalize();
    let fors_bits = FORS_TREES * FORS_HEIGHT as usize;
    let position = bits(&digest, fors_bits, TOTAL_HEIGHT as usize);
    let hash = TreeHash::new(&pk_seed);
    let tree_index = position >> HEIGHTS[0];
    let leaf_index = position & ((1 << HEIGHTS[0]) - 1);
    let fors_address = ForsTree::new(tree_index.into(), leaf_index);
    let mut roots: Array<Node, U18> = Array::default();
    let mut at = N;
    for (tree, root) in roots.iter_mut().enumerate() {
        let secret = take_node(signature, &mut at);
        let first = (tree as u32) << FORS_HEIGHT;
        let leaf = bits(&digest, tree * FORS_HEIGHT as usize, FORS_HEIGHT as usize);
        let global = first + leaf;
        let mut leaf_address = fors_address.clone();
        leaf_address.tree_height.set(0);
        leaf_address.tree_index.set(global);
        let mut node = hash.f(&leaf_address, &secret);
        let mut index = global;
        for level in 1..=FORS_HEIGHT {
            let sibling = take_node(signature, &mut at);
            let (left, right) = if index & 1 == 0 {
                (&node, &sibling)
            } else {
                (&sibling, &node)
            };
            index >>= 1;
            let mut parent = fors_address.clone();
            parent.tree_height.set(level);
            parent.tree_index.set(index);
            node = hash.h(&parent, left, right);
        }
        *root = node;
    }
    let mut signed = hash.t(
        &fors_address.fors_roots(),
        roots.map(|node| node.0).as_flattened(),
    );
    let mut index = position;
    for (layer, &height) in HEIGHTS.iter().enumerate().take(2) {
        let height = u32::from(height);
        let leaf = index & ((1 << height) - 1);
        let tree = index >> height;
        let mut address = tree_address(layer as u32, tree);
        address.key_pair_adrs.set(leaf);
        let (mut node, _) = wots_leaf(&hash, &pk_seed, &address, &signed, signature, &mut at);
        let fault_site = if layer == 1 {
            h_fault.map(|(occurrence, bit)| (h_site(occurrence), bit))
        } else {
            None
        };
        let mut path_index = leaf;
        for level in 1..=height {
            let sibling = take_node(signature, &mut at);
            let (left, right) = if path_index & 1 == 0 {
                (&node, &sibling)
            } else {
                (&sibling, &node)
            };
            path_index >>= 1;
            let mut parent = address.tree_adrs();
            parent.tree_height.set(level);
            parent.tree_index.set(path_index);
            node = hash.h(&parent, left, right);
            if fault_site.is_some_and(|(site, _)| site == (level, path_index)) {
                let bit = fault_site.unwrap().1;
                node.0[usize::from(bit / 8)] ^= 1 << (bit % 8);
            }
        }
        signed = node;
        index = tree;
    }
    assert_eq!(at, MIDDLE_LAYER_END);
    (signed.0, index)
}

/// Rebuilds the Regular layer-1 authentication path after a public T-leaf bit change. The host
/// obtains the 128 live leaves through LeafPage and retains the derived right sibling from the
/// honest path. No secret or faulted target computation enters this path.
pub(crate) fn regular_middle_path_with_public_t_fault(
    public_key: &[u8; 2 * N],
    position: u32,
    public_leaves: &[u8],
    honest_path: &[u8],
    fault_leaf: u32,
    bit: u8,
) -> [u8; 8 * N] {
    assert_eq!(public_leaves.len(), 128 * N);
    assert_eq!(honest_path.len(), 8 * N);
    assert!(fault_leaf < 128);
    let selected_leaf = (position >> HEIGHTS[0]) & 0xff;
    assert!(selected_leaf < 128);
    let tree = position >> (HEIGHTS[0] + HEIGHTS[1]);
    let pk_seed: [u8; N] = public_key[..N].try_into().unwrap();
    let hash = TreeHash::new(&pk_seed);
    let address = tree_address(1, tree);
    let mut level: Vec<Node> = public_leaves
        .chunks_exact(N)
        .map(|node| Node::try_from(node).unwrap())
        .collect();
    level[usize::try_from(fault_leaf).unwrap()].0[usize::from(bit / 8)] ^= 1 << (bit % 8);
    let mut selected = usize::try_from(selected_leaf).unwrap();
    let mut path = Vec::with_capacity(8 * N);
    for height in 0..7 {
        path.extend_from_slice(&level[selected ^ 1]);
        let mut parents = Vec::with_capacity(level.len() / 2);
        for (index, pair) in level.chunks_exact(2).enumerate() {
            let mut parent = address.tree_adrs();
            parent.tree_height.set(height + 1);
            parent.tree_index.set(index as u32);
            parents.push(hash.h(&parent, &pair[0], &pair[1]));
        }
        level = parents;
        selected >>= 1;
    }
    path.extend_from_slice(&honest_path[7 * N..]);
    path.try_into().unwrap()
}

/// Parses the top WOTS against a caller-supplied public message. This covers transcripts whose
/// lower signature is globally invalid but whose top WOTS is valid for the signer's internal root.
#[cfg(feature = "scheduled")]
pub(crate) fn top_wots_for_message(
    public_key: &[u8; 2 * N],
    leaf: u32,
    message: [u8; N],
    signature: &[u8],
) -> TopWots {
    let pk_seed: [u8; N] = public_key[..N].try_into().unwrap();
    let message: Node = Array(message);
    let mut address = tree_address(2, 0);
    address.key_pair_adrs.set(leaf);
    let counter: [u8; WOTS_COUNTER_BYTES] = signature
        [6428..6428 + WOTS_COUNTER_BYTES]
        .try_into()
        .unwrap();
    let digit_hash = Blake2s256::new()
        .chain_update(WOTS_LABEL)
        .chain_update(pk_seed)
        .chain_update(address.compressed())
        .chain_update(message)
        .chain_update(counter)
        .finalize();
    let digits = wots_digits(&digit_hash);
    assert_eq!(digit_hash[0] & 0x80, 0);
    assert_eq!(digits.iter().sum::<u32>(), WOTS_DIGIT_SUM);
    TopWots {
        message,
        digits,
        counter,
        leaf,
        smallest_counters: counter_is_smallest(&pk_seed, &address, &message, counter),
    }
}

/// Finds the smallest qualifying top-WOTS counter and its digit vector using public inputs only.
pub(crate) fn top_digits(
    public_key: &[u8; 2 * N],
    leaf: u32,
    message: [u8; N],
) -> ([u8; WOTS_COUNTER_BYTES], [u32; WOTS_CHAINS], u64) {
    let pk_seed: [u8; N] = public_key[..N].try_into().unwrap();
    let message: Node = Array(message);
    let mut address = tree_address(2, 0);
    address.key_pair_adrs.set(leaf);
    for counter in 0..=u32::MAX {
        let bytes = counter.to_be_bytes();
        let digest = Blake2s256::new()
            .chain_update(WOTS_LABEL)
            .chain_update(pk_seed)
            .chain_update(address.compressed())
            .chain_update(message)
            .chain_update(bytes)
            .finalize();
        let digits = wots_digits(&digest);
        if digest[0] & 0x80 == 0 && digits.iter().sum::<u32>() == WOTS_DIGIT_SUM {
            return (bytes, digits, u64::from(counter) + 1);
        }
    }
    unreachable!("the exhaustive top-WOTS counter search found no qualifying counter")
}

/// Returns the top-WOTS digits when the caller-supplied counter qualifies.
pub(crate) fn top_digits_for_counter(
    public_key: &[u8; 2 * N],
    leaf: u32,
    message: [u8; N],
    counter: [u8; WOTS_COUNTER_BYTES],
) -> Option<[u32; WOTS_CHAINS]> {
    let pk_seed: [u8; N] = public_key[..N].try_into().unwrap();
    let message: Node = Array(message);
    let mut address = tree_address(2, 0);
    address.key_pair_adrs.set(leaf);
    let digest = Blake2s256::new()
        .chain_update(WOTS_LABEL)
        .chain_update(pk_seed)
        .chain_update(address.compressed())
        .chain_update(message)
        .chain_update(counter)
        .finalize();
    let digits = wots_digits(&digest);
    (digest[0] & 0x80 == 0 && digits.iter().sum::<u32>() == WOTS_DIGIT_SUM)
        .then_some(digits)
}

/// Verifies only the top WOTS and its 16-node path against the public root.
#[cfg(feature = "scheduled")]
pub(crate) fn top_only_valid(
    public_key: &[u8; 2 * N],
    leaf: u32,
    message: [u8; N],
    signature: &[u8],
) -> bool {
    if signature.len() != zpq_blake2_160::SIGNATURE_BYTES {
        return false;
    }
    let pk_seed: [u8; N] = public_key[..N].try_into().unwrap();
    let root: Node = Array(public_key[N..].try_into().unwrap());
    let message: Node = Array(message);
    let hash = TreeHash::new(&pk_seed);
    let mut address = tree_address(2, 0);
    address.key_pair_adrs.set(leaf);
    let mut at = 6428;
    let counter: [u8; WOTS_COUNTER_BYTES] =
        signature[at..at + WOTS_COUNTER_BYTES].try_into().unwrap();
    at += WOTS_COUNTER_BYTES;
    let digest = Blake2s256::new()
        .chain_update(WOTS_LABEL)
        .chain_update(pk_seed)
        .chain_update(address.compressed())
        .chain_update(message)
        .chain_update(counter)
        .finalize();
    let digits = wots_digits(&digest);
    if digest[0] & 0x80 != 0 || digits.iter().sum::<u32>() != WOTS_DIGIT_SUM {
        return false;
    }
    let mut ends = [0; WOTS_CHAINS * N];
    for (chain, (end, digit)) in ends.chunks_exact_mut(N).zip(digits).enumerate() {
        let value = take_node(signature, &mut at);
        end.copy_from_slice(&hash.chain(&address, chain as u32, value, digit..WOTS_STEPS));
    }
    let node = hash.t(&address.pk_adrs(), &ends);
    fold(&hash, &address, node, leaf, 16, signature, &mut at) == root
        && at == signature.len()
}

pub(crate) fn advance_top_chain(
    pk_seed: &[u8; N],
    leaf: u32,
    chain: usize,
    value: [u8; N],
    from: u32,
    to: u32,
) -> [u8; N] {
    let hash = TreeHash::new(pk_seed);
    let mut address = tree_address(2, 0);
    address.key_pair_adrs.set(leaf);
    hash.chain(&address, chain as u32, Array(value), from..to).0
}

/// Positions selected by the fixture's cheap randomizer search, without computing signatures.
pub(crate) fn fixture_positions(limit: u32) -> Vec<u32> {
    let key = fixture_key();
    (0..limit)
        .map(|number| key.start(&crate::fixture::message(number)).unwrap().address)
        .collect()
}

/// The first 31 bytes of D, from `docs/spec.md` ("Message digest"): I = BLAKE2b-512(message
/// label || R || public key || M), then D = BLAKE2b-512(digest label || R || S || I || four
/// zero bytes).
fn digest_by_definition(randomizer: &[u8], public_key: &[u8], message: &[u8]) -> [u8; 31] {
    let first = Blake2b512::new()
        .chain_update(b"ZPQ-B2SB-160/FORS/v1")
        .chain_update(randomizer)
        .chain_update(public_key)
        .chain_update(message)
        .finalize();
    let digest = Blake2b512::new()
        .chain_update(b"ZPQ-B2SB-160/DGST/v1")
        .chain_update(randomizer)
        .chain_update(&public_key[..N])
        .chain_update(first)
        .chain_update([0u8; 4])
        .finalize();
    digest[..31].try_into().unwrap()
}

/// The longest message a Zcash spend signs: the 55-byte Regtest message.
const LONGEST_SPEND: usize = 55;

/// device-testing-2 (zips#45 device-1): for every message length from 0 to 55, the 52 and 55
/// bytes that Zcash signs among them, the app's randomizer search returns the reference signer's
/// randomizer and the digest that the specification defines. The lengths cross the BLAKE2b block
/// edges of the randomizer input (S, label and message: 40 + M) and of I (80 + M).
#[test]
fn device_testing_2_the_randomizer_search_matches_the_reference_for_every_length() {
    let key = fixture_key();
    let reference = reference(0);
    assert_eq!(key.public_key(), reference.public_key());
    for length in 0..=LONGEST_SPEND {
        let message: Vec<u8> = (0..length).map(|i| (7 * i + length) as u8).collect();
        let expected = reference.sign(&message);
        let (randomizer, digest, _) =
            find_randomizer(&key.sk_prf.0, &key.pk_seed.0, &key.root.0, &message).unwrap();
        assert_eq!(randomizer, expected[..N], "{length}-byte message");
        assert_eq!(
            digest,
            digest_by_definition(&randomizer, &key.public_key(), &message),
            "{length}-byte message"
        );
    }
}

/// device-testing-2, the device's entry point: `Key::start`, which the `0x25` handler calls,
/// takes every message length that a Zcash spend signs, up to 55 bytes.
///
/// Expected to fail on main: `Key::start` takes `&[u8; MESSAGE_BYTES]` with `MESSAGE_BYTES =
/// 36`, so no other length reaches the search. bonsai#28 changes the type to a slice.
#[test]
fn device_testing_2_the_device_starts_a_signature_of_every_spend_length() {
    let key = fixture_key();
    let refused: Vec<usize> = (0..=LONGEST_SPEND)
        .filter(|&length| {
            let message = vec![0x3c; length];
            // The handler can only pass a message of the type `Key::start` takes.
            match <&[u8; MESSAGE_BYTES]>::try_from(message.as_slice()) {
                Ok(message) => key.start(message).is_none(),
                Err(_) => true,
            }
        })
        .collect();
    assert!(
        refused.is_empty(),
        "device-testing-2: Key::start cannot sign messages of {refused:?} bytes \
         (MESSAGE_BYTES = {MESSAGE_BYTES})"
    );
}

// device-testing-18: the reference signer's parameter module, included the way
// `tests/cache_tag.rs` includes the app's tag module.
#[path = "../../../src/params.rs"]
#[allow(dead_code)]
mod reference_params;

/// device-testing-18: the app's published parameter block equals the reference signer's, byte
/// for byte. Both crates check their block against their own published copy at compile time;
/// this test ties the two copies together, so that a change to one fails here before any
/// emulator run.
#[test]
fn device_testing_18_the_parameter_block_equals_the_reference_signers() {
    assert_eq!(PARAMETER_BLOCK_BYTES, 182, "docs/spec.md: P is 182 bytes");
    assert_eq!(PUBLISHED_PARAMETER_BLOCK, &PARAMETER_BLOCK);
    assert_eq!(PARAMETER_BLOCK[..], reference_params::PARAMETER_BLOCK[..]);
    assert_eq!(KEY_LABEL, reference_params::KEY_LABEL);
}
