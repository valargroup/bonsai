//! Pre-deployment semantic-oracle cryptanalysis for the Custody profile.
//!
//! The exhaustive search reads secret-backed tree state. Separate public-disclosure controls
//! reconstruct the same middle tree and the selected fault roots from ordinary signatures. None
//! of these controls proves that a production adapter releases a faulted target prefix.
use super::*;
use crate::hash::{fold_path, Reader};
use crate::params::{FORS_PROOF_BYTES, WOTS_BYTES, WOTS_COUNTER_BYTES, WOTS_MAX_DIGIT};
use std::collections::HashMap;
use std::sync::{
    atomic::{AtomicU32, AtomicUsize, Ordering},
    Mutex,
};
use std::{
    borrow::ToOwned,
    eprintln, format, println,
    string::{String, ToString},
};

const SOURCE_SCHEDULES: usize = (255 + 256) * N * 8;
const FORS_END: usize = N + FORS_TREES * FORS_PROOF_BYTES;
const BOTTOM_WOTS_END: usize = FORS_END + WOTS_BYTES;
const BOTTOM_LAYER_END: usize = BOTTOM_WOTS_END + HEIGHTS[0] * N;
const MIDDLE_WOTS_END: usize = BOTTOM_LAYER_END + WOTS_BYTES;
const MIDDLE_LAYER_END: usize = MIDDLE_WOTS_END + HEIGHTS[1] * N;
const TOP_WOTS_END: usize = MIDDLE_LAYER_END + WOTS_BYTES;

#[derive(Clone, Copy, Debug)]
struct Candidate {
    iteration: u32,
    position: u32,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum SemanticFault {
    H { height: u32, index: u32, bit: u8 },
    T { leaf: u32, bit: u8 },
}

#[derive(Clone)]
struct Source {
    fault: SemanticFault,
    root: Node,
    counter: [u8; WOTS_COUNTER_BYTES],
    digits: wots::Digits,
    counter_probes: u64,
}

#[derive(Clone, Copy)]
struct LogicalSchedule {
    fault: SemanticFault,
    root: usize,
}

fn fixture_seed(role: u8, iteration: u32) -> Node {
    let counter = iteration.to_le_bytes();
    core::array::from_fn(|i| (role ^ 0xc0) ^ counter[i % 4] ^ (i as u8).wrapping_mul(29))
}

fn fixture_secret(iteration: u32) -> [u8; 2 * N] {
    let mut secret = [0; 2 * N];
    secret[..N].copy_from_slice(&fixture_seed(5, iteration));
    secret[N..].copy_from_slice(&fixture_seed(6, iteration));
    secret
}

fn fixture_message(iteration: u32) -> [u8; 36] {
    let mut message = [0; 36];
    message[..32].copy_from_slice(b"ZPQ-B2SB-160 fixture message no.");
    message[32..].copy_from_slice(&iteration.to_be_bytes());
    message
}

fn first_four_at_one_top(key: &SigningKey) -> ([Candidate; 4], u32) {
    let mut buckets: Vec<Vec<Candidate>> = vec![Vec::new(); 1 << HEIGHTS[TOP_LAYER]];
    for iteration in 0..=u32::MAX {
        let (_, digest, _) = key.randomizer(&fixture_message(iteration));
        let top = digest.index >> (HEIGHTS[0] + HEIGHTS[1]);
        let bucket = &mut buckets[usize::try_from(top).unwrap()];
        bucket.push(Candidate {
            iteration,
            position: digest.index,
        });
        if bucket.len() == 4 {
            return (bucket.clone().try_into().unwrap(), iteration + 1);
        }
    }
    unreachable!("the fixture message counter exhausted")
}

fn fault_location(fault: SemanticFault) -> (usize, usize, u8) {
    match fault {
        SemanticFault::H { height, index, bit } => (
            usize::try_from(height).unwrap(),
            usize::try_from(index).unwrap(),
            bit,
        ),
        SemanticFault::T { leaf, bit } => (0, usize::try_from(leaf).unwrap(), bit),
    }
}

fn flip(node: &mut Node, bit: u8) {
    node[usize::from(bit / 8)] ^= 1 << (bit % 8);
}

fn root_with_fault(hashes: &Hashes, key: Position, levels: &Levels, fault: SemanticFault) -> Node {
    let (mut height, mut index, bit) = fault_location(fault);
    let mut node = levels[height][index];
    flip(&mut node, bit);
    while height + 1 < levels.len() {
        let sibling = levels[height][index ^ 1];
        let (left, right) = if index & 1 == 0 {
            (&node, &sibling)
        } else {
            (&sibling, &node)
        };
        index >>= 1;
        height += 1;
        node = hashes.h(key.tree_node(height as u32, index as u32), left, right);
    }
    node
}

fn levels_with_fault(
    hashes: &Hashes,
    key: Position,
    levels: &Levels,
    fault: SemanticFault,
) -> Levels {
    let (mut height, mut index, bit) = fault_location(fault);
    let mut changed = levels.clone();
    flip(&mut changed[height][index], bit);
    while height + 1 < changed.len() {
        let pair = [changed[height][index & !1], changed[height][index | 1]];
        index >>= 1;
        height += 1;
        changed[height][index] = hashes.h(
            key.tree_node(height as u32, index as u32),
            &pair[0],
            &pair[1],
        );
    }
    changed
}

fn verifier_compatible(fault: SemanticFault, selected_leaf: u32) -> bool {
    match fault {
        SemanticFault::T { leaf, .. } => leaf != selected_leaf,
        SemanticFault::H { height, index, .. } => index != selected_leaf >> height,
    }
}

fn top_digits(
    hashes: &Hashes,
    key: Position,
    message: &Node,
) -> ([u8; WOTS_COUNTER_BYTES], wots::Digits, u64) {
    let search = wots::DigitSearch::new(&hashes.pk_seed, key, message);
    for counter in 0..=u32::MAX {
        let counter_bytes = counter.to_be_bytes();
        let (clear, sum, words) = search.try_counter(&counter_bytes);
        if clear && sum == WOTS_DIGIT_SUM {
            return (
                counter_bytes,
                wots::digits_from_words(&words),
                u64::from(counter) + 1,
            );
        }
    }
    unreachable!("the top-WOTS counter exhausted")
}

fn semantic_fault_json(fault: SemanticFault) -> String {
    match fault {
        SemanticFault::H { height, index, bit } => {
            format!("{{\"kind\":\"H\",\"height\":{height},\"index\":{index},\"bit\":{bit}}}")
        }
        SemanticFault::T { leaf, bit } => {
            format!("{{\"kind\":\"T\",\"leaf\":{leaf},\"bit\":{bit}}}")
        }
    }
}

struct TwoSourceIndex {
    coverers: Vec<[Vec<u64>; 8]>,
    pool: Vec<wots::Digits>,
    word_count: usize,
}

impl TwoSourceIndex {
    fn new(pool: Vec<wots::Digits>) -> Self {
        let word_count = pool.len().div_ceil(64);
        let mut coverers: Vec<[Vec<u64>; 8]> = (0..WOTS_CHAINS)
            .map(|_| core::array::from_fn(|_| vec![0; word_count]))
            .collect();
        for (source, digits) in pool.iter().enumerate() {
            for chain in 0..WOTS_CHAINS {
                for threshold in digits[chain]..=WOTS_MAX_DIGIT {
                    coverers[chain][threshold as usize][source / 64] |= 1 << (source % 64);
                }
            }
        }
        Self {
            coverers,
            pool,
            word_count,
        }
    }

    fn minimum_at_most_two_excluding(
        &self,
        target: &wots::Digits,
        excluded: usize,
    ) -> Option<Vec<usize>> {
        let mut one = source_bits(self.pool.len(), self.word_count);
        clear_source(&mut one, excluded);
        for (chain, &digit) in target.iter().enumerate() {
            let allowed = &self.coverers[chain][digit as usize];
            for word in 0..self.word_count {
                one[word] &= allowed[word];
            }
        }
        if let Some(source) = first_source(&one) {
            return Some(vec![source]);
        }

        let rarest = (0..WOTS_CHAINS)
            .min_by_key(|&chain| {
                self.coverers[chain][target[chain] as usize]
                    .iter()
                    .map(|word| word.count_ones())
                    .sum::<u32>()
            })
            .unwrap();
        let mut left_candidates = self.coverers[rarest][target[rarest] as usize].clone();
        clear_source(&mut left_candidates, excluded);
        while let Some(left) = take_first_source(&mut left_candidates) {
            let mut partners = source_bits(self.pool.len(), self.word_count);
            clear_source(&mut partners, excluded);
            clear_source(&mut partners, left);
            for (chain, &digit) in target.iter().enumerate() {
                if self.pool[left][chain] <= digit {
                    continue;
                }
                let allowed = &self.coverers[chain][digit as usize];
                for word in 0..self.word_count {
                    partners[word] &= allowed[word];
                }
            }
            if let Some(right) = first_source(&partners) {
                let mut pair = vec![left, right];
                pair.sort_unstable();
                return Some(pair);
            }
        }
        None
    }
}

fn source_bits(source_count: usize, word_count: usize) -> Vec<u64> {
    let mut words = vec![0u64; word_count];
    for source in 0..source_count {
        words[source / 64] |= 1 << (source % 64);
    }
    words
}

fn clear_source(words: &mut [u64], source: usize) {
    words[source / 64] &= !(1 << (source % 64));
}

fn first_source(words: &[u64]) -> Option<usize> {
    words
        .iter()
        .enumerate()
        .find_map(|(word, &bits)| (bits != 0).then(|| word * 64 + bits.trailing_zeros() as usize))
}

fn take_first_source(words: &mut [u64]) -> Option<usize> {
    let source = first_source(words)?;
    words[source / 64] &= words[source / 64] - 1;
    Some(source)
}

fn update_pool(
    signature: &[u8],
    digits: &wots::Digits,
    minimum: &mut wots::Digits,
    values: &mut [Node; WOTS_CHAINS],
) {
    for chain in 0..WOTS_CHAINS {
        if digits[chain] < minimum[chain] {
            minimum[chain] = digits[chain];
            values[chain].copy_from_slice(
                &signature[WOTS_COUNTER_BYTES + chain * N..WOTS_COUNTER_BYTES + (chain + 1) * N],
            );
        }
    }
}

fn semantic_source_signature(key: &SigningKey, top: Position, source: &Source) -> Vec<u8> {
    let mut signature = Vec::with_capacity(WOTS_BYTES);
    key.wots_sign(
        top,
        &source.root,
        |clear, sum| honest_counter(TOP_LAYER, clear, sum),
        &mut signature,
        &mut Stopwatch::off(),
    );
    assert_eq!(signature.len(), WOTS_BYTES);
    assert_eq!(&signature[..WOTS_COUNTER_BYTES], &source.counter);
    signature
}

fn first_public_path_candidates(key: &SigningKey, top_leaf: u32) -> (Candidate, Candidate, u32) {
    let mut target = None;
    let mut sources = None;
    for iteration in 0..=u32::MAX {
        let (_, digest, _) = key.randomizer(&fixture_message(iteration));
        if digest.index >> (HEIGHTS[0] + HEIGHTS[1]) != top_leaf {
            continue;
        }
        let middle_leaf = (digest.index >> HEIGHTS[0]) & 0xff;
        if target.is_none() && (164..=165).contains(&middle_leaf) {
            target = Some(Candidate {
                iteration,
                position: digest.index,
            });
        }
        if sources.is_none() && (224..=255).contains(&middle_leaf) {
            sources = Some(Candidate {
                iteration,
                position: digest.index,
            });
        }
        if let (Some(target), Some(sources)) = (target, sources) {
            return (target, sources, iteration + 1);
        }
    }
    unreachable!("the fixture message counter exhausted")
}

fn disclosed_middle_path(
    key: &SigningKey,
    message: &[u8],
    signature: &[u8],
) -> (Position, Node, [Node; HEIGHTS[1]]) {
    let mut signature = Reader(signature);
    let randomizer = signature.node();
    let digest = message_digest(&randomizer, &key.public_key, message);
    let mut signed = fors::public_key_from_signature(&key.hashes, &digest, &mut signature);
    let mut index = digest.index;
    for (layer, &height) in HEIGHTS.iter().enumerate().take(2) {
        let position = Position::new(layer, index);
        let leaf = wots::public_key_from_signature(&key.hashes, position, &signed, &mut signature)
            .unwrap();
        let path_bytes = signature.take(height * N);
        if layer == 1 {
            let path = core::array::from_fn(|height| {
                path_bytes[height * N..(height + 1) * N].try_into().unwrap()
            });
            return (position, leaf, path);
        }
        signed = fold_path(
            &key.hashes,
            leaf,
            position.leaf,
            path_bytes,
            |height, node| position.tree_node(height, node),
        );
        index = position.tree;
    }
    unreachable!("the middle layer is in the loop")
}

fn h_fault_root_from_disclosed_path(
    hashes: &Hashes,
    position: Position,
    leaf: Node,
    path: &[Node; HEIGHTS[1]],
    height: u32,
    fault_index: u32,
    bit: u8,
) -> Node {
    let height = usize::try_from(height).unwrap();
    assert!(height < HEIGHTS[1]);
    let mut selected = leaf;
    let mut selected_index = position.leaf;
    for (level, sibling) in path.iter().enumerate().take(height) {
        let (left, right) = if selected_index & 1 == 0 {
            (&selected, sibling)
        } else {
            (sibling, &selected)
        };
        selected_index >>= 1;
        selected = hashes.h(
            position.tree_node((level + 1) as u32, selected_index),
            left,
            right,
        );
    }
    assert_eq!(selected_index ^ 1, fault_index);
    let mut faulted = path[height];
    flip(&mut faulted, bit);
    let (left, right) = if selected_index & 1 == 0 {
        (&selected, &faulted)
    } else {
        (&faulted, &selected)
    };
    selected_index >>= 1;
    let mut node = hashes.h(
        position.tree_node((height + 1) as u32, selected_index),
        left,
        right,
    );
    for (level, sibling) in path.iter().enumerate().skip(height + 1) {
        let (left, right) = if selected_index & 1 == 0 {
            (&node, sibling)
        } else {
            (sibling, &node)
        };
        selected_index >>= 1;
        node = hashes.h(
            position.tree_node((level + 1) as u32, selected_index),
            left,
            right,
        );
    }
    node
}

/// Shows that ordinary complete Custody signatures can disclose the three semantic H nodes used
/// by the frozen two-source composition. This does not expose a partial target signature.
#[test]
fn scheduled_custody_complete_signatures_expose_selected_semantic_nodes() {
    let secret = fixture_secret(0);
    let pk_seed = fixture_seed(7, 0);
    let key = SigningKey::from_seed(KeyMode::Custody, secret, pk_seed);
    let (candidates, _) = first_four_at_one_top(&key);
    let top_leaf = candidates[0].position >> (HEIGHTS[0] + HEIGHTS[1]);
    let (target_path_candidate, source_path_candidate, screening_start_calls) =
        first_public_path_candidates(&key, top_leaf);
    assert_eq!(top_leaf, 18_475);
    assert_eq!(screening_start_calls, 1_270_671);
    assert_eq!(target_path_candidate.iteration, 471_449);
    assert_eq!(source_path_candidate.iteration, 1_270_670);

    let target_message = fixture_message(target_path_candidate.iteration);
    let target_signature = key.sign(&target_message);
    let (target_position, target_leaf, target_path) =
        disclosed_middle_path(&key, &target_message, &target_signature);
    let source_message = fixture_message(source_path_candidate.iteration);
    let source_signature = key.sign(&source_message);
    let (source_position, source_leaf, source_path) =
        disclosed_middle_path(&key, &source_message, &source_signature);

    assert_eq!(target_position.tree, top_leaf);
    assert_eq!(source_position.tree, top_leaf);
    assert_eq!(target_position.leaf, 165);
    assert_eq!(source_position.leaf, 229);
    assert!((164..=165).contains(&target_position.leaf));
    assert!((224..=255).contains(&source_position.leaf));
    let middle = Position::new(1, target_path_candidate.position >> HEIGHTS[0]);
    let (levels, _) = key.tree(middle, 1, &mut Stopwatch::off());
    let target_fault = SemanticFault::H {
        height: 1,
        index: 83,
        bit: 102,
    };
    let source_fault_1 = SemanticFault::H {
        height: 5,
        index: 6,
        bit: 5,
    };
    let source_fault_2 = SemanticFault::H {
        height: 7,
        index: 0,
        bit: 92,
    };
    let target_root = h_fault_root_from_disclosed_path(
        &key.hashes,
        target_position,
        target_leaf,
        &target_path,
        1,
        83,
        102,
    );
    let source_root_1 = h_fault_root_from_disclosed_path(
        &key.hashes,
        source_position,
        source_leaf,
        &source_path,
        5,
        6,
        5,
    );
    let source_root_2 = h_fault_root_from_disclosed_path(
        &key.hashes,
        source_position,
        source_leaf,
        &source_path,
        7,
        0,
        92,
    );
    assert_eq!(
        target_root,
        root_with_fault(&key.hashes, middle, &levels, target_fault)
    );
    assert_eq!(
        source_root_1,
        root_with_fault(&key.hashes, middle, &levels, source_fault_1)
    );
    assert_eq!(
        source_root_2,
        root_with_fault(&key.hashes, middle, &levels, source_fault_2)
    );

    let top = Position::new(2, top_leaf);
    let (_, target_digits, _) = top_digits(&key.hashes, top, &target_root);
    let (_, source_digits_1, _) = top_digits(&key.hashes, top, &source_root_1);
    let (_, source_digits_2, _) = top_digits(&key.hashes, top, &source_root_2);
    assert!((0..WOTS_CHAINS)
        .all(|chain| source_digits_1[chain].min(source_digits_2[chain]) <= target_digits[chain]));
    assert!((0..WOTS_CHAINS).any(|chain| source_digits_1[chain] > target_digits[chain]));
    assert!((0..WOTS_CHAINS).any(|chain| source_digits_2[chain] > target_digits[chain]));

    println!(
        "CUSTODY_PUBLIC_PATH_RESULT={{\"top_leaf\":{top_leaf},\"screening_start_calls\":{screening_start_calls},\"target_iteration\":{},\"target_middle_leaf\":{},\"source_iteration\":{},\"source_middle_leaf\":{},\"complete_signatures\":2,\"disclosed_selected_semantic_nodes\":3,\"fault_roots_match_private_oracle\":true,\"two_source_digits_cover_target\":true,\"partial_target_bytes_exposed\":false}}",
        target_path_candidate.iteration,
        target_position.leaf,
        source_path_candidate.iteration,
        source_position.leaf,
    );
}

/// Reconstructs a complete Custody middle tree from ordinary complete signatures. The position
/// screening uses the private fixture oracle to model a Start selector; every probe must be
/// charged by a production adapter.
#[test]
fn scheduled_custody_complete_signatures_reconstruct_middle_tree() {
    let secret = fixture_secret(0);
    let pk_seed = fixture_seed(7, 0);
    let key = SigningKey::from_seed(KeyMode::Custody, secret, pk_seed);
    let (candidates, _) = first_four_at_one_top(&key);
    let top_leaf = candidates[0].position >> (HEIGHTS[0] + HEIGHTS[1]);
    let mut pair_candidates = [None; 1 << (HEIGHTS[1] - 1)];
    let mut remaining = pair_candidates.len();
    let mut matching_top_attempts = 0u32;
    let mut screening_start_calls = 0u32;
    for iteration in 0..=u32::MAX {
        screening_start_calls = iteration + 1;
        let (_, digest, _) = key.randomizer(&fixture_message(iteration));
        if digest.index >> (HEIGHTS[0] + HEIGHTS[1]) != top_leaf {
            continue;
        }
        matching_top_attempts += 1;
        let middle_leaf = (digest.index >> HEIGHTS[0]) & 0xff;
        let pair = usize::try_from(middle_leaf >> 1).unwrap();
        if pair_candidates[pair].is_none() {
            pair_candidates[pair] = Some(Candidate {
                iteration,
                position: digest.index,
            });
            remaining -= 1;
            if remaining == 0 {
                break;
            }
        }
    }
    assert_eq!(remaining, 0);
    assert_eq!(top_leaf, 18_475);
    assert_eq!(screening_start_calls, 53_491_150);
    assert_eq!(matching_top_attempts, 846);

    let middle = Position::new(1, top_leaf << HEIGHTS[1]);
    let mut leaves = vec![[0; N]; 1 << HEIGHTS[1]];
    let mut suffix = None::<Vec<u8>>;
    let mut disclosed = Vec::with_capacity(pair_candidates.len());
    for candidate in pair_candidates.into_iter().flatten() {
        let message = fixture_message(candidate.iteration);
        let signature = key.sign(&message);
        let (position, leaf, path) = disclosed_middle_path(&key, &message, &signature);
        assert_eq!(position.tree, top_leaf);
        let selected = usize::try_from(position.leaf).unwrap();
        leaves[selected] = leaf;
        leaves[selected ^ 1] = path[0];
        let candidate_suffix = &signature[MIDDLE_LAYER_END..];
        if let Some(expected) = &suffix {
            assert_eq!(candidate_suffix, expected);
        } else {
            suffix = Some(candidate_suffix.to_vec());
        }
        disclosed.push((position.leaf, path));
    }
    let public_levels = merkle_levels(&key.hashes, leaves, |height, index| {
        middle.tree_node(height, index)
    });
    let (private_levels, _) = key.tree(middle, 1, &mut Stopwatch::off());
    assert_eq!(public_levels, private_levels);
    for (leaf, path) in disclosed {
        assert!(path.iter().eq(sibling_path(&public_levels, leaf)));
    }

    println!(
        "CUSTODY_PUBLIC_TREE_RESULT={{\"top_leaf\":{top_leaf},\"middle_leaf_pair_classes\":{},\"public_middle_leaf_bytes\":{},\"top_selector_start_calls\":{screening_start_calls},\"position_revealing_prefix_attempts\":{matching_top_attempts},\"complete_acquisition_signatures\":{},\"complete_signatures_if_position_hidden_until_completion\":{screening_start_calls},\"identical_honest_top_suffixes\":true,\"public_tree_matches_private_tree\":true,\"dedicated_leaf_export_required\":false}}",
        1 << (HEIGHTS[1] - 1),
        (1 << HEIGHTS[1]) * N,
        1 << (HEIGHTS[1] - 1),
    );
}

/// Exhaustive semantic-oracle search. Run with:
///
/// `RUSTFLAGS="--cfg bonsai_scheduled" cargo test --release scheduled_custody_complete_semantic_source_universe -- --nocapture`
#[test]
fn scheduled_custody_complete_semantic_source_universe() {
    let secret = fixture_secret(0);
    let pk_seed = fixture_seed(7, 0);
    let key = SigningKey::from_seed(KeyMode::Custody, secret, pk_seed);
    let public_key = key.public_key();
    let (candidates, position_screening_start_calls) = first_four_at_one_top(&key);
    let [public_base, source_candidate_1, source_candidate_2, target_candidate] = candidates;
    let top_leaf = target_candidate.position >> (HEIGHTS[0] + HEIGHTS[1]);
    assert_eq!(position_screening_start_calls, 11_371);
    assert_eq!(top_leaf, 18_475);
    assert_eq!(public_base.iteration, 1_578);
    assert_eq!(source_candidate_1.iteration, 4_585);
    assert_eq!(source_candidate_2.iteration, 5_255);
    assert_eq!(target_candidate.iteration, 11_370);
    assert!(candidates
        .iter()
        .all(|candidate| candidate.position >> (HEIGHTS[0] + HEIGHTS[1]) == top_leaf));
    let middle = Position::new(1, target_candidate.position >> HEIGHTS[0]);
    let (levels, _) = key.tree(middle, 1, &mut Stopwatch::off());
    assert_eq!(levels.len(), HEIGHTS[1] + 1);
    assert_eq!(levels[0].len(), 1 << HEIGHTS[1]);
    let top = Position::new(2, top_leaf);

    let mut sources = Vec::with_capacity(SOURCE_SCHEDULES);
    let mut logical = Vec::with_capacity(SOURCE_SCHEDULES);
    let mut by_root = HashMap::<Node, usize>::with_capacity(SOURCE_SCHEDULES);
    let mut duplicate_source_roots = 0u32;
    let mut source_counter_probes = 0u64;
    let mut add = |fault: SemanticFault| {
        let root = root_with_fault(&key.hashes, middle, &levels, fault);
        let root_index = if let Some(&index) = by_root.get(&root) {
            duplicate_source_roots += 1;
            index
        } else {
            let (counter, digits, probes) = top_digits(&key.hashes, top, &root);
            source_counter_probes += probes;
            let index = sources.len();
            by_root.insert(root, index);
            sources.push(Source {
                fault,
                root,
                counter,
                digits,
                counter_probes: probes,
            });
            index
        };
        logical.push(LogicalSchedule {
            fault,
            root: root_index,
        });
    };
    for height in 1..=HEIGHTS[1] as u32 {
        for index in 0..1u32 << (HEIGHTS[1] as u32 - height) {
            for bit in 0..(N * 8) as u8 {
                add(SemanticFault::H { height, index, bit });
            }
        }
        eprintln!("derived all Custody H roots at height {height}");
    }
    for leaf in 0..1u32 << HEIGHTS[1] {
        for bit in 0..(N * 8) as u8 {
            add(SemanticFault::T { leaf, bit });
        }
    }
    eprintln!("derived all Custody T roots");
    assert_eq!(logical.len(), SOURCE_SCHEDULES);
    assert_eq!(
        sources.len() + duplicate_source_roots as usize,
        SOURCE_SCHEDULES
    );
    assert_eq!(sources.len(), 81_760);
    assert_eq!(duplicate_source_roots, 0);
    assert_eq!(source_counter_probes, 340_367_914);

    let index = TwoSourceIndex::new(sources.iter().map(|source| source.digits).collect());
    let selected_middle_leaf = middle.leaf;
    let next = AtomicUsize::new(0);
    let compatible = AtomicU32::new(0);
    let matches = Mutex::new(Vec::<(usize, Vec<usize>)>::new());
    let thread_count = std::thread::available_parallelism()
        .map(usize::from)
        .unwrap_or(1)
        .min(24);
    std::thread::scope(|scope| {
        for _ in 0..thread_count {
            scope.spawn(|| loop {
                let logical_index = next.fetch_add(1, Ordering::Relaxed);
                if logical_index >= logical.len() {
                    break;
                }
                let target = logical[logical_index];
                if !verifier_compatible(target.fault, selected_middle_leaf) {
                    continue;
                }
                compatible.fetch_add(1, Ordering::Relaxed);
                let target_source = &sources[target.root];
                if let Some(selected) =
                    index.minimum_at_most_two_excluding(&target_source.digits, target.root)
                {
                    matches.lock().unwrap().push((logical_index, selected));
                }
            });
        }
    });
    let mut matches = matches.into_inner().unwrap();
    matches.sort_by_key(|(logical_index, selected)| (selected.len(), *logical_index));
    let one_source_targets = matches
        .iter()
        .filter(|(_, selected)| selected.len() == 1)
        .count();
    let two_source_targets = matches
        .iter()
        .filter(|(_, selected)| selected.len() == 2)
        .count();
    let selected_result = matches.first();
    assert_eq!(compatible.load(Ordering::Relaxed), 80_320);
    assert_eq!(one_source_targets, 0);
    assert_eq!(two_source_targets, 14);
    let &(selected_logical_target, ref selected_source_indices) =
        selected_result.expect("the frozen Custody fixture must have a two-source target");
    assert_eq!(selected_source_indices.len(), 2);
    assert_eq!(
        logical[selected_logical_target].fault,
        SemanticFault::H {
            height: 1,
            index: 83,
            bit: 102,
        }
    );
    assert_eq!(
        sources[selected_source_indices[0]].fault,
        SemanticFault::H {
            height: 5,
            index: 6,
            bit: 5,
        }
    );
    assert_eq!(
        sources[selected_source_indices[1]].fault,
        SemanticFault::H {
            height: 7,
            index: 0,
            bit: 92,
        }
    );

    let mut minimum_source_transcripts = None;
    let mut composition_faulted_operations = None;
    let mut selected_labels = Vec::new();
    let mut selected_counter_probes = 0u64;
    let mut forgery_verified = false;
    let mut selected_target = "null".to_owned();
    if let Some(&(logical_target, ref selected)) = selected_result {
        let target_schedule = logical[logical_target];
        let target_source = &sources[target_schedule.root];
        minimum_source_transcripts = Some(selected.len());
        composition_faulted_operations = Some(selected.len() + 1);
        selected_target = semantic_fault_json(target_schedule.fault);
        let mut minimum = [u32::MAX; WOTS_CHAINS];
        let mut values = [[0; N]; WOTS_CHAINS];
        for (&source_index, candidate) in selected
            .iter()
            .zip([source_candidate_1, source_candidate_2])
        {
            let source = &sources[source_index];
            assert_ne!(source.root, target_source.root);
            assert_eq!(
                root_with_fault(&key.hashes, middle, &levels, source.fault),
                source.root
            );
            let signature = semantic_source_signature(&key, top, source);
            update_pool(&signature, &source.digits, &mut minimum, &mut values);
            selected_counter_probes += source.counter_probes;
            selected_labels.push(format!(
                "{{\"fault\":{},\"iteration\":{}}}",
                semantic_fault_json(source.fault),
                candidate.iteration
            ));
        }
        assert!((0..WOTS_CHAINS).all(|chain| minimum[chain] <= target_source.digits[chain]));
        if selected.len() == 2 {
            for removed in 0..2 {
                assert!((0..WOTS_CHAINS).any(|chain| {
                    sources[selected[1 - removed]].digits[chain] > target_source.digits[chain]
                }));
            }
        }

        let target_message = fixture_message(target_candidate.iteration);
        let honest_target = key.sign(&target_message);
        let changed = levels_with_fault(&key.hashes, middle, &levels, target_schedule.fault);
        assert_eq!(*root(&changed), target_source.root);
        let mut target_prefix = honest_target;
        let target_path: Vec<u8> = sibling_path(&changed, middle.leaf)
            .flat_map(|node| node.iter().copied())
            .collect();
        target_prefix[MIDDLE_WOTS_END..MIDDLE_LAYER_END].copy_from_slice(&target_path);

        let bottom = Position::new(0, target_candidate.position);
        let (bottom_levels, _) = key.tree(bottom, 1, &mut Stopwatch::off());
        let mut middle_signature = Reader(&target_prefix[BOTTOM_LAYER_END..MIDDLE_WOTS_END]);
        let middle_leaf = wots::public_key_from_signature(
            &key.hashes,
            middle,
            root(&bottom_levels),
            &mut middle_signature,
        )
        .unwrap();
        let verifier_root = fold_path(
            &key.hashes,
            middle_leaf,
            middle.leaf,
            &target_prefix[MIDDLE_WOTS_END..MIDDLE_LAYER_END],
            |height, node| middle.tree_node(height, node),
        );
        assert_eq!(verifier_root, target_source.root);

        let mut forged = target_prefix;
        forged[MIDDLE_LAYER_END..MIDDLE_LAYER_END + WOTS_COUNTER_BYTES]
            .copy_from_slice(&target_source.counter);
        let mut at = MIDDLE_LAYER_END + WOTS_COUNTER_BYTES;
        for chain in 0..WOTS_CHAINS {
            let value = wots::chain(
                &key.hashes,
                top,
                chain,
                values[chain],
                minimum[chain],
                target_source.digits[chain],
            );
            forged[at..at + N].copy_from_slice(&value);
            at += N;
        }
        assert_eq!(at, TOP_WOTS_END);
        forged[TOP_WOTS_END..].copy_from_slice(&honest_target[TOP_WOTS_END..]);
        assert_ne!(forged, honest_target);
        assert!(crate::verify(&public_key, &target_message, &forged));
        forgery_verified = true;
    }
    assert_eq!(minimum_source_transcripts, Some(2));
    assert_eq!(composition_faulted_operations, Some(3));
    assert_eq!(selected_counter_probes, 4_521);
    assert!(forgery_verified);

    let minimum =
        minimum_source_transcripts.map_or_else(|| "null".to_owned(), |value| value.to_string());
    let composition =
        composition_faulted_operations.map_or_else(|| "null".to_owned(), |value| value.to_string());
    println!(
        "CUSTODY_SEMANTIC_RESULT={{\"profile\":\"custody\",\"semantic_oracle_only\":true,\"public_source_schedules\":{SOURCE_SCHEDULES},\"distinct_source_roots\":{},\"duplicate_source_roots\":{},\"public_middle_leaf_bytes\":{},\"public_source_top_wots_bytes\":0,\"position_screening_start_calls\":{},\"top_leaf\":{},\"public_base_iteration\":{},\"source_iterations\":[{},{}],\"target_iteration\":{},\"verifier_compatible_targets\":{},\"one_source_targets\":{},\"two_source_targets\":{},\"selected_target\":{},\"minimum_source_transcripts\":{},\"selected_sources\":[{}],\"source_counter_probes\":{},\"selected_counter_probes\":{},\"selected_replay_fault_attempts\":{},\"target_fault_attempts\":{},\"composition_faulted_operations\":{},\"forgery_verified\":{},\"adapter_public_leaf_export_used\":false}}",
        sources.len(),
        duplicate_source_roots,
        (1 << HEIGHTS[1]) * N,
        position_screening_start_calls,
        top_leaf,
        public_base.iteration,
        source_candidate_1.iteration,
        source_candidate_2.iteration,
        target_candidate.iteration,
        compatible.load(Ordering::Relaxed),
        one_source_targets,
        two_source_targets,
        selected_target,
        minimum,
        selected_labels.join(","),
        source_counter_probes,
        selected_counter_probes,
        minimum_source_transcripts.unwrap_or(0),
        usize::from(minimum_source_transcripts.is_some()),
        composition,
        forgery_verified,
    );
}
