//! FORS: the few-time signature over the message digest.
use super::hash::{fold_path, Hashes, Kind, MessageDigest, Node, Position, Reader};
use super::params::{FORS_HEIGHT, FORS_TREES, N};

/// Recovers the FORS public key from the eighteen proofs in a signature.
pub(crate) fn public_key_from_signature(
    hashes: &Hashes,
    digest: &MessageDigest,
    signature: &mut Reader,
) -> Node {
    #[cfg(feature = "simd")]
    if crate::lanes::available() {
        return public_key_in_lanes(hashes, digest, signature);
    }
    let key = Position::new(0, digest.index);
    let mut roots = [[0; N]; FORS_TREES];
    for tree in 0..FORS_TREES {
        let index = first_leaf(tree) + digest.fors_leaves[tree];
        let leaf = hashes.f(key.fors_node(0, index), &signature.node());
        let path = signature.take(FORS_HEIGHT * N);
        roots[tree] = fold_path(hashes, leaf, index, path, |height, index| {
            key.fors_node(height, index)
        });
    }
    compress_roots(hashes, key, &roots)
}

/// [`public_key_from_signature`] with the eighteen trees in SIMD lanes: all leaves at once, then
/// each height of all paths at once, with the same hashes at the same addresses as
/// [`fold_path`]. Reads the signature in the same order and allocates nothing.
#[cfg(feature = "simd")]
pub(crate) fn public_key_in_lanes(
    hashes: &Hashes,
    digest: &MessageDigest,
    signature: &mut Reader,
) -> Node {
    use super::hash::{truncate, write_input};
    use super::params::FORS_PROOF_BYTES;
    let key = Position::new(0, digest.index);
    let mut inputs = [[0; 64]; FORS_TREES];
    let mut digests = [[0; 32]; FORS_TREES];
    let mut indices = [0; FORS_TREES];
    let proofs = signature.take(FORS_TREES * FORS_PROOF_BYTES);
    for tree in 0..FORS_TREES {
        indices[tree] = first_leaf(tree) + digest.fors_leaves[tree];
        let start = tree * FORS_PROOF_BYTES;
        let address = key.fors_node(0, indices[tree]);
        write_input(&mut inputs[tree], &address, &[&proofs[start..start + N]]);
    }
    hashes.f_many(&inputs, &mut digests);
    for (height, offset) in (1..).zip((N..FORS_PROOF_BYTES).step_by(N)) {
        for tree in 0..FORS_TREES {
            let node = &digests[tree][..N];
            let start = tree * FORS_PROOF_BYTES + offset;
            let sibling = &proofs[start..start + N];
            let pair = if indices[tree] & 1 == 0 {
                [node, sibling]
            } else {
                [sibling, node]
            };
            indices[tree] >>= 1;
            let input = &mut inputs[tree];
            write_input(input, &key.fors_node(height, indices[tree]), &pair);
        }
        hashes.h_many(&inputs, &mut digests);
    }
    let roots = core::array::from_fn(|tree| truncate(&digests[tree]));
    compress_roots(hashes, key, &roots)
}

/// Index of a tree's first leaf, counting leaves across all trees.
pub(crate) fn first_leaf(tree: usize) -> u32 {
    (tree as u32) << FORS_HEIGHT
}

pub(crate) fn compress_roots(hashes: &Hashes, key: Position, roots: &[Node; FORS_TREES]) -> Node {
    hashes.t(key.address(Kind::ForsRoots, [key.leaf, 0, 0]), roots)
}
