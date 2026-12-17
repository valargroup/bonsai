//! FORS: the few-time signature over the message digest.
use crate::hash::{fold_path, Hashes, Kind, MessageDigest, Node, Position, Reader};
use crate::params::{FORS_HEIGHT, FORS_TREES, N};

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
    public_key_tree_by_tree(hashes, digest, signature)
}

/// [`public_key_from_signature`], one tree after another.
pub(crate) fn public_key_tree_by_tree(
    hashes: &Hashes,
    digest: &MessageDigest,
    signature: &mut Reader,
) -> Node {
    let key = Position::new(0, digest.index);
    let mut roots = [[0; N]; FORS_TREES];
    for (tree, root) in roots.iter_mut().enumerate() {
        let index = first_leaf(tree) + digest.fors_leaves[tree];
        let leaf = hashes.f(key.fors_node(0, index), &signature.node());
        let path = signature.take(FORS_HEIGHT * N);
        *root = fold_path(hashes, leaf, index, path, |height, index| {
            key.fors_node(height, index)
        });
    }
    compress_roots(hashes, key, &roots)
}

/// [`public_key_tree_by_tree`] with the eighteen trees in SIMD lanes: all leaves at once, then
/// each height of all paths at once, with the same hashes at the same addresses as
/// [`fold_path`]. Reads the signature in the same order and allocates nothing.
#[cfg(feature = "simd")]
pub(crate) fn public_key_in_lanes(
    hashes: &Hashes,
    digest: &MessageDigest,
    signature: &mut Reader,
) -> Node {
    use crate::hash::{truncate, write_input};
    let key = Position::new(0, digest.index);
    let mut inputs = [[0; 64]; FORS_TREES];
    let mut digests = [[0; 32]; FORS_TREES];
    let mut indices = [0; FORS_TREES];
    let mut paths = [&[][..]; FORS_TREES];
    for (tree, input) in inputs.iter_mut().enumerate() {
        indices[tree] = first_leaf(tree) + digest.fors_leaves[tree];
        write_input(
            input,
            &key.fors_node(0, indices[tree]),
            &[signature.take(N)],
        );
        paths[tree] = signature.take(FORS_HEIGHT * N);
    }
    hashes.f_many(&inputs, &mut digests);
    for (height, offset) in (1..).zip((0..FORS_HEIGHT * N).step_by(N)) {
        for (tree, input) in inputs.iter_mut().enumerate() {
            let node = &digests[tree][..N];
            let sibling = &paths[tree][offset..offset + N];
            let pair = if indices[tree] & 1 == 0 {
                [node, sibling]
            } else {
                [sibling, node]
            };
            indices[tree] >>= 1;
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
