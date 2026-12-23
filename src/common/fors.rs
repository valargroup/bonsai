//! FORS: the few-time signature over the message digest.
use super::hash::{fold_path, Hashes, Kind, MessageDigest, Node, Position, Reader};
use super::params::{FORS_CHILDREN, FORS_HEIGHT, FORS_TREES, N};

/// Recovers the FORS public key from the proofs in a signature, one per tree.
pub(crate) fn public_key_from_signature(
    hashes: &Hashes,
    digest: &MessageDigest,
    signature: &mut Reader,
) -> Node {
    let key = Position::new(0, digest.index);
    let mut roots = [[0; N]; FORS_TREES];
    for (tree, root) in roots.iter_mut().enumerate() {
        let chosen = digest.fors_leaves[tree];
        let leaf = hashes.f(
            key.fors_node(0, node_index(tree, 0, chosen)),
            &signature.node(),
        );
        let path = signature.take(FORS_HEIGHT * (FORS_CHILDREN - 1) * N);
        *root = fold_path(
            hashes,
            leaf,
            chosen,
            path,
            FORS_CHILDREN,
            |height, place| key.fors_node(height, node_index(tree, height as usize, place)),
        );
    }
    compress_roots(hashes, key, &roots)
}

/// The address index of the node at `place` among the nodes of FORS tree `tree` at `height`.
///
/// Two-child trees number their nodes across all trees: the trees are the subtrees of one
/// larger tree. Three-child trees put the tree number above the bits that hold the place.
pub(crate) fn node_index(tree: usize, height: usize, place: u32) -> u32 {
    /// Bits that hold any place among the leaves of one three-child tree.
    const PLACE_BITS: u32 = (FORS_CHILDREN.pow(FORS_HEIGHT as u32) - 1).ilog2() + 1;
    if FORS_CHILDREN == 2 {
        ((tree as u32) << (FORS_HEIGHT - height)) + place
    } else {
        ((tree as u32) << PLACE_BITS) + place
    }
}

pub(crate) fn compress_roots(hashes: &Hashes, key: Position, roots: &[Node; FORS_TREES]) -> Node {
    hashes.t(key.address(Kind::ForsRoots, [key.leaf, 0, 0]), roots)
}
