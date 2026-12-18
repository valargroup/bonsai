//! The position split.
use super::spec;
use crate::hash::Position;
use crate::params::HEIGHTS;

/// For any J, layer l's (tree, leaf) is (J_l >> h_l, J_l mod 2^h_l) with J_0 = J and
/// J_{l+1} = J_l >> h_l (ZIP 274 "Position"), each leaf is below 2^h_l, layer 2 has the single
/// tree 0, and the three leaves rebuild J, so they determine it uniquely. The verifier chains
/// layers with `index = key.tree`, and FORS uses `Position::new(0, J)`, as here.
#[kani::proof]
fn position_split() {
    assert_eq!(HEIGHTS.map(|h| h as u32), spec::HEIGHTS);
    let j: u32 = kani::any();
    let mut index = j;
    let mut spec_index = j;
    let mut leaves = [0u32; 3];
    for layer in 0..3 {
        let position = Position::new(layer, index);
        let h = spec::HEIGHTS[layer];
        let (tree, leaf) = spec::tree_and_leaf(spec_index, h);
        assert_eq!(position.layer, layer);
        assert_eq!((position.tree, position.leaf), (tree, leaf));
        assert!(position.leaf < 1 << h);
        leaves[layer] = position.leaf;
        index = position.tree;
        spec_index = tree;
    }
    assert_eq!(index, 0);
    assert_eq!(leaves[0] | leaves[1] << 8 | leaves[2] << 16, j);
    kani::cover!(leaves[2] == 0xFFFF && leaves[0] == 0, "top leaf maximal");
}
