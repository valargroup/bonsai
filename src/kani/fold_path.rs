//! The Merkle path fold.
use super::{any_position, spec};
use crate::hash::kani_stubs::mix_h;
use crate::hash::{fold_path, Hashes, Node};
use crate::params::N;

/// The spec's root from a path (ZIP 274 "Hash functions") with H at the address `address_at(j, x)`.
fn spec_root(
    mut n: Node,
    mut x: u32,
    siblings: &[u8],
    address_at: impl Fn(u32, u32) -> [u8; 22],
) -> Node {
    let mut j = 1;
    while j <= siblings.len() / N {
        let p: Node = siblings[(j - 1) * N..j * N].try_into().unwrap();
        let (l, r) = if x % 2 == 0 { (n, p) } else { (p, n) };
        x >>= 1;
        n = mix_h(&address_at(j as u32, x), &l, &r);
        j += 1;
    }
    n
}

/// `fold_path` is the spec's root from a path (ZIP 274 "Hash functions") for any node, index and
/// 0..=16 siblings, with the H stand-in: pair (N, P_j) for even x and (P_j, N) for odd x, x
/// becomes x >> 1, and H is at the hypertree node address for height j and that x.
#[kani::proof]
#[kani::unwind(24)]
#[kani::stub(crate::hash::Hashes::new, crate::hash::kani_stubs::hashes_new)]
#[kani::stub(crate::hash::Hashes::h, crate::hash::kani_stubs::h)]
fn fold_path_matches_spec() {
    let hashes = Hashes::new(&kani::any());
    let key = any_position();
    let siblings: [u8; 16 * N] = kani::any();
    let node: Node = kani::any();
    let x: u32 = kani::any();
    let (layer, tree) = (key.layer as u8, u64::from(key.tree));
    let m: usize = kani::any();
    kani::assume(m <= 16);
    let root = fold_path(&hashes, node, x, &siblings[..m * N], |h, i| {
        key.tree_node(h, i)
    });
    let expected = spec_root(node, x, &siblings[..m * N], |j, i| {
        spec::address(layer, tree, spec::TYPE_TREE, [0, j, i])
    });
    assert_eq!(root, expected);
    kani::cover!(m == 16, "full top-layer path");
    kani::cover!(x % 2 == 1, "odd leaf");
}
