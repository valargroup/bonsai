//! The address each hash call on the verification path uses.
use super::{any_position, spec};
use crate::fors;
use crate::hash::kani_stubs::mix_address;
use crate::hash::{Hashes, Kind, Node, Position};
use crate::wots;

/// The address helpers the verifier calls give the spec's tuples: a hypertree node is type 2
/// with words (0, height, index), a FORS node type 3 with (hypertree leaf, height, index)
/// (ZIP 274 "Addresses" and "Hash functions"); T compresses the FORS roots at type 4 with
/// (hypertree leaf, 0, 0) and the chain ends at type 1 with (leaf, 0, 0) ("Addresses").
/// The order of T's inputs is checked by the FORS and WOTS harnesses.
#[kani::proof]
#[kani::unwind(60)]
#[kani::stub(crate::hash::Hashes::new, crate::hash::kani_stubs::hashes_new)]
#[kani::stub(crate::hash::Hashes::t, crate::hash::kani_stubs::t_address_only)]
fn address_roles() {
    let key = any_position();
    let (layer, tree, leaf) = (key.layer as u8, u64::from(key.tree), key.leaf);
    let (height, index): (u32, u32) = (kani::any(), kani::any());
    assert_eq!(
        key.tree_node(height, index),
        spec::address(layer, tree, spec::TYPE_TREE, [0, height, index])
    );
    assert_eq!(
        key.fors_node(height, index),
        spec::address(layer, tree, spec::TYPE_FORS, [leaf, height, index])
    );
    let hashes = Hashes::new(&kani::any());
    let roots: [Node; 18] = kani::any();
    assert_eq!(
        fors::compress_roots(&hashes, key, &roots),
        mix_address(&spec::address(
            layer,
            tree,
            spec::TYPE_FORS_ROOTS,
            [leaf, 0, 0]
        ))
    );
    let ends: [Node; 53] = kani::any();
    assert_eq!(
        wots::compress_endpoints(&hashes, key, &ends),
        mix_address(&spec::address(layer, tree, spec::TYPE_OTS_PK, [leaf, 0, 0]))
    );
}

/// The address each verify-path role uses, built the way its call site builds it: a chain step
/// (`chain`), a one-time public key (`compress_endpoints`), a hypertree node (`tree_node`), a
/// FORS leaf (`fors_node(0, ..)`), a FORS node (`fors_node(j >= 1, ..)`), the FORS roots
/// (`compress_roots`). Returns the address and the spec tuple that names the hash call.
fn any_role() -> (u8, [u8; 22], (u8, u32, u32, [u32; 3])) {
    let role: u8 = kani::any();
    kani::assume(role < 6);
    let key = any_position();
    let (layer, tree, leaf) = (key.layer, key.tree, key.leaf);
    let (a, b): (u32, u32) = (kani::any(), kani::any());
    let fors_key = Position {
        layer: 0,
        tree,
        leaf,
    };
    let (address, words) = match role {
        0 => {
            kani::assume(a < 53 && b < 7);
            (key.address(Kind::WotsChain, [leaf, a, b]), [leaf, a, b])
        }
        1 => (key.address(Kind::WotsPublicKey, [leaf, 0, 0]), [leaf, 0, 0]),
        2 => {
            kani::assume(1 <= a && a <= 16);
            (key.tree_node(a, b), [0, a, b])
        }
        3 => (fors_key.fors_node(0, b), [leaf, 0, b]),
        4 => {
            kani::assume(1 <= a && a <= 10);
            (fors_key.fors_node(a, b), [leaf, a, b])
        }
        _ => (
            fors_key.address(Kind::ForsRoots, [leaf, 0, 0]),
            [leaf, 0, 0],
        ),
    };
    let layer = if role >= 3 { 0 } else { layer as u8 };
    (role, address, (layer, tree, 0, words))
}

/// No two different verify-path roles share an address, and within a role equal addresses mean
/// the same tuple. The digit hash is excluded: it shares chain 0 step 0's address by design
/// (see `digit_hash_address`).
#[kani::proof]
fn roles_distinct() {
    let (r1, a1, t1) = any_role();
    let (r2, a2, t2) = any_role();
    if a1 == a2 {
        assert_eq!(r1, r2);
        assert_eq!(t1, t2);
    }
    kani::cover!(r1 == 3 && r2 == 4, "FORS leaf against FORS node");
}
