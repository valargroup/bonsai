//! The 22-byte address encoding.
use super::spec;
use crate::hash::{Kind, Position};

fn any_kind() -> Kind {
    match kani::any::<u8>() % 7 {
        0 => Kind::WotsChain,
        1 => Kind::WotsPublicKey,
        2 => Kind::Tree,
        3 => Kind::Fors,
        4 => Kind::ForsRoots,
        5 => Kind::WotsSecret,
        _ => Kind::ForsSecret,
    }
}

/// For every layer below 256, tree, type 0..=6 and words, the encoder's 22 bytes are
/// layer || be64(tree) || type || be32(w1) || be32(w2) || be32(w3) (ZIP 274 "Addresses").
/// The type numbers are the spec's ("Addresses").
#[kani::proof]
fn address_encoding() {
    let layer: u8 = kani::any();
    let position = Position {
        layer: usize::from(layer),
        tree: kani::any(),
        leaf: kani::any(),
    };
    let kind = any_kind();
    let words: [u32; 3] = kani::any();
    assert_eq!(
        position.address(kind, words),
        spec::address(layer, u64::from(position.tree), kind as u8, words)
    );
    assert_eq!(Kind::WotsChain as u8, 0);
    assert_eq!(Kind::WotsPublicKey as u8, 1);
    assert_eq!(Kind::Tree as u8, 2);
    assert_eq!(Kind::Fors as u8, 3);
    assert_eq!(Kind::ForsRoots as u8, 4);
    assert_eq!(Kind::WotsSecret as u8, 5);
    assert_eq!(Kind::ForsSecret as u8, 6);
}

/// Two different (layer, tree, type, words) tuples, with layer below 256, never encode to the
/// same 22 bytes. (A layer of 256 or more would wrap; the verifier only uses layers 0..=2.)
#[kani::proof]
fn address_injective() {
    let (l1, l2): (u8, u8) = (kani::any(), kani::any());
    let p1 = Position {
        layer: usize::from(l1),
        tree: kani::any(),
        leaf: 0,
    };
    let p2 = Position {
        layer: usize::from(l2),
        tree: kani::any(),
        leaf: 0,
    };
    let (k1, k2) = (any_kind(), any_kind());
    let (w1, w2): ([u32; 3], [u32; 3]) = (kani::any(), kani::any());
    if p1.address(k1, w1) == p2.address(k2, w2) {
        assert_eq!((l1, p1.tree, k1 as u8, w1), (l2, p2.tree, k2 as u8, w2));
    }
}
