//! Reference definitions written from the text of draft ZIP 274 (zcash/zips#1520), not from the
//! crate, cited by section. Every harness compares the crate against these definitions.

/// Parameters, ZIP 274 "Parameters".
pub(crate) const N: usize = 20; // n
pub(crate) const K: usize = 18; // k, FORS trees
pub(crate) const A: usize = 10; // a, FORS tree height
pub(crate) const HEIGHTS: [u32; 3] = [8, 8, 16]; // h_0, h_1, h_2, layer 0 at the bottom
pub(crate) const CHAINS: usize = 53; // ell
pub(crate) const DIGIT_SUM: u32 = 232; // sigma

/// Address types, ZIP 274 "Addresses".
pub(crate) const TYPE_CHAIN: u8 = 0;
pub(crate) const TYPE_OTS_PK: u8 = 1;
pub(crate) const TYPE_TREE: u8 = 2;
pub(crate) const TYPE_FORS: u8 = 3;
pub(crate) const TYPE_FORS_ROOTS: u8 = 4;

/// The integer held in bits `[start, start + len)` of `data`, ZIP 274 "Notation": bits are
/// numbered from 0 at the most significant bit of the first byte, and integers are read most
/// significant bit first.
pub(crate) fn int_from_bits(data: &[u8], start: usize, len: usize) -> u64 {
    let mut value = 0u64;
    let mut k = start;
    while k < start + len {
        let bit = (data[k / 8] >> (7 - k % 8)) & 1;
        value = value * 2 + bit as u64;
        k += 1;
    }
    value
}

/// The 22-byte address, ZIP 274 "Addresses": layer || be64(tree) || type || be32(w1) || be32(w2)
/// || be32(w3), with be32 and be64 big-endian ("Notation").
pub(crate) fn address(layer: u8, tree: u64, typ: u8, words: [u32; 3]) -> [u8; 22] {
    let mut out = [0u8; 22];
    out[0] = layer;
    let mut i = 0;
    while i < 8 {
        out[1 + i] = (tree >> (8 * (7 - i))) as u8;
        i += 1;
    }
    out[9] = typ;
    let mut w = 0;
    while w < 3 {
        let mut b = 0;
        while b < 4 {
            out[10 + 4 * w + b] = (words[w] >> (8 * (3 - b))) as u8;
            b += 1;
        }
        w += 1;
    }
    out
}

/// Tree and leaf named by index `j` at a layer of height `h`, ZIP 274 "Position".
pub(crate) fn tree_and_leaf(j: u32, h: u32) -> (u32, u32) {
    (j >> h, j % (1u32 << h))
}

/// Index of the FORS node at height `j` and position `i` of tree `t`, ZIP 274 "Addresses".
pub(crate) fn fors_index(t: u32, j: u32, i: u32) -> u32 {
    t * (1u32 << (A as u32 - j)) + i
}
