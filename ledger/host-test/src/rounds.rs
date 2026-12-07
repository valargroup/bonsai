//! The BLAKE2s round function that `ledger/src/scheme/rounds.S` implements in Thumb-2, for the
//! host build. `fast.rs` calls it through the same symbol and the same schedule of byte offsets
//! (RFC 7693 section 3.2, SIGMA times four). The vector tests compare the result with the
//! reference signer, so a mistake here fails them.

/// # Safety
///
/// Same contract as the assembly: `offsets` holds ten rows of sixteen multiples of four below 64.
#[no_mangle]
pub unsafe extern "C" fn b2s_rounds(v: &mut [u32; 16], m: &[u32; 16], offsets: &[[u8; 16]; 10]) {
    let mut g = |row: &[u8; 16], i: usize, a: usize, b: usize, c: usize, d: usize| {
        let x = m[usize::from(row[i] / 4)];
        let y = m[usize::from(row[i + 1] / 4)];
        v[a] = v[a].wrapping_add(v[b]).wrapping_add(x);
        v[d] = (v[d] ^ v[a]).rotate_right(16);
        v[c] = v[c].wrapping_add(v[d]);
        v[b] = (v[b] ^ v[c]).rotate_right(12);
        v[a] = v[a].wrapping_add(v[b]).wrapping_add(y);
        v[d] = (v[d] ^ v[a]).rotate_right(8);
        v[c] = v[c].wrapping_add(v[d]);
        v[b] = (v[b] ^ v[c]).rotate_right(7);
    };
    for row in offsets {
        g(row, 0, 0, 4, 8, 12);
        g(row, 2, 1, 5, 9, 13);
        g(row, 4, 2, 6, 10, 14);
        g(row, 6, 3, 7, 11, 15);
        g(row, 8, 0, 5, 10, 15);
        g(row, 10, 1, 6, 11, 12);
        g(row, 12, 2, 7, 8, 13);
        g(row, 14, 3, 4, 9, 14);
    }
}
