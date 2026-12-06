//! Short-hash experiments for the public fixture only. RFC 7693 sections 2.5 and 3.
//! F is BLAKE2s-256 truncated after hashing, never BLAKE2s with digest length 20.
use blake2::{
    digest::{
        consts::U32,
        core_api::{Buffer, FixedOutputCore},
        Output,
    },
    Blake2sCore,
};

pub(super) enum Backend {
    Reference,
    Fixed,
    Compact([u32; 8]),
    Thumb([u32; 8]),
}

impl Backend {
    pub(super) fn new(id: u8, seed: &[u8; 20]) -> Self {
        match id {
            0 => Self::Reference,
            1 => Self::Fixed,
            2 => Self::Compact(midstate(seed)),
            3 => Self::Thumb(midstate(seed)),
            _ => unreachable!(),
        }
    }

    pub(super) fn hash(
        &self,
        core: &Blake2sCore<U32>,
        address: &[u8; 22],
        value: &[u8; 20],
    ) -> Option<[u8; 20]> {
        if matches!(self, Self::Reference) {
            return None;
        }
        let mut block = [0; 64];
        block[..22].copy_from_slice(address);
        block[22..42].copy_from_slice(value);
        if matches!(self, Self::Fixed) {
            let mut tail = Buffer::<Blake2sCore<U32>>::new(&block[..42]);
            let mut out = Output::<Blake2sCore<U32>>::default();
            core.clone().finalize_fixed_core(&mut tail, &mut out);
            return Some(out[..20].try_into().unwrap());
        }
        let (h, thumb) = match self {
            Self::Compact(h) => (h, false),
            Self::Thumb(h) => (h, true),
            _ => unreachable!(),
        };
        Some(finish(h, &block, thumb))
    }
}

const IV: [u32; 8] = [
    0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19,
];
const SIGMA: [[u8; 16]; 10] = [
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15],
    [14, 10, 4, 8, 9, 15, 13, 6, 1, 12, 0, 2, 11, 7, 5, 3],
    [11, 8, 12, 0, 5, 2, 15, 13, 10, 14, 3, 6, 7, 1, 9, 4],
    [7, 9, 3, 1, 13, 12, 11, 14, 2, 6, 5, 10, 4, 0, 15, 8],
    [9, 0, 5, 7, 2, 4, 10, 15, 14, 1, 11, 12, 6, 8, 3, 13],
    [2, 12, 6, 10, 0, 11, 8, 3, 4, 13, 7, 5, 15, 14, 1, 9],
    [12, 5, 1, 15, 14, 13, 4, 10, 0, 7, 6, 3, 9, 2, 8, 11],
    [13, 11, 7, 14, 12, 1, 3, 9, 5, 0, 15, 4, 8, 6, 2, 10],
    [6, 15, 14, 9, 11, 3, 0, 8, 12, 2, 13, 7, 1, 4, 10, 5],
    [10, 2, 8, 4, 7, 6, 1, 5, 15, 11, 9, 14, 3, 12, 13, 0],
];

fn midstate(seed: &[u8; 20]) -> [u32; 8] {
    let mut h = IV;
    h[0] ^= 0x01010020;
    let mut block = [0; 64];
    block[..20].copy_from_slice(seed);
    compress(&h, &block, false, false)
}

fn finish(h: &[u32; 8], block: &[u8; 64], thumb: bool) -> [u8; 20] {
    let state = compress(h, block, true, thumb);
    let mut node = [0; 20];
    for (dst, word) in node.chunks_exact_mut(4).zip(state) {
        dst.copy_from_slice(&word.to_le_bytes());
    }
    node
}

// The first block is a complete non-final seed block. The last block contains
// only 42 message bytes, so its byte counter includes 64 + 42, not the padding.
fn compress(h: &[u32; 8], block: &[u8; 64], last: bool, thumb: bool) -> [u32; 8] {
    let m: [u32; 16] =
        core::array::from_fn(|i| u32::from_le_bytes(block[i * 4..i * 4 + 4].try_into().unwrap()));
    let mut v = [0u32; 16];
    v[..8].copy_from_slice(h);
    v[8..].copy_from_slice(&IV);
    v[12] ^= if last { 106 } else { 64 };
    if last {
        v[14] = !v[14];
    }
    if thumb {
        #[cfg(target_arch = "arm")]
        {
            // SAFETY: the routine accesses 16 aligned words in each array and
            // 160 public byte offsets. Only v is written. It does not retain pointers.
            unsafe {
                b2s_rounds(&mut v, &m, &OFFSETS);
            }
        }
        #[cfg(not(target_arch = "arm"))]
        unreachable!("Thumb-2 requires the Ledger build");
    } else {
        rounds(&mut v, &m);
    }
    core::array::from_fn(|i| h[i] ^ v[i] ^ v[i + 8])
}

#[inline(never)]
fn rounds(v: &mut [u32; 16], m: &[u32; 16]) {
    macro_rules! g {
        ($s:ident,$i:literal,$a:literal,$b:literal,$c:literal,$d:literal) => {{
            v[$a] = v[$a].wrapping_add(v[$b]).wrapping_add(m[$s[$i] as usize]);
            v[$d] = (v[$d] ^ v[$a]).rotate_right(16);
            v[$c] = v[$c].wrapping_add(v[$d]);
            v[$b] = (v[$b] ^ v[$c]).rotate_right(12);
            v[$a] = v[$a]
                .wrapping_add(v[$b])
                .wrapping_add(m[$s[$i + 1] as usize]);
            v[$d] = (v[$d] ^ v[$a]).rotate_right(8);
            v[$c] = v[$c].wrapping_add(v[$d]);
            v[$b] = (v[$b] ^ v[$c]).rotate_right(7);
        }};
    }
    for s in &SIGMA {
        g!(s, 0, 0, 4, 8, 12);
        g!(s, 2, 1, 5, 9, 13);
        g!(s, 4, 2, 6, 10, 14);
        g!(s, 6, 3, 7, 11, 15);
        g!(s, 8, 0, 5, 10, 15);
        g!(s, 10, 1, 6, 11, 12);
        g!(s, 12, 2, 7, 8, 13);
        g!(s, 14, 3, 4, 9, 14);
    }
}

#[cfg(target_arch = "arm")]
const OFFSETS: [[u8; 16]; 10] = {
    let mut offsets = SIGMA;
    let mut i = 0;
    while i < 160 {
        offsets[i / 16][i % 16] *= 4;
        i += 1;
    }
    offsets
};

#[cfg(target_arch = "arm")]
core::arch::global_asm!(include_str!("rounds.S"), options(raw));
#[cfg(target_arch = "arm")]
extern "C" {
    fn b2s_rounds(v: &mut [u32; 16], m: &[u32; 16], offsets: &[[u8; 16]; 10]);
}
