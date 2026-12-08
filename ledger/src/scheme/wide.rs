//! BLAKE2b-512 for T, the randomizer and the message digest. RFC 7693 sections 2.5 and 3.
//! Sequential mode with a 64-byte digest, no salt or personalization; callers truncate.
#[cfg(feature = "bench")]
use blake2::{
    digest::{consts::U64, core_api::UpdateCore},
    Blake2b512, Blake2bCore, Digest,
};

/// The twelve rounds over the 16-word working vector `v` and message block `m`.
pub(super) type Mix = fn(&mut [u64; 16], &[u64; 16]);

/// A BLAKE2b-512 state that compresses through `mix`. The block is compressed only once
/// more input arrives, so the last block is always the final one.
#[derive(Clone)]
pub(super) struct Blake2b {
    h: [u64; 8],
    block: [u8; 128],
    filled: usize,
    /// Bytes in the blocks already compressed.
    compressed: u64,
    mix: Mix,
}

impl Blake2b {
    pub(super) fn new(mix: Mix) -> Self {
        Self::with_key_len(0, mix)
    }

    /// Keyed BLAKE2b-512: the key length enters the parameter word and the zero-padded key
    /// is the first block.
    pub(super) fn keyed(key: &[u8], mix: Mix) -> Self {
        debug_assert!(!key.is_empty() && key.len() <= 64);
        let mut state = Self::with_key_len(key.len(), mix);
        state.block[..key.len()].copy_from_slice(key);
        state.filled = 128;
        state
    }

    fn with_key_len(key_len: usize, mix: Mix) -> Self {
        let mut h = IV;
        h[0] ^= 0x0101_0040 ^ ((key_len as u64) << 8);
        Self {
            h,
            block: [0; 128],
            filled: 0,
            compressed: 0,
            mix,
        }
    }

    pub(super) fn update(&mut self, mut data: &[u8]) {
        while !data.is_empty() {
            if self.filled == 128 {
                self.compressed += 128;
                self.compress(false);
                self.filled = 0;
            }
            let take = data.len().min(128 - self.filled);
            self.block[self.filled..self.filled + take].copy_from_slice(&data[..take]);
            self.filled += take;
            data = &data[take..];
        }
    }

    pub(super) fn chain_update(mut self, data: &[u8]) -> Self {
        self.update(data);
        self
    }

    pub(super) fn finalize(mut self) -> [u8; 64] {
        self.compressed += self.filled as u64;
        self.block[self.filled..].fill(0);
        self.compress(true);
        let mut out = [0; 64];
        for (dst, word) in out.chunks_exact_mut(8).zip(self.h) {
            dst.copy_from_slice(&word.to_le_bytes());
        }
        out
    }

    fn compress(&mut self, last: bool) {
        let mut m: [u64; 16] = core::array::from_fn(|i| {
            u64::from_le_bytes(self.block[i * 8..i * 8 + 8].try_into().unwrap())
        });
        let mut v = [0u64; 16];
        v[..8].copy_from_slice(&self.h);
        v[8..].copy_from_slice(&IV);
        // The high word of the 128-bit counter stays zero for every input here.
        v[12] ^= self.compressed;
        if last {
            v[14] = !v[14];
        }
        (self.mix)(&mut v, &m);
        for i in 0..8 {
            self.h[i] ^= v[i] ^ v[i + 8];
        }
        wipe(&mut v);
        wipe(&mut m);
    }
}

impl Drop for Blake2b {
    /// Best effort: the keyed states hold material derived from SK.prf.
    fn drop(&mut self) {
        self.h.fill(0);
        self.block.fill(0);
        core::hint::black_box(&self.h);
        core::hint::black_box(&self.block);
    }
}

fn wipe(words: &mut [u64; 16]) {
    words.fill(0);
    core::hint::black_box(words);
}

/// T: BLAKE2b-512 over the public seed block, the address and the nodes, truncated to the
/// first `N` bytes. Only the benchmark can select the RustCrypto reference.
pub(super) enum Long {
    Own(Blake2b),
    #[cfg(feature = "bench")]
    Reference(Blake2bCore<U64>),
}

impl Long {
    /// The state after the padded public seed block, which is never the final block.
    pub(super) fn seeded(seed: &[u8; super::N], mix: Mix) -> Self {
        let mut padded = [0; 128];
        padded[..seed.len()].copy_from_slice(seed);
        Self::Own(Blake2b::new(mix).chain_update(&padded))
    }

    #[cfg(feature = "bench")]
    pub(super) fn reference(seed: &[u8; super::N]) -> Self {
        let mut padded = [0; 128];
        padded[..seed.len()].copy_from_slice(seed);
        let mut core = Blake2bCore::<U64>::default();
        core.update_blocks(&[padded.into()]);
        Self::Reference(core)
    }

    pub(super) fn hash(&self, address: &[u8], nodes: &[u8]) -> [u8; super::N] {
        let digest = match self {
            Self::Own(state) => state
                .clone()
                .chain_update(address)
                .chain_update(nodes)
                .finalize(),
            #[cfg(feature = "bench")]
            Self::Reference(core) => Blake2b512::from_core(core.clone())
                .chain_update(address)
                .chain_update(nodes)
                .finalize()
                .into(),
        };
        digest[..super::N].try_into().unwrap()
    }

    /// The rounds the randomizer search and message digest use with this key.
    pub(super) fn mix(&self) -> Mix {
        match self {
            Self::Own(state) => state.mix,
            #[cfg(feature = "bench")]
            Self::Reference(_) => rounds,
        }
    }
}

const IV: [u64; 8] = [
    0x6a09e667f3bcc908,
    0xbb67ae8584caa73b,
    0x3c6ef372fe94f82b,
    0xa54ff53a5f1d36f1,
    0x510e527fade682d1,
    0x9b05688c2b3e6c1f,
    0x1f83d9abfb41bd6b,
    0x5be0cd19137e2179,
];

/// SIGMA of RFC 7693 section 2.7. Rounds 10 and 11 repeat rows 0 and 1.
const SIGMA: [[u8; 16]; 12] = [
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
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15],
    [14, 10, 4, 8, 9, 15, 13, 6, 1, 12, 0, 2, 11, 7, 5, 3],
];

/// SIGMA as byte offsets of the message words.
const OFFSETS: [[u8; 16]; 12] = {
    let mut offsets = SIGMA;
    let mut i = 0;
    while i < 192 {
        offsets[i / 16][i % 16] *= 8;
        i += 1;
    }
    offsets
};

pub(super) fn thumb_rounds(v: &mut [u64; 16], m: &[u64; 16]) {
    // SAFETY: both arrays hold 16 eight-byte-aligned words. The 192 public schedule offsets
    // are multiples of eight in 0..=120. Only v is written and the routine retains no
    // pointers.
    unsafe {
        b2b_rounds(v, m, &OFFSETS);
    }
}

/// Portable rounds, for the benchmark and the compression check only.
#[cfg(feature = "bench")]
#[inline(never)]
pub(super) fn rounds(v: &mut [u64; 16], m: &[u64; 16]) {
    let mut g = |s: &[u8; 16], i: usize, a: usize, b: usize, c: usize, d: usize| {
        v[a] = v[a].wrapping_add(v[b]).wrapping_add(m[s[i] as usize]);
        v[d] = (v[d] ^ v[a]).rotate_right(32);
        v[c] = v[c].wrapping_add(v[d]);
        v[b] = (v[b] ^ v[c]).rotate_right(24);
        v[a] = v[a].wrapping_add(v[b]).wrapping_add(m[s[i + 1] as usize]);
        v[d] = (v[d] ^ v[a]).rotate_right(16);
        v[c] = v[c].wrapping_add(v[d]);
        v[b] = (v[b] ^ v[c]).rotate_right(63);
    };
    for s in &SIGMA {
        g(s, 0, 0, 4, 8, 12);
        g(s, 2, 1, 5, 9, 13);
        g(s, 4, 2, 6, 10, 14);
        g(s, 6, 3, 7, 11, 15);
        g(s, 8, 0, 5, 10, 15);
        g(s, 10, 1, 6, 11, 12);
        g(s, 12, 2, 7, 8, 13);
        g(s, 14, 3, 4, 9, 14);
    }
}

core::arch::global_asm!(include_str!("rounds_b.S"), options(raw));
extern "C" {
    fn b2b_rounds(v: &mut [u64; 16], m: &[u64; 16], offsets: &[[u8; 16]; 12]);
}

/// BLAKE2b-512 of `data` keyed by `key` (unkeyed when empty) from the Thumb-2 rounds, the
/// portable rounds and RustCrypto, in that order. Only the bench app accepts this public input.
#[cfg(feature = "bench")]
pub(super) fn digests(key: &[u8], data: &[u8]) -> [[u8; 64]; 3] {
    use blake2::{digest::Mac, Blake2bMac512};
    let own = |mix: Mix| {
        let state = if key.is_empty() {
            Blake2b::new(mix)
        } else {
            Blake2b::keyed(key, mix)
        };
        state.chain_update(data).finalize()
    };
    let reference: [u8; 64] = if key.is_empty() {
        Blake2b512::digest(data).into()
    } else {
        let mut mac = Blake2bMac512::new_from_slice(key).unwrap();
        mac.update(data);
        mac.finalize().into_bytes().into()
    };
    [own(thumb_rounds), own(rounds), reference]
}
