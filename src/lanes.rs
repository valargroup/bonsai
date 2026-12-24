//! Multi-lane BLAKE2s for the signer, behind the `simd` feature.
//!
//! Most Bonsai hash inputs share a prefix and differ only in their last block: every F and H
//! input starts with the padded public seed block, and every digit try for one signed node
//! starts with the same first block. [`Prefix`] holds the BLAKE2s chaining value after such a
//! prefix. [`Prefix::finalize_many`] compresses the last block of many inputs at once, one input
//! per SIMD lane, and gives the digests the `blake2` crate gives, byte for byte.
//!
//! The kernel runs on the native backends of `commonware-simd`: AVX-512 and AVX2 on x86-64, NEON
//! and SVE2 on AArch64. [`available`] reports whether this CPU has one whose digests pass a
//! self-test against the `blake2` crate. Callers keep the scalar path when it does not, because
//! the emulated backends are slower than the `blake2` crate.
//!
//! Signing passes secret values through these lanes. The word buffers are wiped after each call.
//! As with the `blake2` crate, vector registers and spilled stack slots are not.
#![cfg_attr(not(test), allow(dead_code))]

use commonware_simd::{dispatch, Operation, Simd};
use zeroize::Zeroize;

/// Inputs per batch. Every backend's lane count divides it, so a backend with fewer lanes loops.
pub(crate) const LANES: usize = 16;

/// BLAKE2s initialization vector.
const IV: [u32; 8] = [
    0x6A09_E667,
    0xBB67_AE85,
    0x3C6E_F372,
    0xA54F_F53A,
    0x510E_527F,
    0x9B05_688C,
    0x1F83_D9AB,
    0x5BE0_CD19,
];

/// Message word order of each of the ten BLAKE2s rounds.
const SIGMA: [[usize; 16]; 10] = [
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

/// `W` words of each lane, transposed: `words[w][lane]` is word `w` of lane `lane`.
type Words<const W: usize> = [[u32; LANES]; W];

/// Whether this CPU has a native backend for the kernel that passes [`self_test`]. Both are
/// checked once, on the first call. Later calls read the stored answer.
pub(crate) fn available() -> bool {
    static AVAILABLE: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    *AVAILABLE.get_or_init(|| detect() && self_test())
}

/// Whether the kernel `dispatch` selects on this CPU gives the digests of the `blake2` crate on
/// one fixed batch: a personalized prefix block, then a full group of lanes with a last block
/// that ends inside a word. A backend that is wrong on this CPU then costs speed only: callers
/// keep the scalar path, and no key, signature or verdict depends on it.
fn self_test() -> bool {
    const LEN: usize = 42;
    let personalization = *b"lanetest";
    let block: [u8; 64] = core::array::from_fn(|i| i as u8);
    let inputs: [[u8; 64]; LANES] =
        core::array::from_fn(|lane| core::array::from_fn(|i| (17 * lane + 3 * i + 1) as u8));
    let mut prefix = Prefix::new(&personalization);
    prefix.absorb(&block);
    let mut digests = [[0; 32]; LANES];
    prefix.finalize_many(&inputs, LEN, &mut digests);
    let mut reference = crate::blake2_core::Blake2s::personalized(&personalization);
    reference.compress(&block);
    inputs.iter().zip(&digests).all(|(input, digest)| {
        let mut expected = [0; 32];
        reference.finalize_into(&input[..LEN], &mut expected);
        expected == *digest
    })
}

/// The backends `dispatch` tries before it falls back to scalar emulation.
fn detect() -> bool {
    #[cfg(all(target_arch = "x86_64", target_feature = "sse2"))]
    {
        use commonware_simd::native::{NativeX86V3, NativeX86V4C};
        NativeX86V4C::new().is_some() || NativeX86V3::new().is_some()
    }
    #[cfg(all(target_arch = "aarch64", target_feature = "neon"))]
    {
        use commonware_simd::native::{NativeArmV9, NativeNeon};
        NativeArmV9::new().is_some() || NativeNeon::new().is_some()
    }
    #[cfg(not(any(
        all(target_arch = "x86_64", target_feature = "sse2"),
        all(target_arch = "aarch64", target_feature = "neon")
    )))]
    {
        false
    }
}

/// One BLAKE2s compression per lane, all from the chaining value `h` with the same byte counter
/// and last-block flag. Lanes from `lanes` up to the next multiple of the backend's lane count
/// are hashed too, and their outputs mean nothing.
pub(crate) struct Compress<'a> {
    h: &'a [u32; 8],
    counter: u64,
    last: bool,
    blocks: &'a Words<16>,
    out: &'a mut Words<8>,
    lanes: usize,
}

impl<S: Simd> Operation<S> for Compress<'_> {
    type Output = ();

    #[inline(always)]
    fn portable(self, simd: S) {
        assert!(LANES.is_multiple_of(S::U32_LANES) && self.lanes <= LANES);
        let mut first = 0;
        while first < self.lanes {
            let m: [S::U32; 16] = core::array::from_fn(|w| simd.u32_load(&self.blocks[w][first..]));
            let mut v: [S::U32; 16] =
                core::array::from_fn(|i| simd.u32_splat(if i < 8 { self.h[i] } else { IV[i - 8] }));
            v[12] = simd.u32_splat(IV[4] ^ self.counter as u32);
            v[13] = simd.u32_splat(IV[5] ^ (self.counter >> 32) as u32);
            if self.last {
                v[14] = simd.u32_splat(!IV[6]);
            }
            for s in SIGMA {
                macro_rules! g {
                    ($a:expr, $b:expr, $c:expr, $d:expr, $x:expr, $y:expr) => {
                        v[$a] = simd.u32_add(simd.u32_add(v[$a], v[$b]), m[$x]);
                        v[$d] = simd.u32_rotate_right::<16>(simd.u32_xor(v[$d], v[$a]));
                        v[$c] = simd.u32_add(v[$c], v[$d]);
                        v[$b] = simd.u32_rotate_right::<12>(simd.u32_xor(v[$b], v[$c]));
                        v[$a] = simd.u32_add(simd.u32_add(v[$a], v[$b]), m[$y]);
                        v[$d] = simd.u32_rotate_right::<8>(simd.u32_xor(v[$d], v[$a]));
                        v[$c] = simd.u32_add(v[$c], v[$d]);
                        v[$b] = simd.u32_rotate_right::<7>(simd.u32_xor(v[$b], v[$c]));
                    };
                }
                g!(0, 4, 8, 12, s[0], s[1]);
                g!(1, 5, 9, 13, s[2], s[3]);
                g!(2, 6, 10, 14, s[4], s[5]);
                g!(3, 7, 11, 15, s[6], s[7]);
                g!(0, 5, 10, 15, s[8], s[9]);
                g!(1, 6, 11, 12, s[10], s[11]);
                g!(2, 7, 8, 13, s[12], s[13]);
                g!(3, 4, 9, 14, s[14], s[15]);
            }
            for w in 0..8 {
                let word = simd.u32_xor(simd.u32_splat(self.h[w]), simd.u32_xor(v[w], v[w + 8]));
                simd.u32_store(word, &mut self.out[w][first..]);
            }
            first += S::U32_LANES;
        }
    }
}

/// The BLAKE2s-256 state after a prefix of whole blocks that are not the last block.
#[derive(Clone)]
pub(crate) struct Prefix {
    h: [u32; 8],
    bytes: u64,
}

impl Prefix {
    /// Unkeyed BLAKE2s with a 32-byte digest and the given personalization, before any input.
    /// All zeros means no personalization.
    pub(crate) fn new(personalization: &[u8; 8]) -> Self {
        let mut h = IV;
        // Parameter block word 0: digest length 32, no key, fanout 1, depth 1.
        h[0] ^= 0x0101_0020;
        h[6] ^= u32::from_le_bytes(personalization[..4].try_into().unwrap());
        h[7] ^= u32::from_le_bytes(personalization[4..].try_into().unwrap());
        Self { h, bytes: 0 }
    }

    /// Compresses `block` as a block that more input follows.
    pub(crate) fn absorb(&mut self, block: &[u8; 64]) {
        self.absorb_with(block, |op| dispatch(op));
    }

    fn absorb_with(&mut self, block: &[u8; 64], mut run: impl FnMut(Compress<'_>)) {
        let mut blocks = [[0; LANES]; 16];
        transpose_in(&mut blocks, 0, block, 64);
        let mut out = [[0; LANES]; 8];
        self.bytes += 64;
        run(Compress {
            h: &self.h,
            counter: self.bytes,
            last: false,
            blocks: &blocks,
            out: &mut out,
            lanes: 1,
        });
        self.h = core::array::from_fn(|w| out[w][0]);
        blocks.zeroize();
        out.zeroize();
    }

    /// Writes into `out[i]` the BLAKE2s-256 digest of this prefix followed by the first `len`
    /// bytes of `inputs[i]`, for every `i`. Bytes of an input past `len` are ignored.
    ///
    /// # Panics
    ///
    /// Panics unless `1 <= len <= 64` and `inputs` and `out` have equal lengths.
    pub(crate) fn finalize_many(&self, inputs: &[[u8; 64]], len: usize, out: &mut [[u8; 32]]) {
        self.finalize_many_with(inputs, len, out, |op| dispatch(op));
    }

    fn finalize_many_with(
        &self,
        inputs: &[[u8; 64]],
        len: usize,
        out: &mut [[u8; 32]],
        mut run: impl FnMut(Compress<'_>),
    ) {
        assert!((1..=64).contains(&len) && inputs.len() == out.len());
        let mut blocks = [[0; LANES]; 16];
        let mut words = [[0; LANES]; 8];
        for (inputs, out) in inputs.chunks(LANES).zip(out.chunks_mut(LANES)) {
            for (lane, input) in inputs.iter().enumerate() {
                transpose_in(&mut blocks, lane, input, len);
            }
            run(Compress {
                h: &self.h,
                counter: self.bytes + len as u64,
                last: true,
                blocks: &blocks,
                out: &mut words,
                lanes: inputs.len(),
            });
            for (lane, digest) in out.iter_mut().enumerate() {
                for (w, bytes) in digest.chunks_exact_mut(4).enumerate() {
                    bytes.copy_from_slice(&words[w][lane].to_le_bytes());
                }
            }
        }
        blocks.zeroize();
        words.zeroize();
    }
}

/// Writes the first `len` bytes of `block`, zero padded, into lane `lane` of `blocks`.
fn transpose_in(blocks: &mut Words<16>, lane: usize, block: &[u8; 64], len: usize) {
    for (w, bytes) in block.chunks_exact(4).enumerate() {
        let kept = len.saturating_sub(4 * w).min(4);
        let mask = (u64::from(u32::MAX) >> (32 - 8 * kept)) as u32;
        blocks[w][lane] = u32::from_le_bytes(bytes.try_into().unwrap()) & mask;
    }
}

#[cfg(test)]
mod tests {
    use super::{available, Compress, Prefix, LANES};
    use blake2::{
        digest::block_api::{Buffer, UpdateCore, VariableOutputCore},
        Blake2sVarCore,
    };
    use commonware_simd::{
        emulated::{EmulatedArmV9, EmulatedNeon, EmulatedScalar, EmulatedX86V3, EmulatedX86V4C},
        Simd,
    };
    use std::vec::Vec;

    /// The `blake2` crate's digest of `prefix` (whole blocks) and then `last`.
    fn reference(personalization: &[u8; 8], prefix: &[[u8; 64]], last: &[u8]) -> [u8; 32] {
        let mut core = Blake2sVarCore::new_with_params(&[], personalization, 0, 32);
        for block in prefix {
            core.update_blocks(&[(*block).into()]);
        }
        let mut buffer = Buffer::<Blake2sVarCore>::new(last);
        let mut out = [0; 32];
        core.finalize_variable_core(&mut buffer, (&mut out).into());
        out
    }

    /// Deterministic filler bytes.
    fn bytes(seed: u64) -> [u8; 64] {
        let mut state = seed.wrapping_mul(0x9E37_79B9_7F4A_7C15) | 1;
        core::array::from_fn(|_| {
            state ^= state << 13;
            state ^= state >> 7;
            state ^= state << 17;
            state as u8
        })
    }

    /// Every input length, a batch shorter than, equal to and longer than [`LANES`], with and
    /// without personalization and prefix blocks, against the `blake2` crate.
    fn matches_blake2(mut run: impl FnMut(Compress<'_>)) {
        for personalization in [[0; 8], *b"ZPQWOTv1"] {
            for prefix_blocks in 0..3 {
                let prefix: Vec<[u8; 64]> = (0..prefix_blocks).map(|i| bytes(100 + i)).collect();
                let mut state = Prefix::new(&personalization);
                for block in &prefix {
                    state.absorb_with(block, &mut run);
                }
                for len in 1..=64 {
                    for count in [1, LANES - 1, LANES, LANES + 1, 3 * LANES + 5] {
                        let inputs: Vec<[u8; 64]> =
                            (0..count).map(|i| bytes((len * 1000 + i) as u64)).collect();
                        let mut out = std::vec![[0; 32]; count];
                        state.finalize_many_with(&inputs, len, &mut out, &mut run);
                        for (input, digest) in inputs.iter().zip(&out) {
                            assert_eq!(
                                *digest,
                                reference(&personalization, &prefix, &input[..len]),
                                "len {len}, count {count}, {prefix_blocks} prefix blocks"
                            );
                        }
                    }
                }
            }
        }
    }

    fn on<S: Simd>(simd: S) -> impl FnMut(Compress<'_>) {
        move |op| simd.execute(op)
    }

    #[test]
    fn every_emulated_backend_matches_blake2() {
        matches_blake2(on(EmulatedScalar));
        matches_blake2(on(EmulatedX86V3));
        matches_blake2(on(EmulatedX86V4C));
        matches_blake2(on(EmulatedNeon));
        matches_blake2(on(EmulatedArmV9));
    }

    #[test]
    fn every_native_backend_matches_blake2() {
        #[cfg(all(target_arch = "x86_64", target_feature = "sse2"))]
        {
            use commonware_simd::native::{NativeX86V3, NativeX86V4C};
            if let Some(simd) = NativeX86V4C::new() {
                matches_blake2(on(simd));
            }
            if let Some(simd) = NativeX86V3::new() {
                matches_blake2(on(simd));
            }
        }
        #[cfg(all(target_arch = "aarch64", target_feature = "neon"))]
        {
            use commonware_simd::native::{NativeArmV9, NativeNeon};
            if let Some(simd) = NativeArmV9::new() {
                matches_blake2(on(simd));
            }
            if let Some(simd) = NativeNeon::new() {
                matches_blake2(on(simd));
            }
        }
        matches_blake2(|op| commonware_simd::dispatch(op));
        // Report the backend in the test log, so a run on a CPU without one is visible.
        std::println!("native backend available: {}", available());
    }

    /// The self-test passes on the kernel this CPU dispatches to, so `available` reports the
    /// native backend whenever there is one.
    #[test]
    fn the_self_test_passes_and_does_not_hide_a_native_backend() {
        assert!(super::self_test());
        assert_eq!(available(), super::detect());
    }

    /// `absorb` and `finalize_many` dispatch to the same kernel the backend tests check.
    #[test]
    fn the_dispatching_methods_match_blake2() {
        let prefix = [bytes(1)];
        let mut state = Prefix::new(b"ZPQWOTv1");
        state.absorb(&prefix[0]);
        let inputs: Vec<[u8; 64]> = (0..LANES + 3).map(|i| bytes(i as u64)).collect();
        let mut out = std::vec![[0; 32]; inputs.len()];
        state.finalize_many(&inputs, 42, &mut out);
        for (input, digest) in inputs.iter().zip(&out) {
            assert_eq!(*digest, reference(b"ZPQWOTv1", &prefix, &input[..42]));
        }
    }
}
