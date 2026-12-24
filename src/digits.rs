//! Base-8 digits. The first 64 bytes are shared by groups of counters.
use super::hash::{bits, Hashes, Kind, Node, Position};
#[cfg(feature = "sign")]
use super::params::WOTS_CHAINS;
use super::params::{WOTS_DIGIT_BITS, WOTS_LEADING_ZERO_BITS, WOTS_PERSONALIZATION};
use crate::blake2_core::Blake2s;

use super::wots::Digits;

/// The digit of every chain for a signed node and a counter. A signature may use them only
/// if their sum matches the profile.
pub(crate) fn digits(
    hashes: &Hashes,
    key: Position,
    message: &Node,
    counter: &[u8],
) -> (bool, Digits) {
    #[cfg(feature = "trace")]
    super::trace::count_digits();
    let group = DigitSearch::new(&hashes.pk_seed, key, message, &counter[..2]);
    let digest = group.digest(&counter[2..]);
    let digits = core::array::from_fn(|chain| {
        bits(
            &digest,
            WOTS_LEADING_ZERO_BITS + chain * WOTS_DIGIT_BITS,
            WOTS_DIGIT_BITS,
        )
    });
    (bits(&digest, 0, WOTS_LEADING_ZERO_BITS) == 0, digits)
}

// The mask-based search reads three-bit digits from five big-endian words.
#[cfg(feature = "sign")]
const _: () = assert!(
    WOTS_DIGIT_BITS == 3 && WOTS_LEADING_ZERO_BITS + WOTS_CHAINS * WOTS_DIGIT_BITS <= 5 * 32
);

/// All counters with the same high two bytes share the first 64-byte BLAKE2s block.
/// Each candidate then needs one final compression over the low two bytes.
pub(crate) struct DigitSearch(Blake2s);

impl DigitSearch {
    pub(crate) fn new(seed: &Node, key: Position, message: &Node, high: &[u8]) -> Self {
        let mut block = [0; 64];
        block[..20].copy_from_slice(seed);
        block[20..42].copy_from_slice(&key.address(Kind::WotsChain, [key.leaf, 0, 0]));
        block[42..62].copy_from_slice(message);
        block[62..].copy_from_slice(high);
        let mut state = Blake2s::personalized(WOTS_PERSONALIZATION);
        state.compress(&block);
        Self(state)
    }

    fn digest(&self, low: &[u8]) -> [u8; 32] {
        let mut out = [0; 32];
        self.0.finalize_into(low, &mut out);
        out
    }

    #[cfg(feature = "sign")]
    pub(crate) fn try_counter(&self, low: &[u8; 2]) -> (bool, u32, [u32; 5]) {
        #[cfg(feature = "trace")]
        super::trace::count_digits();
        let digest = self.digest(low);
        // The protocol reads digest bytes most significant bit first.
        let words = core::array::from_fn(|i| {
            u32::from_be_bytes(digest[4 * i..4 * i + 4].try_into().unwrap())
        });
        let clear = words[0] >> (32 - WOTS_LEADING_ZERO_BITS) == 0;
        (clear, sum_of_digits(&words), words)
    }
}

/// One mask per state word, marking bit `offset` (0 for the weight-4 bit, 2 for weight 1) of
/// every digit, bits numbered from the most significant bit of the first word.
#[cfg(feature = "sign")]
const fn digit_bit_masks(offset: usize) -> [u32; 5] {
    let mut masks = [0; 5];
    let mut chain = 0;
    while chain < WOTS_CHAINS {
        let bit = WOTS_LEADING_ZERO_BITS + chain * WOTS_DIGIT_BITS + offset;
        masks[bit / 32] |= 1 << (31 - bit % 32);
        chain += 1;
    }
    masks
}

/// The digit sum read from the state words. A digit adds 4, 2 and 1 for its three bits, so the
/// sum is a weighted count of the set bits under three masks.
#[cfg(feature = "sign")]
fn sum_of_digits(words: &[u32; 5]) -> u32 {
    const MASKS: [[u32; 5]; 3] = [digit_bit_masks(0), digit_bit_masks(1), digit_bit_masks(2)];
    let mut sum = 0;
    for (word, index) in words.iter().zip(0..) {
        sum += 4 * (word & MASKS[0][index]).count_ones()
            + 2 * (word & MASKS[1][index]).count_ones()
            + (word & MASKS[2][index]).count_ones();
    }
    sum
}

/// The digits held in the state words, as [`digits`] reads them from the digest.
#[cfg(feature = "sign")]
pub(crate) fn digits_from_words(words: &[u32; 5]) -> Digits {
    core::array::from_fn(|chain| {
        let start = WOTS_LEADING_ZERO_BITS + chain * WOTS_DIGIT_BITS;
        (start..start + WOTS_DIGIT_BITS).fold(0, |value, bit| {
            (value << 1) | (words[bit / 32] >> (31 - bit % 32) & 1)
        })
    })
}

#[cfg(feature = "sign")]
pub(crate) fn find_counter(
    hashes: &Hashes,
    key: Position,
    message: &Node,
    sum_ok: impl Fn(bool, u32) -> bool,
) -> ([u8; 4], Digits) {
    let (counter, words) = (0..=u16::MAX)
        .find_map(|high| {
            let high = high.to_be_bytes();
            #[cfg(feature = "simd")]
            if crate::lanes::available() {
                return search_in_lanes(&hashes.pk_seed, key, message, &high, &sum_ok)
                    .map(|(low, words)| ([high[0], high[1], low[0], low[1]], words));
            }
            let search = DigitSearch::new(&hashes.pk_seed, key, message, &high);
            (0..=u16::MAX).find_map(|low| {
                let low = low.to_be_bytes();
                let (clear, sum, words) = search.try_counter(&low);
                sum_ok(clear, sum).then_some(([high[0], high[1], low[0], low[1]], words))
            })
        })
        .expect("one-time counter exhausted");

    (counter, digits_from_words(&words))
}

/// Tries the low counter halves under `high` in counter order, [`LANES`](crate::lanes::LANES)
/// at a time in SIMD lanes, and returns the first one `accept` takes, with the state words of
/// its digits. Every low half gives the digest [`DigitSearch::try_counter`] gives. Only the
/// first accepted one is returned, so the search keeps the smallest qualifying counter.
///
/// The first block and the reading of the digest repeat [`DigitSearch::new`] and
/// [`DigitSearch::try_counter`] here and are not shared with them: a change to those two
/// functions changes the model of the scalar signer that `fv/` proves.
#[cfg(feature = "simd")]
pub(crate) fn search_in_lanes(
    seed: &Node,
    key: Position,
    message: &Node,
    high: &[u8; 2],
    accept: impl Fn(bool, u32) -> bool,
) -> Option<([u8; 2], [u32; 5])> {
    use crate::lanes::{Prefix, LANES};
    const _: () = assert!((1 << 16) % LANES == 0);
    let mut block = [0; 64];
    block[..20].copy_from_slice(seed);
    block[20..42].copy_from_slice(&key.address(Kind::WotsChain, [key.leaf, 0, 0]));
    block[42..62].copy_from_slice(message);
    block[62..].copy_from_slice(high);
    let mut prefix = Prefix::new(WOTS_PERSONALIZATION);
    prefix.absorb(&block);
    let mut inputs = [[0; 64]; LANES];
    let mut digests = [[0; 32]; LANES];
    for first in (0..=u16::MAX).step_by(LANES) {
        // `first + lane` stays at most `u16::MAX`: the groups tile the low halves exactly.
        for (lane, input) in inputs.iter_mut().enumerate() {
            input[..2].copy_from_slice(&(first + lane as u16).to_be_bytes());
        }
        #[cfg(feature = "trace")]
        inputs.iter().for_each(|_| super::trace::count_digits());
        prefix.finalize_many(&inputs, 2, &mut digests);
        for (lane, digest) in digests.iter().enumerate() {
            // The protocol reads digest bytes most significant bit first.
            let words: [u32; 5] = core::array::from_fn(|i| {
                u32::from_be_bytes(digest[4 * i..4 * i + 4].try_into().unwrap())
            });
            let clear = words[0] >> (32 - WOTS_LEADING_ZERO_BITS) == 0;
            if accept(clear, sum_of_digits(&words)) {
                return Some(((first + lane as u16).to_be_bytes(), words));
            }
        }
    }
    None
}
