//! The one-time signature that each hypertree layer uses to sign the root below it.
//!
//! This is WOTS+C from SPHINCS+C. A plain WOTS+ signature adds checksum chains, so that
//! raising any digit forces another one down. Here the digits are a hash of the signed node
//! and a counter, and a signature is valid only if they add up to a fixed sum. Raising one
//! digit then also forces another down, with no checksum chains and a 4-byte counter.
use crate::hash::{bits, Hashes, Kind, Node, Position, Reader};
use crate::params::{
    N, WOTS_CHAINS, WOTS_COUNTER_BYTES, WOTS_DIGIT_BITS, WOTS_DIGIT_SUM, WOTS_LABEL,
    WOTS_LEADING_ZERO_BITS, WOTS_MAX_DIGIT,
};
use blake2::{Blake2s256, Digest};

pub(crate) type Digits = [u32; WOTS_CHAINS];

/// The digit of every chain for a signed node and a counter. A signature may use them only
/// if [`digit_sum`] gives [`WOTS_DIGIT_SUM`].
pub(crate) fn digits(
    hashes: &Hashes,
    key: Position,
    message: &Node,
    counter: &[u8],
) -> (bool, Digits) {
    #[cfg(feature = "trace")]
    crate::trace::count_digits();
    #[cfg(all(test, feature = "sign"))]
    crate::record::call(
        crate::record::Role::Digit,
        &[
            WOTS_LABEL,
            &hashes.pk_seed,
            &key.address(Kind::WotsChain, [key.leaf, 0, 0]),
            message,
            counter,
        ],
    );
    let digest = digit_prefix(&hashes.pk_seed, key, message)
        .chain_update(counter)
        .finalize();
    let digits = core::array::from_fn(|chain| {
        bits(
            &digest,
            WOTS_LEADING_ZERO_BITS + chain * WOTS_DIGIT_BITS,
            WOTS_DIGIT_BITS,
        )
    });
    (bits(&digest, 0, WOTS_LEADING_ZERO_BITS) == 0, digits)
}

pub(crate) fn digit_sum(digits: &Digits) -> u32 {
    digits.iter().sum()
}

fn digit_prefix(seed: &Node, key: Position, message: &Node) -> Blake2s256 {
    Blake2s256::new()
        .chain_update(WOTS_LABEL)
        .chain_update(seed)
        .chain_update(key.address(Kind::WotsChain, [key.leaf, 0, 0]))
        .chain_update(message)
}

// The mask-based search reads three-bit digits from five big-endian words.
#[cfg(feature = "sign")]
const _: () = assert!(
    WOTS_DIGIT_BITS == 3 && WOTS_LEADING_ZERO_BITS + WOTS_CHAINS * WOTS_DIGIT_BITS <= 5 * 32
);

/// The 82-byte prefix includes the first full block and part of the final one.
#[cfg(feature = "sign")]
pub(crate) struct DigitSearch(Blake2s256);

#[cfg(feature = "sign")]
impl DigitSearch {
    pub(crate) fn new(pk_seed: &Node, key: Position, message: &Node) -> Self {
        #[cfg(test)]
        crate::record::digit_prefix(&[
            WOTS_LABEL,
            pk_seed,
            &key.address(Kind::WotsChain, [key.leaf, 0, 0]),
            message,
        ]);
        Self(digit_prefix(pk_seed, key, message))
    }

    pub(crate) fn try_counter(&self, counter: &[u8; WOTS_COUNTER_BYTES]) -> (bool, u32, [u32; 5]) {
        #[cfg(feature = "trace")]
        crate::trace::count_digits();
        #[cfg(test)]
        crate::record::digit_counter(counter);
        let digest = self.0.clone().chain_update(counter).finalize();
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

/// Advances one chain value from step `from` to step `to`.
pub(crate) fn chain(
    hashes: &Hashes,
    key: Position,
    chain: usize,
    mut value: Node,
    from: u32,
    to: u32,
) -> Node {
    for step in from..to {
        value = hashes.f(
            key.address(Kind::WotsChain, [key.leaf, chain as u32, step]),
            &value,
        );
    }
    value
}

pub(crate) fn compress_endpoints(
    hashes: &Hashes,
    key: Position,
    endpoints: &[Node; WOTS_CHAINS],
) -> Node {
    hashes.t(
        key.address(Kind::WotsPublicKey, [key.leaf, 0, 0]),
        endpoints,
    )
}

/// Walks every chain value in `signature` to its end and returns the one-time public key
/// (a hypertree leaf). Does not check the digit sum.
pub(crate) fn public_key_from_digits(
    hashes: &Hashes,
    key: Position,
    digits: &Digits,
    signature: &mut Reader,
) -> Node {
    let mut endpoints = [[0; N]; WOTS_CHAINS];
    for (index, endpoint) in endpoints.iter_mut().enumerate() {
        *endpoint = chain(
            hashes,
            key,
            index,
            signature.node(),
            digits[index],
            WOTS_MAX_DIGIT,
        );
    }
    compress_endpoints(hashes, key, &endpoints)
}

/// Recovers the one-time public key from a signature over `message`, or `None` when the
/// digits do not add up to the required sum.
pub(crate) fn public_key_from_signature(
    hashes: &Hashes,
    key: Position,
    message: &Node,
    signature: &mut Reader,
) -> Option<Node> {
    let (clear, digits) = digits(hashes, key, message, signature.take(WOTS_COUNTER_BYTES));
    (clear && digit_sum(&digits) == WOTS_DIGIT_SUM)
        .then(|| public_key_from_digits(hashes, key, &digits, signature))
}

#[cfg(all(test, feature = "sign"))]
mod tests {
    use super::{chain, digit_sum, digits, digits_from_words, sum_of_digits, DigitSearch, Digits};
    use crate::hash::{Hashes, Position};
    use crate::params::WOTS_CHAINS;

    /// The five big-endian words of a 160-bit digit-hash value: a leading bit, then 53 digits
    /// of three bits, most significant first.
    fn words(top: bool, digits: &Digits) -> [u32; 5] {
        let mut value = [0u8; 20];
        let mut set = |bit: usize| value[bit / 8] |= 0x80 >> (bit % 8);
        if top {
            set(0);
        }
        for (chain, digit) in digits.iter().enumerate() {
            for weight in 0..3 {
                if digit >> (2 - weight) & 1 == 1 {
                    set(1 + 3 * chain + weight);
                }
            }
        }
        core::array::from_fn(|i| u32::from_be_bytes(value[4 * i..4 * i + 4].try_into().unwrap()))
    }

    /// Digits with the given sum, filled with 7s from the first chain.
    fn summing_to(total: u32) -> Digits {
        let mut remaining = total;
        core::array::from_fn(|_| {
            let digit = remaining.min(7);
            remaining -= digit;
            digit
        })
    }

    /// scheme-testing-15: hand-built values decode to their digits and digit sums. The
    /// signer's acceptance rule is tested in `sign::tests`.
    #[test]
    fn hand_built_values_decode_to_their_digits() {
        for total in [0, 224, 231, 232, 233, 240, 371] {
            let expected = summing_to(total);
            assert_eq!(digit_sum(&expected), total);
            for top in [false, true] {
                let words = words(top, &expected);
                assert_eq!(digits_from_words(&words), expected, "sum {total}");
                assert_eq!(sum_of_digits(&words), total, "sum {total}");
            }
        }
        for (digit, total) in [(0, 0), (7, 371)] {
            let words = words(false, &[digit; WOTS_CHAINS]);
            assert_eq!(digits_from_words(&words), [digit; WOTS_CHAINS]);
            assert_eq!(sum_of_digits(&words), total);
        }
        for chain in 0..WOTS_CHAINS {
            for digit in 0..8 {
                let mut expected = [0; WOTS_CHAINS];
                expected[chain] = digit;
                let words = words(false, &expected);
                assert_eq!(
                    digits_from_words(&words),
                    expected,
                    "chain {chain}, digit {digit}"
                );
                assert_eq!(sum_of_digits(&words), digit);
            }
        }
    }

    /// The verifier decodes the digest bytes with `bits`, the signer the words with
    /// `digits_from_words`; both give the same digits and leading bit for 2,000 counters.
    #[test]
    fn verifier_and_signer_decode_the_same_digits() {
        let hashes = Hashes::new(&[0x3e; 20]);
        let node = [0x91; 20];
        for (layer, index) in [(0, 0x1234_5678), (1, 0x00ab_cdef), (2, 0x1ff)] {
            let key = Position::new(layer, index);
            let search = DigitSearch::new(&hashes.pk_seed, key, &node);
            for counter in 0..2000u32 {
                let counter = counter.to_be_bytes();
                let (clear, sum, words) = search.try_counter(&counter);
                let (verifier_clear, verifier_digits) = digits(&hashes, key, &node, &counter);
                assert_eq!(
                    (clear, sum, digits_from_words(&words)),
                    (verifier_clear, digit_sum(&verifier_digits), verifier_digits)
                );
            }
        }
    }

    /// scheme-testing-15: chain(chain(x, 0, m), m, 7) = chain(x, 0, 7) for every m.
    #[test]
    fn chains_compose_at_every_step() {
        let hashes = Hashes::new(&[0x77; 20]);
        for (layer, index, chain_number) in [(0, 0x80u32, 0usize), (1, 0x1_0203, 26), (2, 5, 52)] {
            let key = Position::new(layer, index);
            let start = [index as u8 ^ 0x5c; 20];
            let end = chain(&hashes, key, chain_number, start, 0, 7);
            for m in 0..=7 {
                let middle = chain(&hashes, key, chain_number, start, 0, m);
                assert_eq!(
                    chain(&hashes, key, chain_number, middle, m, 7),
                    end,
                    "m {m}"
                );
            }
        }
    }
}
