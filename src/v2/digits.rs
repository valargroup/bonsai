//! Base-2 digits. The complete input including the counter fits one BLAKE2s block.
use super::hash::{Hashes, Kind, Node, Position};
use super::params::{ADDRESS_BYTES, N, WOTS_COUNTER_BYTES, WOTS_PERSONALIZATION};
use super::wots::Digits;
use blake2::{
    digest::block_api::{Buffer, VariableOutputCore},
    Blake2sVarCore,
};

const PREFIX: usize = 2 * N + ADDRESS_BYTES;
const _: () = assert!(PREFIX + WOTS_COUNTER_BYTES <= 64);

struct DigitHash([u8; PREFIX]);

impl DigitHash {
    fn new(hashes: &Hashes, key: Position, message: &Node) -> Self {
        let mut prefix = [0; PREFIX];
        prefix[..N].copy_from_slice(&hashes.pk_seed);
        prefix[N..N + ADDRESS_BYTES]
            .copy_from_slice(&key.address(Kind::WotsChain, [key.leaf, 0, 0]));
        prefix[N + ADDRESS_BYTES..].copy_from_slice(message);
        Self(prefix)
    }

    fn digest(&self, counter: &[u8]) -> [u8; 32] {
        #[cfg(feature = "trace")]
        super::trace::count_digits();
        let mut state = Blake2sVarCore::new_with_params(&[], WOTS_PERSONALIZATION, 0, 32);
        let mut block = Buffer::<Blake2sVarCore>::new(&self.0);
        block.digest_blocks(counter, |_| unreachable!("one final block"));
        let mut out = [0; 32];
        state.finalize_variable_core(&mut block, (&mut out).into());
        out
    }
}

fn unpack(digest: &[u8; 32]) -> Digits {
    core::array::from_fn(|i| u32::from((digest[i / 8] >> (7 - i % 8)) & 1))
}

pub(crate) fn digits(
    hashes: &Hashes,
    key: Position,
    message: &Node,
    counter: &[u8],
) -> (bool, Digits) {
    // There is no additional leading-zero predicate in this version.
    (
        true,
        unpack(&DigitHash::new(hashes, key, message).digest(counter)),
    )
}

#[cfg(feature = "sign")]
pub(crate) fn find_counter(
    hashes: &Hashes,
    key: Position,
    message: &Node,
    sum_ok: impl Fn(bool, u32) -> bool,
) -> ([u8; WOTS_COUNTER_BYTES], Digits) {
    let hash = DigitHash::new(hashes, key, message);
    for counter in 0..=u32::MAX {
        let bytes = counter.to_be_bytes();
        let digest = hash.digest(&bytes);
        let sum = digest[..N].iter().map(|b| b.count_ones()).sum();
        if sum_ok(true, sum) {
            return (bytes, unpack(&digest));
        }
    }
    unreachable!("one-time counter exhausted")
}
