//! Base-2 digits. The complete input including the counter fits one BLAKE2s block.
use super::hash::{Hashes, Kind, Node, Position};
use super::params::{N, WOTS_COUNTER_BYTES, WOTS_PERSONALIZATION};
use super::wots::Digits;
use crate::blake2_core::Blake2s;

const PREFIX: usize = 2 * N + 22;
const _: () = assert!(PREFIX + WOTS_COUNTER_BYTES <= 64);

struct DigitHash([u8; PREFIX]);

impl DigitHash {
    fn new(hashes: &Hashes, key: Position, message: &Node) -> Self {
        let mut prefix = [0; PREFIX];
        prefix[..N].copy_from_slice(&hashes.pk_seed);
        prefix[N..N + 22].copy_from_slice(&key.address(Kind::WotsChain, [key.leaf, 0, 0]));
        prefix[N + 22..].copy_from_slice(message);
        Self(prefix)
    }

    fn digest(&self, counter: &[u8]) -> [u8; 32] {
        #[cfg(feature = "trace")]
        super::trace::count_digits();
        // The prefix and the counter are the whole input: one block, which is also the last.
        let len = PREFIX + counter.len();
        let mut block = [0; 64];
        block[..PREFIX].copy_from_slice(&self.0);
        block[PREFIX..len].copy_from_slice(counter);
        let mut out = [0; 32];
        Blake2s::personalized(WOTS_PERSONALIZATION).finalize_into(&block[..len], &mut out);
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
    // There is no additional leading-zero predicate in this profile.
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
