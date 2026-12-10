//! The digit hash address.
use super::{any_position, spec};
use crate::hash::{Address, Hashes, Kind, Position};
use crate::wots::{chain, DigitSearch};
use core::sync::atomic::{AtomicU8, AtomicUsize, Ordering::Relaxed};

/// Records the arguments of every address built, and returns the spec encoding (which the
/// `address_encoding` harness proves the crate's encoder equals).
static TUPLES: [[AtomicU8; 22]; 2] = [const { [const { AtomicU8::new(0) }; 22] }; 2];
static TUPLE_COUNT: AtomicUsize = AtomicUsize::new(0);

fn address_recording(position: Position, kind: Kind, words: [u32; 3]) -> Address {
    let address = spec::address(
        position.layer as u8,
        u64::from(position.tree),
        kind as u8,
        words,
    );
    let i = TUPLE_COUNT.load(Relaxed);
    if i < 2 {
        for (slot, byte) in TUPLES[i].iter().zip(&address) {
            slot.store(*byte, Relaxed);
        }
        TUPLE_COUNT.store(i + 1, Relaxed);
    }
    address
}

fn recorded_tuple(i: usize) -> Address {
    core::array::from_fn(|b| TUPLES[i][b].load(Relaxed))
}

/// The digit hash address has the one-time key's layer and tree, type 0 and words (leaf, 0, 0)
/// (ZIP 274 "Digit hash"), and is the same address as step 0 of chain 0 ("Addresses"). That
/// sharing is by design: the two calls are separated only by the digit hash's personalization
/// and input length ("Rationale for the hash inputs"), which this harness does not check.
#[kani::proof]
#[kani::unwind(24)]
#[kani::stub(crate::hash::Hashes::new, crate::hash::kani_stubs::hashes_new)]
#[kani::stub(crate::hash::Hashes::f, crate::hash::kani_stubs::f)]
#[kani::stub(crate::hash::Position::address, address_recording)]
fn digit_hash_address() {
    let hashes = Hashes::new(&kani::any());
    let key = any_position();
    let _ = DigitSearch::new(&hashes.pk_seed, key, &[0; 20], &[0, 0]);
    let digit = recorded_tuple(0);
    assert_eq!(
        digit,
        spec::address(
            key.layer as u8,
            u64::from(key.tree),
            spec::TYPE_CHAIN,
            [key.leaf, 0, 0]
        )
    );
    let _ = chain(&hashes, key, 0, [0; 20], 0, 1);
    assert_eq!(TUPLE_COUNT.load(Relaxed), 2);
    assert_eq!(recorded_tuple(1), digit);
}
