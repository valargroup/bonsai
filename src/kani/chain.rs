//! One-time-signature chain steps.
use super::{any_position, spec};
use crate::hash::kani_stubs::mix_f;
use crate::hash::{Hashes, Node};
use crate::params::WOTS_MAX_DIGIT;
use crate::wots;

/// A chain value with digit d is advanced exactly 7 - d steps, numbered d to 6, at type 0
/// words (leaf, chain, step), each fed the previous output (ZIP 274 "Verification"), for every
/// digit 0..=7 and with the F stand-in. The verifier calls `chain(.., digit, WOTS_MAX_DIGIT)`.
#[kani::proof]
#[kani::unwind(24)]
#[kani::stub(crate::hash::Hashes::new, crate::hash::kani_stubs::hashes_new)]
#[kani::stub(crate::hash::Hashes::f, crate::hash::kani_stubs::f)]
fn chain_steps() {
    assert_eq!(WOTS_MAX_DIGIT, 7);
    let hashes = Hashes::new(&kani::any());
    let key = any_position();
    let chain: usize = kani::any();
    kani::assume(chain < 53);
    let value: Node = kani::any();
    for digit in 0..=7u32 {
        let end = wots::chain(&hashes, key, chain, value, digit, WOTS_MAX_DIGIT);
        let mut v = value;
        for step in digit..7 {
            let address = spec::address(
                key.layer as u8,
                u64::from(key.tree),
                spec::TYPE_CHAIN,
                [key.leaf, chain as u32, step],
            );
            v = mix_f(&address, &v);
        }
        assert_eq!(end, v);
    }
}
