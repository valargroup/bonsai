//! Reading the one-time-signature digits and their sum from the digit hash.
//!
//! Together these give the digit check of ZIP 274 "Digit hash": `digits` returns the spec's
//! digit i for every i (six chain ranges, split so each finishes quickly) and the spec's
//! leading-bit test, and ignores bytes 20..32 of the BLAKE2s output; `digit_sum` is the exact
//! sum, at most 371, without overflow.
use super::{any_position, spec};
use crate::hash::Hashes;
use crate::wots::kani_stubs::set_g;
use crate::wots::{digit_sum, digits};

fn spec_digit(g: &[u8; 32], i: usize) -> u32 {
    // ZIP 274 "Digit hash": m_i is bits [1 + 3i, 4 + 3i) of G.
    spec::int_from_bits(g, 1 + 3 * i, 3) as u32
}

/// `digits` gives digit i = bits [1 + 3i, 4 + 3i) of G (ZIP 274 "Digit hash"), at most 7,
/// for every i in `range` and any G.
fn digit_values(range: core::ops::Range<usize>) {
    let g: [u8; 32] = kani::any();
    set_g(&g);
    let hashes = Hashes::new(&kani::any());
    let (_, read) = digits(
        &hashes,
        any_position(),
        &kani::any(),
        &kani::any::<[u8; 4]>(),
    );
    for i in range {
        assert_eq!(read[i], spec_digit(&g, i));
        assert!(read[i] <= 7);
    }
}

macro_rules! digit_values_harness {
    ($name:ident, $lo:expr, $hi:expr) => {
        #[kani::proof]
        #[kani::unwind(60)]
        #[kani::stub(crate::hash::Hashes::new, crate::hash::kani_stubs::hashes_new)]
        #[kani::stub(crate::wots::DigitSearch::new, crate::wots::kani_stubs::search_new)]
        #[kani::stub(
            crate::wots::DigitSearch::digest,
            crate::wots::kani_stubs::digest_from_g
        )]
        fn $name() {
            digit_values($lo..$hi);
        }
    };
}
digit_values_harness!(digit_values_00_09, 0, 9);
digit_values_harness!(digit_values_09_18, 9, 18);
digit_values_harness!(digit_values_18_27, 18, 27);
digit_values_harness!(digit_values_27_36, 27, 36);
digit_values_harness!(digit_values_36_45, 36, 45);
digit_values_harness!(digit_values_45_53, 45, 53);

/// `digits` reports bit 0 of G clear exactly when it is (ZIP 274 "Digit hash"), and its result does
/// not depend on bytes 20..32 of the BLAKE2s output (outside first20, "Digit hash").
#[kani::proof]
#[kani::unwind(60)]
#[kani::stub(crate::hash::Hashes::new, crate::hash::kani_stubs::hashes_new)]
#[kani::stub(crate::wots::DigitSearch::new, crate::wots::kani_stubs::search_new)]
#[kani::stub(
    crate::wots::DigitSearch::digest,
    crate::wots::kani_stubs::digest_from_g
)]
fn digit_leading_bit_and_tail() {
    let g: [u8; 32] = kani::any();
    set_g(&g);
    let hashes = Hashes::new(&kani::any());
    let (key, message, counter) = (any_position(), kani::any(), kani::any::<[u8; 4]>());
    let (clear, read) = digits(&hashes, key, &message, &counter);
    assert_eq!(clear, spec::int_from_bits(&g, 0, 1) == 0);
    let mut tail = g;
    for byte in &mut tail[20..] {
        *byte = kani::any();
    }
    set_g(&tail);
    let (clear_again, read_again) = digits(&hashes, key, &message, &counter);
    assert_eq!(clear, clear_again);
    // Element by element: one 212-byte array comparison would need a memcmp unwind of 213.
    for i in 0..53 {
        assert_eq!(read[i], read_again[i]);
    }
    kani::cover!(!clear, "leading bit set");
}

/// For any 53 digits of at most 7, `digit_sum` is their exact sum and at most 371; Kani's
/// overflow checks show the addition cannot wrap. Together with `digit_values_*` this makes
/// `digit_sum(digits(G))` the spec's digit sum of G.
#[kani::proof]
#[kani::unwind(60)]
fn digit_sum_exact() {
    let ds: [u32; 53] = kani::any();
    let mut sum = 0u32;
    for d in ds {
        kani::assume(d <= 7);
        sum += d;
    }
    assert_eq!(digit_sum(&ds), sum);
    assert!(sum <= 371);
    kani::cover!(sum == 232, "the required sum");
}
