//! Isolate the global trace counters from other verification tests.
#![cfg(feature = "trace")]

use zpq_blake2_160::params::{FORS_HEIGHT, FORS_PROOF_BYTES, FORS_TREES, N, WOTS_COUNTER_BYTES};
use zpq_blake2_160::{trace, verify};

/// A bottom-layer counter that fails the digit check stops verification there: the verifier
/// hashes the message digest, the FORS proofs and one digit hash, and walks no one-time chain.
#[test]
fn a_failed_digit_check_walks_no_chain() {
    let mut signature = include_bytes!("../vectors/130.sig").to_vec();
    let counter = N + FORS_TREES * FORS_PROOF_BYTES;
    signature[counter + WOTS_COUNTER_BYTES - 1] ^= 1;
    trace::reset();
    assert!(!verify(
        include_bytes!("../vectors/pk.bin"),
        include_bytes!("../vectors/130.msg"),
        &[],
        &signature,
    ));
    assert_eq!(
        trace::counts(),
        trace::Counts {
            f: FORS_TREES as u32,
            h: (FORS_TREES * FORS_HEIGHT) as u32,
            t: 1,
            t_blocks: 3,
            digits: 1,
            message_digests: 1,
        }
    );
}
