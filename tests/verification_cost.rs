//! Isolate the global trace counters from other verification tests.
#![cfg(feature = "trace")]

use zpq_blake2_160::{trace, verify};

#[test]
fn only_public_key_lists_use_the_wide_tree_hash() {
    trace::reset();
    assert!(verify(
        include_bytes!("../vectors/pk.bin"),
        include_bytes!("../vectors/130.msg"),
        &[],
        include_bytes!("../vectors/130.sig"),
    ));
    let calls = trace::counts();
    assert_eq!(calls.h, 180 + 32);
    assert_eq!(calls.t, 1 + 3);
    // Each seeded hash compresses its own public seed block once.
    assert_eq!(1 + calls.f + calls.h + 2 * calls.digits, 654);
    assert_eq!(1 + calls.t_blocks + 2 * calls.message_digests, 33);
}

#[cfg(feature = "v2")]
#[test]
fn the_two_layer_verifier_has_the_same_cost_in_both_modes() {
    use zpq_blake2_160::v2;
    for record in [
        include_bytes!("../vectors/v2/regular-hinoki.bin"),
        include_bytes!("../vectors/v2/custody-hinoki.bin"),
    ] {
        let (pk, rest) = record.split_at(v2::PUBLIC_KEY_BYTES);
        let (message, signature) = rest.split_at(32);
        v2::trace::reset();
        assert!(v2::verify(pk, message, b"ZcashT", signature));
        let calls = v2::trace::counts();
        assert_eq!(calls.f, 16 + 2 * 53);
        assert_eq!(calls.h, 16 * 7 + 20);
        assert_eq!(calls.t, 1 + 2);
        // Seeded BLAKE2b lists use three blocks for the roots and 21 for each chain list.
        assert_eq!(calls.t_blocks, 3 + 2 * 21);
        assert_eq!(calls.digits, 2);
        // Count one prepared seed block per hash family and one block per digit hash.
        let short = 1 + calls.f + calls.h + calls.digits;
        let long = 1 + calls.t_blocks + 2 * calls.message_digests;
        assert_eq!((short, long), (257, 48));
    }
}
