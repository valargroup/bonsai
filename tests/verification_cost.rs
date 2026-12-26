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

#[cfg(feature = "lite")]
#[test]
fn the_two_layer_verifier_has_the_same_cost_in_both_modes() {
    use zpq_blake2_160::lite;
    for record in [
        include_bytes!("../vectors/lite/regular-hinoki.bin"),
        include_bytes!("../vectors/lite/custody-hinoki.bin"),
    ] {
        let (pk, rest) = record.split_at(lite::PUBLIC_KEY_BYTES);
        let (message, signature) = rest.split_at(32);
        lite::trace::reset();
        assert!(lite::verify(pk, message, b"ZcashT", signature));
        let calls = lite::trace::counts();
        assert_eq!(calls.h, 170 + 21);
        assert_eq!(calls.t, 1 + 2);
        assert_eq!(calls.digits, 2);
        // Count one prepared seed block per hash family and one block per digit hash.
        let short = 1 + calls.f + calls.h + calls.digits;
        let long = 1 + calls.t_blocks + 2 * calls.message_digests;
        assert_eq!(short + long, 365);
    }
}
