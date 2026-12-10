//! `verify` does not panic.
use crate::hash::{Hashes, MessageDigest, Node, Position, Reader};

/// FORS recovery reduced to what `fors_addresses_and_layout` proves of it: it reads exactly
/// 3,960 bytes and returns a node.
fn fors_takes(_: &Hashes, _: &MessageDigest, signature: &mut Reader) -> Node {
    let _ = signature.take(18 * 220);
    kani::any()
}

/// One-time key recovery reduced to what `wots_gate` and `wots_chain_inputs` prove of it: it
/// reads the 4-byte counter, then either rejects or reads the 1,060 chain-value bytes.
fn wots_takes(_: &Hashes, _: Position, _: &Node, signature: &mut Reader) -> Option<Node> {
    let _ = signature.take(4);
    if kani::any() {
        let _ = signature.take(53 * 20);
        Some(kani::any())
    } else {
        None
    }
}

/// `verify` never panics for a 40-byte key, any 7,812-byte signature and any context of
/// 0..=255 bytes, with every hash output arbitrary and FORS and one-time-key recovery replaced
/// by their proved reads; a signature that reaches the end is consumed exactly (the crate's
/// `debug_assert!`), matching the layout of ZIP 274 "Encoding". This covers the length
/// dispatch, `message_digest` on any D, the reader offsets, the three layer loops and the real
/// `fold_path` with any H. The replaced parts are proved panic-free on their own:
/// `fors_addresses_and_layout`, `wots_gate`, `wots_chain_inputs`, `chain_steps`, `digit_values_*`.
#[kani::proof]
#[kani::unwind(60)]
#[kani::stub(crate::hash::message_hash, crate::hash::kani_stubs::message_hash_any)]
#[kani::stub(crate::hash::Hashes::new, crate::hash::kani_stubs::hashes_new)]
#[kani::stub(crate::hash::Hashes::h, crate::hash::kani_stubs::h_any)]
#[kani::stub(crate::fors::public_key_from_signature, fors_takes)]
#[kani::stub(crate::wots::public_key_from_signature, wots_takes)]
fn verify_no_panic() {
    let public_key: [u8; 40] = kani::any();
    let signature: [u8; 7812] = kani::any();
    let context = [0u8; 255];
    let ctx_len: usize = kani::any();
    kani::assume(ctx_len <= 255);
    let message: [u8; 2] = kani::any();
    let accepted = crate::verify(&public_key, &message, &context[..ctx_len], &signature);
    kani::cover!(accepted, "accepted");
    kani::cover!(!accepted, "rejected");
}
