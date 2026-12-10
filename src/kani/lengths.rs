//! `verify` rejects every wrong input length.
use crate::hash::MessageWithContext;
use crate::params::{PUBLIC_KEY_BYTES, SIGNATURE_BYTES};

/// The verifier after its length checks, as any answer. Only the length dispatch is checked by
/// `verify_rejects_bad_lengths`; `verify_no_panic` runs the real one.
fn verify_sized_any(
    _: &[u8; PUBLIC_KEY_BYTES],
    _: MessageWithContext,
    _: &[u8; SIGNATURE_BYTES],
) -> bool {
    kani::any()
}

/// `verify` returns false for every public key length other than 40, every signature length
/// other than 7,812 and every context longer than 255 bytes (ZIP 274 "Verification" and
/// 322-323). Lengths range over 0..=41, 0..=7,813 and 0..=257, around each limit.
#[kani::proof]
#[kani::unwind(24)]
#[kani::stub(crate::verify::verify_sized, verify_sized_any)]
fn verify_rejects_bad_lengths() {
    let public_key: [u8; 41] = kani::any();
    let signature = [0u8; 7813];
    let context = [0u8; 257];
    let message: [u8; 2] = kani::any();
    let (pk_len, sig_len, ctx_len): (usize, usize, usize) = (kani::any(), kani::any(), kani::any());
    kani::assume(pk_len <= 41 && sig_len <= 7813 && ctx_len <= 257);
    kani::assume(!(pk_len == 40 && sig_len == 7812 && ctx_len <= 255));
    let accepted = crate::verify(
        &public_key[..pk_len],
        &message,
        &context[..ctx_len],
        &signature[..sig_len],
    );
    assert!(!accepted);
    kani::cover!(
        pk_len == 40 && sig_len == 7812 && ctx_len == 256,
        "only the context too long"
    );
    kani::cover!(
        pk_len == 41 && sig_len == 7812 && ctx_len == 0,
        "only the key too long"
    );
    kani::cover!(
        pk_len == 40 && sig_len == 7811 && ctx_len == 255,
        "only the signature short"
    );
}
