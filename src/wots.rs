//! The one-time signature that each hypertree layer uses to sign the root below it.
//!
//! This is WOTS+C from SPHINCS+C. A plain WOTS+ signature adds checksum chains, so that
//! raising any digit forces another one down. Here the digits are a hash of the signed node
//! and a counter, and a signature is valid only if they add up to a fixed sum. Raising one
//! digit then also forces another down, with no checksum chains and a 4-byte counter.
use crate::backend::Backend;
use crate::backend::State;
use crate::hash::{bits, Hashes, Kind, Node, Position, Reader};
use crate::params::{
    N, WOTS_CHAINS, WOTS_COUNTER_BYTES, WOTS_DIGIT_BITS, WOTS_DIGIT_SUM, WOTS_LABEL,
    WOTS_LEADING_ZERO_BITS, WOTS_MAX_DIGIT,
};

pub(crate) type Digits = [u32; WOTS_CHAINS];

/// The digit of every chain for a signed node and a counter. A signature may use them only
/// if [`digit_sum`] gives [`WOTS_DIGIT_SUM`].
pub(crate) fn digits<B: Backend>(
    hashes: &Hashes<B>,
    key: Position,
    message: &Node,
    counter: &[u8],
) -> (bool, Digits) {
    let digest = B::Short::new().hash(&[
        WOTS_LABEL,
        &hashes.pk_seed,
        &key.address(Kind::WotsChain, [key.leaf, 0, 0]),
        message,
        counter,
    ]);
    let digits = core::array::from_fn(|chain| {
        bits(
            &digest,
            WOTS_LEADING_ZERO_BITS + chain * WOTS_DIGIT_BITS,
            WOTS_DIGIT_BITS,
        )
    });
    (bits(&digest, 0, WOTS_LEADING_ZERO_BITS) == 0, digits)
}

pub(crate) fn digit_sum(digits: &Digits) -> u32 {
    digits.iter().sum()
}

/// Advances one chain value from step `from` to step `to`.
pub(crate) fn chain(
    hashes: &Hashes<impl Backend>,
    key: Position,
    chain: usize,
    mut value: Node,
    from: u32,
    to: u32,
) -> Node {
    for step in from..to {
        value = hashes.f(
            key.address(Kind::WotsChain, [key.leaf, chain as u32, step]),
            &value,
        );
    }
    value
}

pub(crate) fn compress_endpoints(
    hashes: &Hashes<impl Backend>,
    key: Position,
    endpoints: &[Node; WOTS_CHAINS],
) -> Node {
    hashes.t(
        key.address(Kind::WotsPublicKey, [key.leaf, 0, 0]),
        endpoints,
    )
}

/// Walks every chain value in `signature` to its end and returns the one-time public key
/// (a hypertree leaf). Does not check the digit sum.
pub(crate) fn public_key_from_digits(
    hashes: &Hashes<impl Backend>,
    key: Position,
    digits: &Digits,
    signature: &mut Reader,
) -> Node {
    #[cfg(all(feature = "ring-verifier", target_arch = "x86_64", target_os = "linux"))]
    if let Some(batch) = verifier_batch(&hashes.pk_seed) {
        let mut endpoints = core::array::from_fn(|_| signature.node());
        batched_endpoints(&batch, key, digits, &mut endpoints);
        return compress_endpoints(hashes, key, &endpoints);
    }
    let mut endpoints = [[0; N]; WOTS_CHAINS];
    for (index, endpoint) in endpoints.iter_mut().enumerate() {
        *endpoint = chain(
            hashes,
            key,
            index,
            signature.node(),
            digits[index],
            WOTS_MAX_DIGIT,
        );
    }
    compress_endpoints(hashes, key, &endpoints)
}

/// Recovers the one-time public key from a signature over `message`, or `None` when the
/// digits do not add up to the required sum.
pub(crate) fn public_key_from_signature(
    hashes: &Hashes<impl Backend>,
    key: Position,
    message: &Node,
    signature: &mut Reader,
) -> Option<Node> {
    let (clear, digits) = digits(hashes, key, message, signature.take(WOTS_COUNTER_BYTES));
    (clear && digit_sum(&digits) == WOTS_DIGIT_SUM)
        .then(|| public_key_from_digits(hashes, key, &digits, signature))
}

#[cfg(all(feature = "ring-verifier", target_arch = "x86_64", target_os = "linux"))]
fn verifier_batch(seed: &Node) -> Option<bonsai_sha256x8::Batch> {
    if !bonsai_sha256x8::Batch::preferred() {
        return None;
    }
    let mut prefix = [0; 64];
    prefix[..N].copy_from_slice(seed);
    bonsai_sha256x8::Batch::new(&prefix)
}

/// At step s, only chains with starting digit <= s still require this hash.
/// Gather up to eight such chains and scatter the outputs to their original slots.
#[cfg(all(feature = "ring-verifier", target_arch = "x86_64", target_os = "linux"))]
fn batched_endpoints(
    batch: &bonsai_sha256x8::Batch,
    key: Position,
    digits: &Digits,
    endpoints: &mut [Node; WOTS_CHAINS],
) {
    for step in 0..WOTS_MAX_DIGIT {
        let mut active = (0..WOTS_CHAINS).filter(|&i| digits[i] <= step);
        loop {
            let mut indices = [0; 8];
            let mut tails = [[0; 42]; 8];
            let mut count = 0;
            for (lane, index) in active.by_ref().take(8).enumerate() {
                let address = key.address(Kind::WotsChain, [key.leaf, index as u32, step]);
                tails[lane][..22].copy_from_slice(&address);
                tails[lane][22..].copy_from_slice(&endpoints[index]);
                indices[lane] = index;
                count += 1;
            }
            if count == 0 {
                break;
            }
            let outputs = batch.hash(&tails);
            for lane in 0..count {
                endpoints[indices[lane]].copy_from_slice(&outputs[lane][..N]);
            }
        }
    }
}

#[cfg(all(
    test,
    feature = "ring-verifier",
    target_arch = "x86_64",
    target_os = "linux"
))]
#[test]
fn batched_endpoints_match_individual_chains() {
    use crate::backend::Verifier;
    let seed = [0x6b; N];
    let hashes = Hashes::<Verifier>::new(&seed);
    let mut prefix = [0; 64];
    prefix[..N].copy_from_slice(&seed);
    let Some(batch) = bonsai_sha256x8::Batch::new(&prefix) else {
        return;
    };
    let key = Position::new(1, 1234567);
    for offset in 0..=WOTS_MAX_DIGIT {
        let digits = core::array::from_fn(|i| (i as u32 + offset) % (WOTS_MAX_DIGIT + 1));
        let mut endpoints = core::array::from_fn(|i| [i as u8; N]);
        let expected = core::array::from_fn(|i| {
            chain(&hashes, key, i, endpoints[i], digits[i], WOTS_MAX_DIGIT)
        });
        batched_endpoints(&batch, key, &digits, &mut endpoints);
        assert_eq!(endpoints, expected);
    }
}
