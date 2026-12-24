//! The one-time signature that each hypertree layer uses to sign the root below it.
//!
//! This is WOTS+C from SPHINCS+C. A plain WOTS+ signature adds checksum chains, so that
//! raising any digit forces another one down. Here the digits are a hash of the signed node
//! and a counter, and a signature is valid only if they add up to a fixed sum. Raising one
//! digit then also forces another down, with no checksum chains and a 4-byte counter.
pub(crate) use super::digits::digits;
use super::hash::{Hashes, Kind, Node, Position, Reader};
use super::params::{N, WOTS_CHAINS, WOTS_COUNTER_BYTES, WOTS_DIGIT_SUM, WOTS_MAX_DIGIT};
pub(crate) type Digits = [u32; WOTS_CHAINS];

pub(crate) fn digit_sum(digits: &Digits) -> u32 {
    digits.iter().sum()
}

/// Advances one chain value from step `from` to step `to`.
pub(crate) fn chain(
    hashes: &Hashes,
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
    hashes: &Hashes,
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
    hashes: &Hashes,
    key: Position,
    digits: &Digits,
    signature: &mut Reader,
) -> Node {
    #[cfg(feature = "simd")]
    if crate::lanes::available() {
        let mut values = [[0; N]; WOTS_CHAINS];
        for value in values.iter_mut() {
            *value = signature.node();
        }
        chain_ends_in_lanes(hashes, key, digits, &mut values);
        return compress_endpoints(hashes, key, &values);
    }
    let mut endpoints = [[0; N]; WOTS_CHAINS];
    for index in 0..WOTS_CHAINS {
        endpoints[index] = chain(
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

/// Walks each chain value from step `digits[chain]` to the chain end in SIMD lanes: at each
/// step, every chain that has reached it takes that step, with the same hash at the same
/// address as [`chain`]. Allocates nothing.
#[cfg(feature = "simd")]
pub(crate) fn chain_ends_in_lanes(
    hashes: &Hashes,
    key: Position,
    digits: &Digits,
    values: &mut [Node; WOTS_CHAINS],
) {
    use super::hash::{truncate, write_input};
    let mut inputs = [[0; 64]; WOTS_CHAINS];
    let mut digests = [[0; 32]; WOTS_CHAINS];
    let mut chains = [0; WOTS_CHAINS];
    for step in 0..WOTS_MAX_DIGIT {
        let mut count = 0;
        for (chain, value) in values.iter().enumerate() {
            if digits[chain] <= step {
                let address = key.address(Kind::WotsChain, [key.leaf, chain as u32, step]);
                write_input(&mut inputs[count], &address, &[&value[..]]);
                chains[count] = chain;
                count += 1;
            }
        }
        hashes.f_many(&inputs[..count], &mut digests[..count]);
        for (&chain, digest) in chains[..count].iter().zip(&digests) {
            values[chain] = truncate(digest);
        }
    }
}

/// Recovers the one-time public key from a signature over `message`, or `None` when the
/// digits do not add up to the required sum.
pub(crate) fn public_key_from_signature(
    hashes: &Hashes,
    key: Position,
    message: &Node,
    signature: &mut Reader,
) -> Option<Node> {
    let (clear, digits) = digits(hashes, key, message, signature.take(WOTS_COUNTER_BYTES));
    if clear && digit_sum(&digits) == WOTS_DIGIT_SUM {
        Some(public_key_from_digits(hashes, key, &digits, signature))
    } else {
        None
    }
}
