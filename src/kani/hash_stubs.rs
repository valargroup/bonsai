//! Kani stubs for the BLAKE2 calls in `hash.rs`, compiled only under `cargo kani`. This is a
//! child module of `hash` because building a `Hashes` needs its private fields.
//!
//! The `_any` stubs return a nondeterministic value, so a property proved with them holds for
//! every possible hash output. The `mix` stubs are fixed stand-ins (see `mix_address`). Neither
//! checks BLAKE2 itself or the byte layout of a hash input after its address.
use super::{Address, Hashes, MessageWithContext, Node};
use crate::params::PUBLIC_KEY_BYTES;

/// `Hashes::new` without the seed-block compressions.
pub(crate) fn hashes_new(pk_seed: &Node) -> Hashes {
    Hashes {
        pk_seed: *pk_seed,
        short: Default::default(),
        long: Default::default(),
    }
}

pub(crate) fn f_any(_: &Hashes, _: Address, _: &Node) -> Node {
    kani::any()
}

pub(crate) fn h_any(_: &Hashes, _: Address, _: &Node, _: &Node) -> Node {
    kani::any()
}

pub(crate) fn t_any(_: &Hashes, _: Address, _: &[Node]) -> Node {
    kani::any()
}

/// Fixed stand-ins for F, H and T: cheap XOR-and-rotate mixes of the address and every input
/// byte, sensitive to input order. A harness compares the crate against the spec's computation
/// with the same stand-ins, so it shows the crate feeds each hash the spec's address and
/// inputs in the spec's order, for this stand-in. These mixes are linear, so an address or
/// input difference that falls in a mix's kernel would go unnoticed; the planted bugs show
/// the ones that matter here are caught.
pub(crate) fn mix_address(address: &Address) -> Node {
    core::array::from_fn(|k| address[k] ^ address[k + 2].rotate_left(3))
}

pub(crate) fn mix_f(address: &Address, value: &Node) -> Node {
    let a = mix_address(address);
    core::array::from_fn(|k| a[k] ^ value[k].rotate_left(1) ^ 0x5a)
}

pub(crate) fn mix_h(address: &Address, left: &Node, right: &Node) -> Node {
    let a = mix_address(address);
    core::array::from_fn(|k| a[k] ^ left[k] ^ right[(k + 1) % 20].rotate_left(2))
}

pub(crate) fn mix_t(address: &Address, nodes: &[Node]) -> Node {
    let mut out = mix_address(address);
    for (n, node) in nodes.iter().enumerate() {
        for (k, byte) in node.iter().enumerate() {
            out[(k + n) % 20] ^= byte.rotate_left((n % 7 + 1) as u32);
        }
    }
    out
}

/// T that depends on the address only, for checking which address T is called with.
pub(crate) fn t_address_only(_: &Hashes, address: Address, _: &[Node]) -> Node {
    mix_address(&address)
}

pub(crate) fn f(_: &Hashes, address: Address, value: &Node) -> Node {
    mix_f(&address, value)
}

pub(crate) fn h(_: &Hashes, address: Address, left: &Node, right: &Node) -> Node {
    mix_h(&address, left, right)
}

pub(crate) fn t(_: &Hashes, address: Address, nodes: &[Node]) -> Node {
    mix_t(&address, nodes)
}

/// The message hash D as any 64 bytes.
pub(crate) fn message_hash_any(
    _: &Node,
    _: &[u8; PUBLIC_KEY_BYTES],
    _: MessageWithContext,
) -> [u8; 64] {
    kani::any()
}

/// The message hash D as the randomizer, the public key and the first four context bytes, in
/// that order. A harness picks any 64-byte D by picking those inputs.
pub(crate) fn message_hash_from_inputs(
    randomizer: &Node,
    public_key: &[u8; PUBLIC_KEY_BYTES],
    message_with_context: MessageWithContext,
) -> [u8; 64] {
    let [_, context, _] = message_with_context.parts_in_order();
    let mut d = [0u8; 64];
    d[..20].copy_from_slice(randomizer);
    d[20..60].copy_from_slice(public_key);
    d[60..64].copy_from_slice(&context[..4]);
    d
}
