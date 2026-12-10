//! The one-time-key check and the chain inputs it passes on.
use super::any_position;
use super::spec;
use crate::hash::{Address, Hashes, Node, Position, Reader};
use crate::wots::{public_key_from_digits, public_key_from_signature, Digits};
use core::sync::atomic::{AtomicU8, AtomicUsize, Ordering::Relaxed};

/// The one-time-key result for a digit hash that the harness picks digit by digit.
static PICKED: [AtomicU8; 54] = [const { AtomicU8::new(0) }; 54];

/// `digits` as any leading-bit test and any digits of at most 7 (`digit_values_*` proves the
/// real ones are), recorded so the harness can compare.
fn digits_any(_: &Hashes, _: Position, _: &Node, counter: &[u8]) -> (bool, Digits) {
    assert_eq!(counter.len(), 4);
    let clear: bool = kani::any();
    let ds: Digits = kani::any();
    PICKED[53].store(clear as u8, Relaxed);
    for (slot, d) in PICKED.iter().zip(ds) {
        kani::assume(d <= 7);
        slot.store(d as u8, Relaxed);
    }
    (clear, ds)
}

fn picked() -> (bool, Digits) {
    (
        PICKED[53].load(Relaxed) == 1,
        core::array::from_fn(|i| u32::from(PICKED[i].load(Relaxed))),
    )
}

/// The chain recovery reduced to a reader that must hold exactly the 53 chain values.
fn public_key_from_digits_takes(
    _: &Hashes,
    _: Position,
    _: &Digits,
    signature: &mut Reader,
) -> Node {
    let _ = signature.take(53 * 20);
    kani::any()
}

/// The one-time key check accepts exactly when the leading bit is clear and the digit sum is
/// sigma = 232 (ZIP 274 "Digit hash" and "Verification"). The counter is the first 4 bytes, and on
/// rejection nothing past it is read.
#[kani::proof]
#[kani::unwind(60)]
#[kani::stub(crate::hash::Hashes::new, crate::hash::kani_stubs::hashes_new)]
#[kani::stub(crate::wots::digits, digits_any)]
#[kani::stub(crate::wots::public_key_from_digits, public_key_from_digits_takes)]
fn wots_gate() {
    let hashes = Hashes::new(&kani::any());
    let signature: [u8; 4 + 53 * 20] = kani::any();
    let mut reader = Reader(&signature);
    let result = public_key_from_signature(&hashes, any_position(), &kani::any(), &mut reader);
    let (clear, ds) = picked();
    let mut sum = 0;
    for d in ds {
        sum += d;
    }
    let accept = clear && sum == spec::DIGIT_SUM;
    assert_eq!(result.is_some(), accept);
    assert_eq!(reader.0.len(), if accept { 0 } else { 53 * 20 });
    kani::cover!(accept, "accepted");
    kani::cover!(clear && sum == 231, "one short");
}

/// The value the `chain_tag` stub returns: the chain value tagged with every argument, so a
/// wrong argument shows up as a different result.
fn chain_tag(key: Position, chain: usize, value: Node, from: u32, to: u32) -> Node {
    let mut out = value;
    out[0] ^= chain as u8;
    out[1] ^= from as u8;
    out[2] ^= to as u8;
    out[3] ^= key.layer as u8;
    for (i, b) in key.leaf.to_be_bytes().into_iter().enumerate() {
        out[4 + i] ^= b;
    }
    for (i, b) in key.tree.to_be_bytes().into_iter().enumerate() {
        out[8 + i] ^= b;
    }
    out
}

fn chain_stub(_: &Hashes, key: Position, chain: usize, value: Node, from: u32, to: u32) -> Node {
    chain_tag(key, chain, value, from, to)
}

/// Which T input the `t_pick` stub returns.
static PICK: AtomicUsize = AtomicUsize::new(0);

fn t_pick(_: &Hashes, _: Address, nodes: &[Node]) -> Node {
    assert_eq!(nodes.len(), 53);
    nodes[PICK.load(Relaxed)]
}

/// For any digits of at most 7 and any pick i, the i-th node T compresses is chain i advanced
/// from the i-th chain value (bytes [20i, 20i + 20) after the counter) from digit i to step 7
/// (ZIP 274 "Verification", layout 619-632), and exactly the 1,060 chain-value bytes are read.
/// `chain_steps` proves what `chain` does with those arguments; `address_roles` proves T's
/// address.
#[kani::proof]
#[kani::unwind(60)]
#[kani::stub(crate::hash::Hashes::new, crate::hash::kani_stubs::hashes_new)]
#[kani::stub(crate::hash::Hashes::t, t_pick)]
#[kani::stub(crate::wots::chain, chain_stub)]
fn wots_chain_inputs() {
    let hashes = Hashes::new(&kani::any());
    let key = any_position();
    let ds: Digits = kani::any();
    for d in ds {
        kani::assume(d <= 7);
    }
    let pick: usize = kani::any();
    kani::assume(pick < 53);
    PICK.store(pick, Relaxed);
    let signature: [u8; 53 * 20] = kani::any();
    let mut reader = Reader(&signature);
    let node = public_key_from_digits(&hashes, key, &ds, &mut reader);
    assert!(reader.0.is_empty());
    let value: Node = signature[20 * pick..20 * pick + 20].try_into().unwrap();
    assert_eq!(node, chain_tag(key, pick, value, ds[pick], 7));
}
