//! Kani stubs for the one-time-signature digit hash, compiled only under `cargo kani`. This is a
//! child module of `wots` because building a `DigitSearch` needs its private field.
#![allow(dead_code)]
use super::DigitSearch;
use crate::hash::{Node, Position};
use crate::params::WOTS_PERSONALIZATION;
use blake2::{digest::core_api::VariableOutputCore, Blake2sVarCore};
use core::sync::atomic::{AtomicU8, Ordering::Relaxed};

/// The digit hash output G, chosen by the harness.
static G: [AtomicU8; 32] = [const { AtomicU8::new(0) }; 32];

/// Sets the G that `digest_from_g` returns.
pub(crate) fn set_g(g: &[u8; 32]) {
    for (slot, byte) in G.iter().zip(g) {
        slot.store(*byte, Relaxed);
    }
}

/// `DigitSearch::new` without the BLAKE2s compression of the first block.
pub(crate) fn search_new(_: &Node, _: Position, _: &Node, _: &[u8]) -> DigitSearch {
    DigitSearch(Blake2sVarCore::new_with_params(
        &[],
        WOTS_PERSONALIZATION,
        0,
        32,
    ))
}

/// The digit hash returns the harness's G.
pub(crate) fn digest_from_g(_: &DigitSearch, _: &[u8]) -> [u8; 32] {
    core::array::from_fn(|b| G[b].load(Relaxed))
}
