//! Kani proofs (bounded model checking) for the small functions on the verification path.
//! Compiled only under `cargo kani`, which sets `cfg(kani)`; see `kani/README.md`. Each harness
//! checks the crate against `spec`, which is written from draft ZIP 274 rather than from the
//! code. The BLAKE2 stubs live in `hash::kani_stubs` and `wots::kani_stubs`.
pub(crate) mod spec;

mod position;
mod verify_no_panic;

use crate::hash::Position;

/// Any position in one of the three layers.
pub(crate) fn any_position() -> Position {
    let layer: usize = kani::any();
    kani::assume(layer < 3);
    Position {
        layer,
        tree: kani::any(),
        leaf: kani::any(),
    }
}
