import Extracted.Funs
import Refinement.Bytes
import BonsaiSpec.Concrete.Scheme
import Refinement.Verify

/-!
# The refinement theorems

The refinement statements of the Rust code against the specification of `BonsaiSpec/`, each a
definition `… : Prop`. The first is `VerifyRefines`, for the verifier. It compares two functions
on the same four byte strings:

- `zpq_blake2_160.verify.verify`, the Lean model of `verify` in `src/verify.rs` that Aeneas
  generates (`Extracted/Funs.lean`);
- `BonsaiSpec.Concrete.verify`, the verifier of the specification with BLAKE2
  (`BonsaiSpec/Concrete/Scheme.lean`).

What the statement says about the Rust code rests on three things outside it: Charon and Aeneas
translate the Rust functions faithfully, the definitions of `Extracted/TypesExternal.lean` and
`Extracted/FunsExternal.lean` describe the functions that the translation leaves opaque, and
`ofSlice` of `Refinement/Bytes.lean` reads a Rust byte slice as the same bytes.

After each statement comes the theorem that the development releases about it, with a proof of
one line that names the theorem that carries the proof: `verify_refines`, proven by `verify_eq` of
`Refinement/Verify.lean`. This file imports the proofs, so the theorem of the proof states the
equation of `VerifyRefines` written out. `Audit.lean` checks each released theorem with `#release`:
its type is a statement of this file, it has no hypotheses of its own, and it depends on no axiom
other than `propext`, `Classical.choice` and `Quot.sound`.
-/

namespace Refinement

open Aeneas.Std (U8 Slice Result)
open Refinement.Bytes

/-- The Rust verifier returns the specification's verdict on every input.

The Rust function is `verify(public_key, message, context, signature)` and the specification's
is `verify pk ctx M sig`: the message and the context come in the other order. Each of the four
arguments is a byte slice of any length.

A model returns `ok v`, fails (a panic, which includes an arithmetic overflow, an index out of
bounds and a failed `debug_assert!`) or diverges. The equation says that the model returns
`ok`, so the Rust verifier does none of these, and that its result is the specification's. -/
def VerifyRefines : Prop :=
  ∀ pk m ctx sig : Slice U8,
    zpq_blake2_160.verify.verify pk m ctx sig =
      Result.ok (BonsaiSpec.Concrete.verify (ofSlice pk) (ofSlice ctx) (ofSlice m) (ofSlice sig))

/-- **Refinement of the verifier.** The Rust verifier returns the specification's verdict on every
input, and does not panic, overflow or diverge. The proof is `verify_eq` of
`Refinement/Verify.lean`. -/
theorem verify_refines : VerifyRefines := verify_eq

end Refinement
