import Refinement.Extracted.Simd.Funs
import Refinement.Verify

/-!
# The public verifier with the SIMD feature

The length checks precede both calls to `lanes::available`. Reduce the remaining
comparison to the two fixed-size verifiers, using the scalar refinement theorem
for the connection to the specification. No well-formedness of the contents
of the signature or the public key is assumed.
-/

namespace Refinement.Simd

open Aeneas Aeneas.Std Result
open Refinement.Bytes
open zpq_blake2_160.Simd

/-- On either dispatch outcome, an incorrect key or signature length or an
overlong context returns false without a modeled panic or divergence. -/
theorem reject_bad_lengths (d : Dispatch) (pk msg ctx sig : Slice U8)
    (bad : pk.length ≠ 40 ∨ ¬ ctx.length ≤ 255 ∨ sig.length ≠ 7812) :
    @verify.verify d pk msg ctx sig = ok false := by
  unfold verify.verify core.array.TryFromSharedArraySlice.try_from
  rw [MessageWithContext.new_eq]
  by_cases hp : pk.len = 40#usize <;> by_cases hc : ctx.length ≤ 255 <;>
    by_cases hs : sig.len = 7812#usize <;>
    simp only [hp, hc, hs, ↓reduceDIte, ↓reduceIte, bind_ok]
  rcases bad with h | h | h <;> scalar_tac

/-- It suffices to compare the fixed-size verifiers. This implication leaves
the FORS and WOTS computations inside the hypothesis. -/
theorem verify_of_sized_eq (d : Dispatch)
    (sized : ∀ (pk : Std.Array U8 40#usize) (mwc : zpq_blake2_160.hash.MessageWithContext)
        (sig : Std.Array U8 7812#usize),
      @verify.verify_sized d pk mwc sig =
        zpq_blake2_160.verify.verify_sized pk mwc sig)
    (pk msg ctx sig : Slice U8) :
    @verify.verify d pk msg ctx sig =
      ok (BonsaiSpec.Concrete.verify (ofSlice pk) (ofSlice ctx) (ofSlice msg) (ofSlice sig)) := by
  rw [← Refinement.verify_eq]
  unfold verify.verify zpq_blake2_160.verify.verify
  simp only [sized]
  rfl

end Refinement.Simd
