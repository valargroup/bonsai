import Refinement.Core

/-!
# The functions of `core` that the signer adds, and the signature buffer

Lemmas about the functions of `core` that the signer of `src/common/sign.rs` calls, in the instances
that it uses, and about `sign::append`, which writes each field of a signature.

- `then_some_eq`, `bitand_ref_eq` and `as_ref_eq`: `bool::then_some`, `&u32 & u32` and
  `Option::as_ref`, which `scripts/extract.sh` translates from their Rust source.
- `find_map_u16_spec`: the default `Iterator::find_map` of `Extracted/FunsExternal.lean` over
  `0..=hi` of `u16` returns the first `Some` of the closure, or `None` when there is none. The
  counter search of `SigningKey::wots_sign` is two such calls, one inside the other.
- `append_spec`: `sign::append` writes a field to the front of the part of the buffer that is not
  written yet, with `split_off_mut`, and leaves the rest. `Writer` states what the backward
  function of the buffer gives back, and `Writer.comp` composes two writes in order.
-/

namespace Refinement

open Aeneas Aeneas.Std Result ControlFlow
open zpq_blake2_160

/-! ## Translated functions of `core` -/

/-- `bool::then_some` gives `Some(t)` for `true` and `None` for `false`. -/
theorem then_some_eq {T : Type} (b : Bool) (t : T) :
    core.bool.Bool.then_some b t = ok (if b then some t else none) := by
  unfold core.bool.Bool.then_some
  cases b <;> simp

/-- `&u32 & u32` is the bitwise and. -/
theorem bitand_ref_eq (a b : U32) :
    Shared0U32.Insts.CoreOpsBitBitAndU32U32.bitand a b = ok (a &&& b) := by
  unfold Shared0U32.Insts.CoreOpsBitBitAndU32U32.bitand
  have h : b &&& a = a &&& b := by
    apply (UScalar.eq_equiv_bv_eq _ _).mpr
    simp [BitVec.and_comm]
  simp [h]

/-- `Option::as_ref` gives the option of the reference, which is the option in the model. -/
theorem as_ref_eq {T : Type} (o : Option T) : core.option.Option.as_ref o = ok o := by
  unfold core.option.Option.as_ref
  cases o <;> simp

/-! ## `find_map` -/

/-- `find_map` over `0..=hi` of `u16`, for a closure that keeps its state and whose result at `x`
satisfies `P x`: the result is the first `Some`, at an element before which every result is
`None`, or `None` when every result is `None`. -/
theorem find_map_u16_spec {B F : Type} (inst : core.ops.function.FnMut F U16 (Option B))
    (f : F) (P : Nat → Option B → Prop) (hi : U16)
    (hP : ∀ x : U16, x.val ≤ hi.val → inst.call_mut f x ⦃ r f' => P x.val r ∧ f' = f ⦄) :
    core.iter.traits.iterator.Iterator.find_map.default
      (core.ops.range.RangeInclusive.Insts.CoreIterTraitsIteratorIterator
        core.iter.range.StepU16) inst
      ({ start := 0#u16, «end» := hi, exhausted := false } : core.ops.range.RangeInclusive U16) f
      ⦃ o _ =>
        (∀ b, o = some b → ∃ n ≤ hi.val, P n (some b) ∧ ∀ m < n, P m none) ∧
        (o = none → ∀ n ≤ hi.val, P n none) ⦄ := by
  unfold core.iter.traits.iterator.Iterator.find_map.default
  apply loop.spec_decr_nat
    (measure := fun (q : core.ops.range.RangeInclusive U16 × F) =>
      hi.val - q.1.start.val + (if q.1.exhausted then 0 else 1))
    (inv := fun (q : core.ops.range.RangeInclusive U16 × F) =>
      q.1.end = hi ∧ q.2 = f ∧ q.1.start.val ≤ hi.val ∧
      (∀ m < q.1.start.val, P m none) ∧ (q.1.exhausted = true → ∀ m ≤ hi.val, P m none))
  · rintro ⟨it, f'⟩ ⟨hend, rfl, hle, hbelow, hex⟩
    simp only at hend hle hbelow hex ⊢
    subst hend
    step as ⟨o, iter1, o_post⟩
    by_cases hexh : it.exhausted = true
    · simp only [hexh, true_or, ↓reduceIte] at o_post
      obtain ⟨rfl, rfl⟩ := o_post
      simp only [WP.spec_ok]
      exact ⟨fun b hb => by simp at hb, fun _ => hex hexh⟩
    · have hne : ¬ (it.exhausted = true ∨ it.end.val < it.start.val) := by
        intro h; rcases h with h | h
        · exact hexh h
        · omega
      simp only [hne, ↓reduceIte] at o_post
      by_cases hlt : it.start.val < it.end.val
      · simp only [hlt, ↓reduceIte] at o_post
        obtain ⟨rfl, hst, hend', hex'⟩ := o_post
        simp only
        step with hP it.start hle as ⟨r, f1, hr, hf1⟩
        subst hf1
        cases r with
        | some b =>
          simp only [WP.spec_ok]
          exact ⟨fun b' hb' => ⟨it.start.val, hle, by simp at hb'; subst hb'; exact hr, hbelow⟩,
            fun h => by simp at h⟩
        | none =>
          simp only [WP.spec_ok]
          refine ⟨hend', trivial, by omega, ?_, ?_, ?_⟩
          · intro m hm
            by_cases hme : m = it.start.val
            · subst hme; exact hr
            · exact hbelow m (by omega)
          · intro h; rw [hex'] at h; cases h
          · simp [hex', hexh]; omega
      · simp only [hlt, ↓reduceIte] at o_post
        obtain ⟨rfl, hst, hend', hex'⟩ := o_post
        have hse : it.start.val = it.end.val := by omega
        simp only
        step with hP it.start hle as ⟨r, f1, hr, hf1⟩
        subst hf1
        cases r with
        | some b =>
          simp only [WP.spec_ok]
          exact ⟨fun b' hb' => ⟨it.start.val, hle, by simp at hb'; subst hb'; exact hr, hbelow⟩,
            fun h => by simp at h⟩
        | none =>
          simp only [WP.spec_ok]
          refine ⟨hend', trivial, by rw [hst]; exact hle, ?_, ?_, ?_⟩
          · intro m hm
            rw [hst] at hm
            exact hbelow m hm
          · intro _ m hm
            by_cases hme : m = it.start.val
            · subst hme; exact hr
            · exact hbelow m (by omega)
          · simp [hex', hexh, hst]
  · exact ⟨rfl, rfl, by simp, by simp, by simp⟩

/-! ## The signature buffer -/

/-- A backward function of the signature buffer: from a final value of `n` bytes of the part not
yet written, `back` gives the bytes `w` followed by that value. -/
def Writer (back : Slice U8 → Slice U8) (w : List U8) (n : Nat) : Prop :=
  ∀ s : Slice U8, s.length = n → (back s).val = w ++ s.val

/-- The identity writes nothing. -/
theorem Writer.id (n : Nat) : Writer (fun s => s) [] n := fun _ _ => rfl

/-- Two writers in sequence write their bytes in order. -/
theorem Writer.comp {f g : Slice U8 → Slice U8} {w w' : List U8} {n : Nat}
    (hf : Writer f w (w'.length + n)) (hg : Writer g w' n) :
    Writer (fun s => f (g s)) (w ++ w') n := by
  intro s hs
  have h1 := hg s hs
  rw [hf (g s) (by simp [Slice.length, h1]; exact hs), h1, List.append_assoc]

/-- `sign::append` writes `field` to the front of `out` and leaves the rest, for a field that
fits. -/
theorem append_spec (out field : Slice U8) (h : field.length ≤ out.length) :
    sign.append out field ⦃ out1 back =>
      out1.length = out.length - field.length ∧ Writer back field.val out1.length ⦄ := by
  unfold sign.append core.slice.Slice.split_off_mut
  have h' : field.val.length ≤ out.val.length := h
  have hlen : (Slice.from (List.take field.val.length out.val) (by scalar_tac) : Slice U8).len =
      field.len := by
    apply UScalar.eq_of_val_eq
    simp [h']
  simp only [core.ops.range.RangeTo.Insts.CoreOpsRangeOneSidedRange.bound, bind_ok]
  simp [h', core.slice.Slice.copy_from_slice, Writer, hlen]
  intro s hs
  simp [hs]

end Refinement
