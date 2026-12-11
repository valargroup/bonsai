import Extracted.Funs
import Refinement.Convert

/-!
# The functions of `core` that the model defines

Lemmas about the functions of `core` that `Extracted/FunsExternal.lean` defines, in the
instances that the verifier uses.
-/

namespace Refinement

open Aeneas Aeneas.Std Result ControlFlow
open zpq_blake2_160

/-- `Iterator::fold` over a range of `usize`: an invariant `inv i acc f` that holds at the start
and that each call of the closure carries from `i` to `i + 1` holds at the end. -/
theorem fold_range_spec {B F : Type} (inst : core.ops.function.FnMut F (B × Usize) B)
    (lo hi : Usize) (init : B) (f : F) (inv : Nat → B → F → Prop)
    (hle : lo.val ≤ hi.val) (h0 : inv lo.val init f)
    (hstep : ∀ (i : Usize) (b : B) (g : F), lo.val ≤ i.val → i.val < hi.val → inv i.val b g →
      inst.call_mut g (b, i) ⦃ b' g' => inv (i.val + 1) b' g' ⦄) :
    core.iter.traits.iterator.Iterator.fold.default
      (core.iter.traits.iterator.IteratorRange core.iter.range.StepUsize) inst
      { start := lo, «end» := hi } init f ⦃ r => ∃ g, inv hi.val r g ⦄ := by
  unfold core.iter.traits.iterator.Iterator.fold.default
  apply loop.spec_decr_nat
    (measure := fun (p : core.ops.range.Range Usize × B × F) => hi.val - p.1.start.val)
    (inv := fun (p : core.ops.range.Range Usize × B × F) =>
      p.1.end = hi ∧ lo.val ≤ p.1.start.val ∧ p.1.start.val ≤ hi.val ∧
        inv p.1.start.val p.2.1 p.2.2)
  · rintro ⟨iter, b, g⟩ ⟨hend, hlo, hhi, hinv⟩
    simp only at hend hlo hhi hinv ⊢
    step
    by_cases hlt : iter.start.val < iter.end.val
    · simp only [hlt, ↓reduceIte] at o_post
      obtain ⟨rfl, hst⟩ := o_post
      apply WP.spec_bind (hstep iter.start b g hlo (by scalar_tac) hinv)
      rintro ⟨b', g'⟩ hb
      simp only [uncurry, WP.spec_ok]
      exact ⟨by simp_all, by scalar_tac, by scalar_tac, by simpa [hst] using hb, by scalar_tac⟩
    · simp only [hlt, ↓reduceIte] at o_post
      obtain ⟨rfl, hst⟩ := o_post
      simp only [WP.spec_ok]
      have : iter.start.val = hi.val := by scalar_tac
      exact ⟨g, this ▸ hinv⟩
  · exact ⟨rfl, Nat.le_refl _, hle, h0⟩

/-- The sum of a slice of `u32` whose mathematical sum fits a `u32`: `u32: Sum<&u32>` on the
iterator of the slice. -/
theorem sum_slice_spec (s : Slice U32) (hb : (s.val.map (·.val)).sum ≤ U32.max) :
    U32.Insts.CoreIterTraitsAccumSumSharedAU32.sum
      (core.iter.traits.iterator.IteratorSliceIter U32) (⟨s, 0⟩ : core.slice.iter.Iter U32)
      ⦃ r => r.val = (s.val.map (·.val)).sum ⦄ := by
  unfold U32.Insts.CoreIterTraitsAccumSumSharedAU32.sum
  apply loop.spec_decr_nat
    (measure := fun (p : core.slice.iter.Iter U32 × U32) => s.val.length - p.1.i)
    (inv := fun (p : core.slice.iter.Iter U32 × U32) =>
      p.1.slice = s ∧ p.1.i ≤ s.val.length ∧
        p.2.val = ((s.val.map (·.val)).take p.1.i).sum)
  · rintro ⟨it, acc⟩ ⟨hs, hi, hacc⟩
    simp only at hs hi hacc ⊢
    subst hs
    simp only [core.slice.iter.IteratorSliceIter.next]
    by_cases hlt : it.i < it.slice.len
    · have hlt' : it.i < (it.slice.val.map (·.val)).length := by simp; scalar_tac
      have hsum := List.sum_take_succ (it.slice.val.map (·.val)) it.i hlt'
      have hle : ((it.slice.val.map (·.val)).take (it.i + 1)).sum ≤
          (it.slice.val.map (·.val)).sum :=
        (List.take_sublist _ _).sum_le_sum (fun _ _ => Nat.zero_le _)
      have hx : (it.slice[it.i]'hlt).val = (it.slice.val.map (·.val))[it.i]'hlt' := by
        rw [List.getElem_map]; rfl
      simp only [hlt, ↓reduceDIte, bind_ok]
      step
      refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      rw [hsum, ← hacc, ← hx]; scalar_tac
    · have : it.i = (it.slice.val.map (·.val)).length := by simp; scalar_tac
      simp only [hlt, ↓reduceDIte, bind_ok]
      simp only [uncurry, WP.spec_ok]
      rw [hacc, this, List.take_length]
  · exact ⟨rfl, Nat.zero_le _, by simp⟩

/-- `RangeFrom<u32>::next` returns the start and advances it by one, when the start is not the
largest `u32`. -/
theorem rangeFrom_next_spec (r : core.ops.range.RangeFrom U32) (h : r.start.val < U32.max) :
    core.ops.range.RangeFrom.Insts.CoreIterTraitsIteratorIterator.next core.iter.range.StepU32 r
      ⦃ o r' => o = some r.start ∧ r'.start.val = r.start.val + 1 ⦄ := by
  unfold core.ops.range.RangeFrom.Insts.CoreIterTraitsIteratorIterator.next
  simp [core.iter.range.UScalarStep, core.iter.range.UScalarStep.forward_checked, h,
    UScalar.ofNatCore_val_eq]

/-- `==` of Rust slices of bytes decides the equality of the two lists. -/
theorem listEq_spec (l1 l2 : List U8) :
    core.slice.listEq core.cmp.PartialEqU8.eq l1 l2 = ok (decide (l1 = l2)) := by
  induction l1 generalizing l2 with
  | nil => cases l2 <;> simp [core.slice.listEq]
  | cons x xs ih =>
    cases l2 with
    | nil => simp [core.slice.listEq]
    | cons y ys =>
      simp only [core.slice.listEq, ih]
      by_cases hxy : x = y
      · subst hxy; simp
      · simp [hxy]

/-- `a == s` for a Rust byte array and a byte slice decides the equality of their bytes. -/
theorem array_eq_slice_spec {N : Usize} (a : Std.Array U8 N) (s : Slice U8) :
    Array.Insts.CoreCmpPartialEqShared0Slice.eq core.cmp.PartialEqU8 a s =
      ok (decide (a.val = s.val)) := by
  unfold Array.Insts.CoreCmpPartialEqShared0Slice.eq
  by_cases h : s.length = N.val
  · simp only [h, ↓reduceIte]
    exact listEq_spec _ _
  · have hne : a.val ≠ s.val := fun e => h (by simp [Slice.length, ← e])
    simp [h, hne]

end Refinement
