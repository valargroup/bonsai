module

public import Zpq.EagerTrace

@[expose] public section
namespace Zpq.Game.Selection.Coupling
open ByteTrace Finset
noncomputable section
open scoped Classical

/-- Keep the mass of clean runs even if they never reached verification.
No equality of the private histories across permutations is necessary. -/
def observe (f : Option Report → ℚ) (h : History) : ℚ :=
  if clean h then
    if Source.BeforeVerify h then f none else f (some (visible h))
  else 0

attribute [local irreducible] traces blind forecast Source.history Wide.numberedGame

/-- Two distributional identities still required of the eager table sampler.
The second concerns only identity naming and the projected history. -/
structure OracleLaw (mode : Mode) (a : Bytes → Strategy s q) where
  eager : Coins Source
  background : Coins Wide.Background
  shared : ∀ w f, expect (traces mode a blind) (fun z => observe f z.2) =
    expect eager (fun d => observe f (d.history mode a w))
  numbered : ∀ f, expect eager (fun d => f (d.history mode a (fun _ => Equiv.refl _))) =
    expect background (fun t => (Wide.numberedGame mode a t).mean f)

variable {mode : Mode} {a : Bytes → Strategy s q}

theorem reportTest (z : Bool × History) (r : Report) :
    (if required z ∧ visible z.2 = r then (1:ℚ) else 0) =
      observe (fun v => if v = some r then 1 else 0) z.2 := by
  unfold observe required Source.BeforeVerify
  by_cases hv : ∃ pk log b alg x, Occurs z.2 b ⟨.verifier pk log,alg,x⟩
  · have no := not_forall.mpr (show ∃ pk, ¬ ∀ log b alg x,
        ¬ Occurs z.2 b ⟨.verifier pk log,alg,x⟩ from by
          obtain ⟨pk,l,b,a,x,o⟩ := hv
          exact ⟨pk,fun h => h l b a x o⟩)
    cases h : clean z.2 <;> simp [hv,no]
  · have no : ∀ pk log b alg x, ¬ Occurs z.2 b ⟨.verifier pk log,alg,x⟩ :=
      fun _ _ _ _ _ e => hv ⟨_,_,_,_,_,e⟩
    simp [no]

theorem OracleLaw.follows (law : OracleLaw mode a) : ∃ c : Coupling mode a, c.Follows := by
  let t := law.eager.bind fun d => Coins.result d.tape
  suffices ∀ (w : Naming) (r : Report),
      expect (traces mode a blind) (fun z => if required z ∧ visible z.2 = r then 1 else 0) ≤
      expect t (fun u => if forecast mode u w (a u.pk) {} = r then 1 else 0) by
    obtain ⟨c,good,_⟩ := ofReportMass mode a t this
    exact ⟨c,good⟩
  intro w r
  rw [funext (fun z => reportTest z r),law.shared w,expect_bind]
  apply expect_mono
  intro d
  rw [expect,← d.publicReplay]
  unfold observe
  split
  · next good =>
    split
    · simp; split <;> norm_num
    · next verified =>
      unfold Source.BeforeVerify at verified
      push Not at verified
      rw [d.visibleHistory _ _ _ ⟨good,verified⟩,d.publicReplay]
      simp
  · split <;> norm_num

theorem OracleLaw.exceptions (law : OracleLaw mode a) :
    expect (traces mode a blind) exceptionCost ≤
      (pairs (innerCount mode s q) + innerCount mode s q * (q+1) : ℕ)/(2:ℚ)^512 := by
  let one := fun _ : Option Report => (1:ℚ)
  let loss := fun h => if clean h then (0:ℚ) else 1
  have total (h) : loss h + observe one h = 1 := by
    unfold loss observe one
    cases clean h <;> simp
  have source := expect_add (traces mode a blind) exceptionCost (fun z => observe one z.2)
  have target := expect_add law.eager (fun d => loss (d.history mode a (fun _ => Equiv.refl _)))
    (fun d => observe one (d.history mode a (fun _ => Equiv.refl _)))
  have ts (z : Bool × History) : exceptionCost z + observe one z.2 = 1 := total _
  rw [funext ts,expect_const,law.shared (fun _ => Equiv.refl _)] at source
  simp only [total,expect_const,law.numbered loss] at target
  have est := expect_mono law.background (Wide.strategyBound mode a)
  rw [expect_const] at est
  refine (add_right_cancel (source.symm.trans target)).le.trans (est.trans ?_)
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.le_succ q)) _)) (by positivity)

theorem OracleLaw.reduction (law : OracleLaw mode a) :
    probability (game mode a blind) ≤ expect (traces mode a blind) residual +
      (q:ℚ) / 2^160 +
      (pairs (innerCount mode s q) + innerCount mode s q * (q+1) : ℕ)/(2:ℚ)^512 := by
  obtain ⟨c,h⟩ := law.follows
  exact (c.removeReplay (c.follows_agrees h)).trans (add_le_add_right law.exceptions _)

end
end Zpq.Game.Selection.Coupling
end
