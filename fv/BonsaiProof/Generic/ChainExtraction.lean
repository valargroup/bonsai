import BonsaiProof.Generic.ChainComposition

/-!
# Chain extraction

A forged chain value either collides under F or equals the honest value.

Source: Figure 4 of `fv/sphincs-roadmap.typ`, inside the proof of T1: a forged value at step `a`
whose chain reaches the honest chain end either equals the honest value at step `a`, or the two
chains differ at some step `s ≥ a` and agree at step `s + 1`, which is a collision of the step
function at step `s`.

The lemmas are parametric in the step function, as `chain` of
`BonsaiProof/Generic/ChainComposition.lean` is.
-/

namespace BonsaiProof.Generic.ChainExtraction

open ChainComposition

variable {α : Type*} (step : ℕ → α → α)

/-- Two chains from step `a` that agree at step `b ≥ a`: the start values are equal, or there is
a step `s` in `[a, b)` where the chain values differ and the step function maps them to the same
value. -/
theorem chain_eq_cases (x y : α) {a b : ℕ} (hab : a ≤ b)
    (h : chain step x a b = chain step y a b) :
    x = y ∨ ∃ s, a ≤ s ∧ s < b ∧ chain step x a s ≠ chain step y a s ∧
      step s (chain step x a s) = step s (chain step y a s) := by
  induction b, hab using Nat.le_induction with
  | base => exact Or.inl (by simpa using h)
  | succ b hab ih =>
    rw [chain_succ step x hab, chain_succ step y hab] at h
    by_cases hb : chain step x a b = chain step y a b
    · rcases ih hb with heq | ⟨s, has, hsb, hne, hcol⟩
      · exact Or.inl heq
      · exact Or.inr ⟨s, has, Nat.lt_succ_of_lt hsb, hne, hcol⟩
    · exact Or.inr ⟨b, hab, Nat.lt_succ_self b, hb, h⟩

/-- **Chain extraction.** The honest chain starts from `secret` at step 0. A forged value
`x'` at step `a ≤ b` whose chain reaches the honest value at step `b` either equals the honest
value at step `a`, or there is a step `s` in `[a, b)` where the forged chain value differs from
the honest one and the step function maps both to the honest value at step `s + 1`. -/
theorem chain_extraction (secret x' : α) {a b : ℕ} (hab : a ≤ b)
    (h : chain step x' a b = chain step secret 0 b) :
    x' = chain step secret 0 a ∨ ∃ s, a ≤ s ∧ s < b ∧
      chain step x' a s ≠ chain step secret 0 s ∧
      step s (chain step x' a s) = step s (chain step secret 0 s) ∧
      step s (chain step secret 0 s) = chain step secret 0 (s + 1) := by
  rw [← chain_chain step secret (Nat.zero_le a) hab] at h
  rcases chain_eq_cases step x' (chain step secret 0 a) hab h with heq | ⟨s, has, hsb, hne, hcol⟩
  · exact Or.inl heq
  · rw [chain_chain step secret (Nat.zero_le a) has] at hne hcol
    exact Or.inr ⟨s, has, hsb, hne, hcol, (chain_succ step secret (Nat.zero_le s)).symm⟩

end BonsaiProof.Generic.ChainExtraction
