import BonsaiProof.Compression.LiteReduction

/-!
# Signing budgets for a 140-bit Lite target

These are arithmetic thresholds for the rounded Poisson bound. They say
where this proof strategy meets its target given the stated residual cost.
The comparison for that many signatures remains a separate hypothesis.
-/

open NNReal

namespace BonsaiProof.Compression.Lite

open BonsaiSpec.Scheme BonsaiSpec.Security.Lite BonsaiProof.Numerics.ForsCoverage

/-- One comparison up to a chosen budget gives the entire curve below it.
At each point use that point's own coverage cost. -/
theorem security_curve {mode : Mode} {limit : ℕ} (hc : HasComparisonAt mode limit)
    (n : ℕ) (hn : n ≤ limit) :
    scheme.SecurityLevelC mode n (coefficient (charge mode n)) 0 fun _ _ => 0 :=
  security_of_comparison_at le_rfl (hc.restrict hn)

/-- At 144 bits a coefficient of 16 leaves 140 bits. Measure the extra
cost of separate game hops in whole guesses per paid query. -/
theorem fits_140 (u extra : ℕ) :
    coefficient u + (extra : ℝ≥0) ≤ 16 ↔ u + 1024 * extra ≤ 14335 := by
  rw [← NNReal.coe_le_coe]
  norm_num [coefficient]
  have h : (u : ℝ) + 1024 * extra ≤ 14335 ↔ u + 1024 * extra ≤ 14335 := by
    exact_mod_cast Iff.rfl
  rw [← h]
  constructor <;> intro h' <;> linarith

/-- Last integer budget passing the 140-bit test at zero extra cost. -/
def last140 : Mode → ℕ
  | .custody => 1818652
  | .regular => 166082

private theorem boundary (mode : Mode) :
    charge mode (last140 mode) ≤ 14335 ∧ 14335 < charge mode (last140 mode + 1) := by
  rw [charge_le_iff, ← not_le, charge_le_iff, not_le]
  cases mode <;>
    simp only [moment, coverageBound, Finset.sum_range_succ, Finset.sum_range_zero,
      ← stirlingRow_getD, stirlingRow_17] <;>
    norm_num [last140, liveCount, topCount, botCount, BonsaiSpec.Lite.profile,
      Profile.lite, Profile.bottom, Layer.built, forsHeight]

/-- Exact crossing for this estimate. A larger budget would need a sharper
argument to certify 140 bits. This is no upper bound on scheme security. -/
theorem frontier_140 (mode : Mode) (n : ℕ) :
    coefficient (charge mode n) ≤ 16 ↔ n ≤ last140 mode := by
  have h := fits_140 (charge mode n) 0
  simp only [Nat.cast_zero, add_zero, mul_zero] at h
  rw [h]
  obtain ⟨hl, hr⟩ := boundary mode
  constructor
  · intro hn
    by_contra! hgt
    exact (hr.trans_le (charge_mono mode hgt)).not_ge hn
  · exact fun hn => (charge_mono mode hn).trans hl

/-- The 140-bit statement at any budget in the certified range requires
a comparison only up to the requested budget. -/
theorem security_140_of_comparison {mode : Mode} {n : ℕ} (hn : n ≤ last140 mode)
    (hc : HasComparisonAt mode n) :
    scheme.SecurityLevelC mode n 16 0 fun _ _ => 0 := by
  have hu := (charge_mono mode hn).trans (boundary mode).1
  have h : coefficient 14335 = 16 := by
    rw [← NNReal.coe_inj]
    norm_num [coefficient]
  rw [← h]
  exact security_of_comparison_at hu hc

/-- Both target budgets leave room for thirteen further guesses per paid
query while retaining 140 bits. This measures slack in the coefficient only. -/
theorem target_margin (mode : Mode) :
    coefficient (charge mode (targetBudget mode)) + (13 : ℕ) ≤ 16 := by
  rw [fits_140, target_charge]
  cases mode <;> decide

end BonsaiProof.Compression.Lite
