import BonsaiProof.Compression.LiteRelease

/-!
# Signing budgets for a 140-bit Lite target

These are arithmetic thresholds for the rounded Poisson bound. They say
where the unconditional coefficient reaches 16. The next integer fails
that test for this proof, which makes no claim of optimality.
-/

open NNReal

namespace BonsaiProof.Compression.Lite

open BonsaiSpec.Scheme BonsaiSpec.Security.Lite BonsaiProof.Numerics.ForsCoverage

/-- The complete curve up to the larger live-position count. Coverage
is evaluated at the requested budget, independently of the query bound. -/
theorem security_curve (mode : Mode) (n : ℕ) (hn : n ≤ 2^21) :
    scheme.SecurityLevelC mode n (releaseCoefficient (charge mode n)) 0 fun _ _ => 0 :=
  security mode hn le_rfl

/-- Six query units and the reserve for wide errors leave 10239
units of size 1/1024 for the rounded coverage moment. -/
theorem fits_140 (u : ℕ) :
    releaseCoefficient u ≤ 16 ↔ u ≤ 10239 := by
  rw [← NNReal.coe_le_coe]
  norm_num [releaseCoefficient]
  have h : (u : ℝ) ≤ 10239 ↔ u ≤ 10239 := by exact_mod_cast Iff.rfl
  rw [← h]
  constructor <;> intro h' <;> linarith

/-- Last integer budget passing the 140-bit test. -/
def last140 : Mode → ℕ
  | .custody => 1732869
  | .regular => 158881

private theorem boundary (mode : Mode) :
    charge mode (last140 mode) ≤ 10239 ∧ 10239 < charge mode (last140 mode + 1) := by
  rw [charge_le_iff, ← not_le, charge_le_iff, not_le]
  cases mode <;>
    simp only [moment, coverageBound, Finset.sum_range_succ, Finset.sum_range_zero,
      ← stirlingRow_getD, stirlingRow_17] <;>
    norm_num [last140, liveCount, topCount, botCount, BonsaiSpec.Lite.profile,
      Profile.lite, Profile.bottom, Layer.built, forsHeight]

/-- Exact crossing for this estimate. A larger budget would need a sharper
argument to certify 140 bits. This is no upper bound on scheme security. -/
theorem frontier_140 (mode : Mode) (n : ℕ) :
    releaseCoefficient (charge mode n) ≤ 16 ↔ n ≤ last140 mode := by
  rw [fits_140]
  obtain ⟨hl, hr⟩ := boundary mode
  constructor
  · intro hn
    by_contra! hgt
    exact (hr.trans_le (charge_mono mode hgt)).not_ge hn
  · exact fun hn => (charge_mono mode hn).trans hl

/-- Security at the largest signing budget certified by this curve. -/
theorem security_140 (mode : Mode) :
    scheme.SecurityLevelC mode (last140 mode) 16 0 fun _ _ => 0 := by
  have h : releaseCoefficient 10239 = 16 := by
    rw [← NNReal.coe_inj]
    norm_num [releaseCoefficient]
  rw [← h]
  exact security mode (by cases mode <;> decide) (boundary mode).1

end BonsaiProof.Compression.Lite
