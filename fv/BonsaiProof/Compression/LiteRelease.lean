import BonsaiProof.Compression.LiteOpeningGame
import BonsaiProof.Compression.LitePreparedGame

/-!
# Unconditional Lite security in the ideal compression model

All bounds refer to the original byte experiment. Two independent
applications of key expansion bound its two private events. The six
units below cover public vector hashes, public short hashes, the private
function, two units for prepared digests and one joint seed/start test.
-/

open OracleComp ENNReal NNReal

namespace BonsaiProof.Compression.Lite

open BonsaiSpec.Scheme BonsaiSpec.Security.Compression BonsaiSpec.Security.Lite
  BonsaiProof.Numerics.IcmEvents ProfileB

variable {A : Adversary} {q n : ℕ}

set_option exponentiation.threshold 512 in
theorem opening_bound_real (mode : Mode) (ha : scheme.QueryBound A q n)
    (hn : n ≤ 2^21) (hq : q ≤ 2^142) :
    openingRisk mode A ≤ q * (1 / 2^144) + (q * (1 / 2^288) + 1 / 2^157) :=
  (Disclosure.opening_le mode ha).trans (add_le_add le_rfl
    (Master.small_of_cost (by omega) hn (by decide +kernel)))

/- Reserve one unit in the last place of the rounded coefficient
for all full-width errors together. -/
set_option exponentiation.threshold 512 in
theorem errors (hq : 1 ≤ q) :
    2 * (q * (1 / 2^288 : ℝ≥0∞) + 1 / 2^157) + 3 * (1 / 2^222) + 1 / 2^221 ≤
      q * (1 / 2^154) := by
  let e : ℝ≥0∞ := q * (1 / 2^157)
  have hx (m : ℕ) (h : 157 ≤ m) : (1 / 2^m : ℝ≥0∞) ≤ e :=
    (inv_two_pow_le h).trans (le_mul_of_one_le_left' (by exact_mod_cast hq))
  have hb : (q : ℝ≥0∞) * (1 / 2^288) ≤ e :=
    mul_le_mul_right (inv_two_pow_le (by decide)) _
  refine le_trans (add_le_add (add_le_add (mul_le_mul_right (add_le_add hb (hx _ le_rfl)) _)
    (mul_le_mul_right (hx _ (by decide)) _)) (hx _ (by decide))) ?_
  rw [← two_pow_mul_inv 3 154]
  unfold e
  exact le_of_eq (by ring)

noncomputable def releaseCoefficient (u : ℕ) : ℝ≥0 :=
  (u : ℝ≥0) * (1 / 2 ^ 10) + (6 + 1 / 2 ^ 10)

theorem release_rate (u : ℕ) :
    (u : ℝ≥0∞) / 2^154 + (6 * (1 / 2^144) + 1 / 2^154) =
      releaseCoefficient u / (2 : ℝ≥0∞)^144 := by
  rw [← mul_one_div,inv_two_pow_add 10 144]
  rw [releaseCoefficient,ENNReal.coe_add,ENNReal.coe_add,ENNReal.coe_mul,ENNReal.coe_natCast,
    ENNReal.coe_div (by norm_num),ENNReal.coe_pow,ENNReal.coe_one,ENNReal.coe_ofNat,
    ENNReal.coe_ofNat,← mul_one_div (_ + _ : ℝ≥0∞)]
  ring

theorem estimate (mode : Mode) (ha : scheme.QueryBound A q n)
    (hn : n ≤ 2^21) (hq : 2 ≤ q) (hm : q ≤ 2^142) :
    scheme.advantage mode A ≤ q * ((charge mode n : ℝ≥0∞) / 2^154 +
      (6 * (1 / 2^144) + 1 / 2^154)) := by
  refine (Candidate.advantage_le_opening mode ha hn hm).trans ?_
  have ho := opening_bound_real mode ha hn hm
  refine le_trans (add_le_add (add_le_add (add_le_add (add_le_add
    (add_le_add le_rfl ho) le_rfl) le_rfl) le_rfl) le_rfl) ?_
  rw [mul_add (q : ℝ≥0∞) _ (_ + _),mul_add (q : ℝ≥0∞) _ (1 / 2^154)]
  conv_rhs => rw [← add_assoc]
  refine le_trans ?_ (add_le_add le_rfl (errors (q := q) (by omega)))
  exact le_of_eq (by ring)

theorem ceiling (u : ℕ) (hq : 2^142 < q) :
    1 ≤ releaseCoefficient u * (q : ℝ≥0∞) / 2^144 := by
  have he : (4 : ℝ≥0∞) ≤ releaseCoefficient u := by
    have h : (4 : ℝ≥0) ≤ releaseCoefficient u := by
      refine le_trans ?_ (le_add_left (le_refl (6 + 1 / 2^10 : ℝ≥0)))
      rw [← NNReal.coe_le_coe]; norm_num
    exact_mod_cast h
  refine le_trans ?_ (ENNReal.div_le_div_right (mul_le_mul_left he _) _)
  rw [ENNReal.le_div_iff_mul_le (.inl (by positivity)) (.inl (by simp)),one_mul]
  exact_mod_cast (show 2^144 ≤ 4*q by omega)

/-- Uniform in the signing budget and in the chosen upper rounding of
the FORS charge. No simulator or probability estimate is assumed. -/
theorem security (mode : Mode) {limit u : ℕ} (hn : limit ≤ 2^21)
    (hu : charge mode limit ≤ u) :
    scheme.SecurityLevelC mode limit (releaseCoefficient u) 0 fun _ _ => 0 := by
  refine ⟨fun A q n h ha => ?_, fun _ _ _ _ => zero_le⟩
  rw [add_zero,ENNReal.coe_zero,add_zero]
  change _ ≤ releaseCoefficient u * (q : ℝ≥0∞) / 2^144
  by_cases hl : q < 2
  · rw [advantage_eq_zero mode ha hl]
    exact zero_le
  by_cases hm : q ≤ 2^142
  · refine (estimate mode ha (h.trans hn) (by omega) hm).trans ?_
    rw [mul_comm (releaseCoefficient u : ℝ≥0∞),mul_div_assoc,← release_rate]
    exact mul_le_mul_right (add_le_add
      (ENNReal.div_le_div_right (Nat.cast_le.mpr ((charge_mono mode h).trans hu)) _) le_rfl) _
  exact (prEvent_le_one _).trans (ceiling u (by omega))

/-! ## Target budgets -/

/-- These limits are independent of the number of live positions. -/
def targetBudget : Mode → ℕ
  | .custody => 1000000
  | .regular => 100000

def targetUnits : Mode → ℕ
  | .custody => 285
  | .regular => 371

open BonsaiProof.Numerics.ForsCoverage

/-- Coefficients of the moment polynomial for seventeen FORS trees. -/
theorem stirlingRow_17 : stirlingRow 17 = [0, 1, 65535, 21457825, 694337290, 5652751651,
    17505749898, 25708104786, 20415995028, 9528822303, 2758334150, 512060978, 62022324,
    4910178, 249900, 7820, 136, 1] := by
  decide +kernel

theorem target_charge (mode : Mode) : charge mode (targetBudget mode) = targetUnits mode := by
  suffices charge mode (targetBudget mode) ≤ targetUnits mode ∧
      targetUnits mode - 1 < charge mode (targetBudget mode) by omega
  rw [charge_le_iff, ← not_le, charge_le_iff, not_le]
  cases mode <;>
    simp only [moment, coverageBound, Finset.sum_range_succ, Finset.sum_range_zero,
      ← stirlingRow_getD, stirlingRow_17] <;>
    norm_num [targetBudget, targetUnits, liveCount, topCount, botCount, BonsaiSpec.Lite.profile,
      Profile.lite, Profile.bottom, Layer.built, forsHeight]

noncomputable def targetCoefficient : Mode → ℝ≥0
  | .custody => 3215 / 512
  | .regular => 1629 / 256

theorem security_target (mode : Mode) :
    scheme.SecurityLevelC mode (targetBudget mode) (targetCoefficient mode) 0 fun _ _ => 0 := by
  have h : releaseCoefficient (targetUnits mode) = targetCoefficient mode := by
    cases mode <;> rw [← NNReal.coe_inj] <;> norm_num [targetUnits, releaseCoefficient, targetCoefficient]
  rw [← h]
  exact security mode (by cases mode <;> decide) (target_charge mode).le

end BonsaiProof.Compression.Lite
