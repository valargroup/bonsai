import Mathlib.Basic.ENNReal.Real
import Mathlib.Basic.ENNReal.Inv
import Mathlib.Basic.ENNReal.Operations
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Summing the compression-model events

The two hidden counts transfer one tail at a time. Together their discrepancies are
bounded by `t²` for `t = q / 2^160`. In the nontrivial range of both releases `t ≤ 2/5`.
-/

open ENNReal NNReal

namespace BonsaiProof.Numerics.IcmEvents

/-- Two sums of the costs of testing whether a record exceeds `j`, one per hidden family. -/
theorem prefix_pair_le (q : ℕ) (ε : ℝ≥0∞) :
    ε * (ε * ((∑ j ∈ Finset.range q, j : ℕ) : ℝ≥0∞)) +
      ε * (ε * ((∑ j ∈ Finset.range q, j : ℕ) : ℝ≥0∞)) ≤ (q * ε) * (q * ε) := by
  have h : (∑ j ∈ Finset.range q, j) * 2 ≤ q * q := by
    rw [Finset.sum_range_id_mul_two]
    exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  have he := Nat.cast_le (α := ℝ≥0∞) |>.mpr h
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat] at he
  refine le_trans (le_of_eq ?_) ((mul_le_mul_right he (ε * ε)).trans (le_of_eq ?_)) <;> ring

/-- One linear estimate covers both key profiles. `T` counts targets and `a` counts the
two classes of hidden inputs in the real run. `Y` is the sum of the two ideal bounds. -/
theorem total_le {c s : ℝ≥0} (hcs : 2 + 2 / 5 + 1 / 8192 + s ≤ c)
    {t T a Y R : ℝ≥0∞} (ht : t ≤ ((2 / 5 : ℝ≥0) : ℝ≥0∞))
    (hT : T + a ≤ 2 * t) (hY : Y ≤ a + t * t + ((1 / 8192 : ℝ≥0) : ℝ≥0∞) * t)
    (hR : R ≤ s * t) : T + Y + R ≤ c * t := by
  calc
    T + Y + R ≤ T + (a + t * t + ((1 / 8192 : ℝ≥0) : ℝ≥0∞) * t) + s * t :=
      add_le_add (add_le_add le_rfl hY) hR
    _ = T + a + t * t + ((1 / 8192 : ℝ≥0) : ℝ≥0∞) * t + s * t := by ring
    _ ≤ 2 * t + ((2 / 5 : ℝ≥0) : ℝ≥0∞) * t + ((1 / 8192 : ℝ≥0) : ℝ≥0∞) * t + s * t :=
      add_le_add (add_le_add (add_le_add hT (mul_le_mul_left ht _)) le_rfl) le_rfl
    _ ≤ c * t := by
      rw [← add_mul, ← add_mul, ← add_mul]
      exact mul_le_mul_left (by exact_mod_cast hcs) _

/-! ## Powers of two -/

/-- `2^-(a+b) = 2^-a · 2^-b`. -/
theorem inv_two_pow_add (a b : ℕ) : (1 : ℝ≥0∞) / 2 ^ (a + b) = 1 / 2 ^ a * (1 / 2 ^ b) := by
  rw [pow_add, one_div, one_div, one_div,
    ENNReal.mul_inv (.inl (by positivity)) (.inl (by simp))]

/-- `2^a · 2^-(a+b) = 2^-b`. -/
theorem two_pow_mul_inv (a b : ℕ) : (2 : ℝ≥0∞) ^ a * (1 / 2 ^ (a + b)) = 1 / 2 ^ b := by
  rw [inv_two_pow_add, ← mul_assoc, one_div, ENNReal.mul_inv_cancel (by positivity) (by simp),
    one_mul]

/-- `2^-b ≤ 2^-a` for `a ≤ b`. -/
theorem inv_two_pow_le {a b : ℕ} (h : a ≤ b) : (1 : ℝ≥0∞) / 2 ^ b ≤ 1 / 2 ^ a :=
  ENNReal.div_le_div_left (pow_le_pow_right₀ one_le_two h) 1

/-- `n · 2^-k ≤ 2^-m` for a natural number `n` with `n · 2^m ≤ 2^k`. -/
theorem natCast_mul_inv_le {n k m : ℕ} (h : n * 2 ^ m ≤ 2 ^ k) :
    (n : ℝ≥0∞) * (1 / 2 ^ k) ≤ 1 / 2 ^ m := by
  rw [mul_one_div]
  refine ENNReal.div_le_of_le_mul ?_
  rw [one_div, mul_comm, ← div_eq_mul_inv,
    ENNReal.le_div_iff_mul_le (.inl (by positivity)) (.inl (by simp))]
  exact_mod_cast h

end BonsaiProof.Numerics.IcmEvents
