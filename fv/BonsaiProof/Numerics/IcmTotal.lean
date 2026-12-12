import Mathlib.Basic.ENNReal.Real
import Mathlib.Basic.ENNReal.Inv
import Mathlib.Basic.ENNReal.Operations
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The total of the compression model with class counts, in `ℝ≥0∞`

The arithmetic of `BonsaiProof/Numerics/IcmConstants.lean` for the quantities of the proof, which
are extended non-negative reals. Write `t = q / 2^160`; the released constant is `31/4`.

- `selfBound`: the sum `X` of the bounds of the six SM-UD hops, with `X ≤ a + 5 t X` for the
  weighted count `a` of their classes in the last hybrid, is at most `31/11 · a` wherever
  `31/4 · t ≤ 1`.
- `hiddenBound`: the bound `Y` of a hidden-input hop, with `Y ≤ a + t Y` for its class count `a`
  in the real world, is at most `31/27 · a` there.
- `total_le`: with weighted counts `a₁ + a₂ ≤ 4 t` in the last hybrid, `a₁ ≤ t` that of the six
  hops, the term `t²` of the hop for SK.prf, the transfers `8 t X`, the second-order terms
  `2 t Y + 2 t Y'` of the hidden inputs of SM-PRE and T-openPRE (each notion is at most twice its
  bound) and a slack `s t` with `s ≤ 1/16`, the total is at most `31/4 · t` there.
-/

open ENNReal NNReal

namespace BonsaiProof.Numerics.IcmTotal

/-- `31/4 · t ≤ 1` gives `t` finite and `t ≤ 4/31` in `ℝ≥0`. -/
theorem toNNReal_le {t : ℝ≥0∞} (ht : 31 / 4 * t ≤ 1) :
    t ≠ ⊤ ∧ 31 / 4 * t.toNNReal ≤ 1 := by
  have h : t ≠ ⊤ := fun h => by
    rw [h, ENNReal.mul_top (by norm_num)] at ht
    exact absurd ht (by simp)
  refine ⟨h, ?_⟩
  lift t to ℝ≥0 using h
  have e : (31 / 4 : ℝ≥0∞) = ((31 / 4 : ℝ≥0) : ℝ≥0∞) := by
    rw [ENNReal.coe_div (by norm_num)]
    norm_num
  rw [e, ← ENNReal.coe_mul, ← ENNReal.coe_one, ENNReal.coe_le_coe] at ht
  simpa using ht

/-- **The six hops bound themselves.** If `X` is finite, `X ≤ a + 5 t X` and `31/4 · t ≤ 1`,
then `X ≤ 31/11 · a`. -/
theorem selfBound {t X a : ℝ≥0∞} (hX : X ≠ ⊤) (ht : 31 / 4 * t ≤ 1)
    (h : X ≤ a + 5 * t * X) : X ≤ 31 / 11 * a := by
  obtain ⟨ht', htr⟩ := toNNReal_le ht
  rcases eq_or_ne a ⊤ with rfl | ha
  · rw [ENNReal.mul_top (by norm_num)]
    exact le_top
  lift X to ℝ≥0 using hX
  lift t to ℝ≥0 using ht'
  lift a to ℝ≥0 using ha
  simp only [ENNReal.toNNReal_coe] at htr
  have e1 : (31 / 11 : ℝ≥0∞) = ((31 / 11 : ℝ≥0) : ℝ≥0∞) := by
    rw [ENNReal.coe_div (by norm_num)]; norm_num
  rw [e1]
  norm_cast at h ⊢
  rw [← NNReal.coe_le_coe] at h htr ⊢
  push_cast at h htr ⊢
  nlinarith [mul_le_mul_of_nonneg_left htr X.coe_nonneg]

/-- **A hidden-input hop bounds itself.** If `Y` is finite, `Y ≤ a + t Y` and `31/4 · t ≤ 1`,
then `Y ≤ 31/27 · a`. -/
theorem hiddenBound {t Y a : ℝ≥0∞} (hY : Y ≠ ⊤) (ht : 31 / 4 * t ≤ 1)
    (h : Y ≤ a + t * Y) : Y ≤ 31 / 27 * a := by
  obtain ⟨ht', htr⟩ := toNNReal_le ht
  rcases eq_or_ne a ⊤ with rfl | ha
  · rw [ENNReal.mul_top (by norm_num)]
    exact le_top
  lift Y to ℝ≥0 using hY
  lift t to ℝ≥0 using ht'
  lift a to ℝ≥0 using ha
  simp only [ENNReal.toNNReal_coe] at htr
  have e1 : (31 / 27 : ℝ≥0∞) = ((31 / 27 : ℝ≥0) : ℝ≥0∞) := by
    rw [ENNReal.coe_div (by norm_num)]; norm_num
  rw [e1]
  norm_cast at h ⊢
  rw [← NNReal.coe_le_coe] at h htr ⊢
  push_cast at h htr ⊢
  nlinarith [mul_le_mul_of_nonneg_left htr Y.coe_nonneg]

/-- **The total.** Wherever `31/4 · t ≤ 1`: with `X ≤ a₁ + 5 t X`, `a₁ ≤ t`, `a₁ + a₂ ≤ 4 t`, the
hidden-input bounds `Y ≤ y + t Y`, `Y' ≤ y' + t Y'` with `y, y' ≤ t`, and `s ≤ 1/16`, the sum
`a₁ + a₂ + t² + 8 t X + 2 t Y + 2 t Y' + s t` is at most `31/4 · t`. -/
theorem total_le {t X a₁ a₂ Y Y' y y' s : ℝ≥0∞} (hX : X ≠ ⊤) (hY : Y ≠ ⊤) (hY' : Y' ≠ ⊤)
    (ht : 31 / 4 * t ≤ 1) (h : X ≤ a₁ + 5 * t * X) (ha₁ : a₁ ≤ t) (ha : a₁ + a₂ ≤ 4 * t)
    (hYb : Y ≤ y + t * Y) (hy : y ≤ t) (hYb' : Y' ≤ y' + t * Y') (hy' : y' ≤ t)
    (hs : s ≤ 1 / 16) :
    a₁ + a₂ + t * t + 8 * t * X + 2 * t * Y + 2 * t * Y' + s * t ≤ 31 / 4 * t := by
  obtain ⟨ht', htr⟩ := toNNReal_le ht
  have hX3 := (selfBound hX ht h).trans (mul_le_mul_right ha₁ _)
  have hY3 := (hiddenBound hY ht hYb).trans (mul_le_mul_right hy _)
  have hY3' := (hiddenBound hY' ht hYb').trans (mul_le_mul_right hy' _)
  have h1 : a₁ + a₂ + t * t + 8 * t * X + 2 * t * Y + 2 * t * Y' + s * t ≤
      4 * t + t * t + 8 * t * (31 / 11 * t) + 2 * t * (31 / 27 * t) + 2 * t * (31 / 27 * t) +
        1 / 16 * t := by
    gcongr
  refine h1.trans ?_
  lift t to ℝ≥0 using ht'
  simp only [ENNReal.toNNReal_coe] at htr
  have e1 : (31 / 11 : ℝ≥0∞) = ((31 / 11 : ℝ≥0) : ℝ≥0∞) := by
    rw [ENNReal.coe_div (by norm_num)]; norm_num
  have e2 : (31 / 27 : ℝ≥0∞) = ((31 / 27 : ℝ≥0) : ℝ≥0∞) := by
    rw [ENNReal.coe_div (by norm_num)]; norm_num
  have e3 : (1 / 16 : ℝ≥0∞) = ((1 / 16 : ℝ≥0) : ℝ≥0∞) := by
    rw [ENNReal.coe_div (by norm_num)]; norm_num
  have e4 : (31 / 4 : ℝ≥0∞) = ((31 / 4 : ℝ≥0) : ℝ≥0∞) := by
    rw [ENNReal.coe_div (by norm_num)]; norm_num
  rw [e1, e2, e3, e4]
  norm_cast
  rw [← NNReal.coe_le_coe] at htr ⊢
  push_cast at htr ⊢
  nlinarith [mul_le_mul_of_nonneg_left htr t.coe_nonneg, t.coe_nonneg]

end BonsaiProof.Numerics.IcmTotal
