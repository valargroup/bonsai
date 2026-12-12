import Mathlib.Basic.ENNReal.Real
import Mathlib.Basic.ENNReal.Inv
import Mathlib.Basic.ENNReal.Operations
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The total of the compression model with class counts, in `ℝ≥0∞`

The arithmetic of `BonsaiProof/Numerics/IcmConstants.lean` for the quantities of the proof, which
are extended non-negative reals. Write `t = q / 2^160`; the released constant is `61/8`.

- `selfBound`: the sum `X` of the bounds of the six SM-UD hops, with `X ≤ a + 5 t X` for the
  weighted count `a` of their classes in the last hybrid, is at most `61/21 · a` wherever
  `61/8 · t ≤ 1`.
- `hiddenBound`: the bound `Y` of a hidden-input hop, with `Y ≤ a + t Y` for its class count `a`
  in the real world, is at most `61/53 · a` there.
- `total_le`: with weighted counts `a₁ + a₂ ≤ 4 t` in the last hybrid, `a₁ ≤ t` that of the six
  hops, the term `t²` of the hop for SK.prf, the transfers `8 t X`, the second-order terms
  `t Y + t Y'` of the hidden inputs of SM-PRE and T-openPRE and a slack `s t` with `s ≤ 1/8`,
  the total is at most `61/8 · t` there.
-/

open ENNReal NNReal

namespace BonsaiProof.Numerics.IcmTotal

/-- `61/8 · t ≤ 1` gives `t` finite and `t ≤ 8/61` in `ℝ≥0`. -/
theorem toNNReal_le {t : ℝ≥0∞} (ht : 61 / 8 * t ≤ 1) :
    t ≠ ⊤ ∧ 61 / 8 * t.toNNReal ≤ 1 := by
  have h : t ≠ ⊤ := fun h => by
    rw [h, ENNReal.mul_top (by norm_num)] at ht
    exact absurd ht (by simp)
  refine ⟨h, ?_⟩
  lift t to ℝ≥0 using h
  have e : (61 / 8 : ℝ≥0∞) = ((61 / 8 : ℝ≥0) : ℝ≥0∞) := by
    rw [ENNReal.coe_div (by norm_num)]
    norm_num
  rw [e, ← ENNReal.coe_mul, ← ENNReal.coe_one, ENNReal.coe_le_coe] at ht
  simpa using ht

/-- **The six hops bound themselves.** If `X` is finite, `X ≤ a + 5 t X` and `61/8 · t ≤ 1`,
then `X ≤ 61/21 · a`. -/
theorem selfBound {t X a : ℝ≥0∞} (hX : X ≠ ⊤) (ht : 61 / 8 * t ≤ 1)
    (h : X ≤ a + 5 * t * X) : X ≤ 61 / 21 * a := by
  obtain ⟨ht', htr⟩ := toNNReal_le ht
  rcases eq_or_ne a ⊤ with rfl | ha
  · rw [ENNReal.mul_top (by norm_num)]
    exact le_top
  lift X to ℝ≥0 using hX
  lift t to ℝ≥0 using ht'
  lift a to ℝ≥0 using ha
  simp only [ENNReal.toNNReal_coe] at htr
  have e1 : (61 / 21 : ℝ≥0∞) = ((61 / 21 : ℝ≥0) : ℝ≥0∞) := by
    rw [ENNReal.coe_div (by norm_num)]; norm_num
  rw [e1]
  norm_cast at h ⊢
  rw [← NNReal.coe_le_coe] at h htr ⊢
  push_cast at h htr ⊢
  nlinarith [mul_le_mul_of_nonneg_left htr X.coe_nonneg]

/-- **A hidden-input hop bounds itself.** If `Y` is finite, `Y ≤ a + t Y` and `61/8 · t ≤ 1`,
then `Y ≤ 61/53 · a`. -/
theorem hiddenBound {t Y a : ℝ≥0∞} (hY : Y ≠ ⊤) (ht : 61 / 8 * t ≤ 1)
    (h : Y ≤ a + t * Y) : Y ≤ 61 / 53 * a := by
  obtain ⟨ht', htr⟩ := toNNReal_le ht
  rcases eq_or_ne a ⊤ with rfl | ha
  · rw [ENNReal.mul_top (by norm_num)]
    exact le_top
  lift Y to ℝ≥0 using hY
  lift t to ℝ≥0 using ht'
  lift a to ℝ≥0 using ha
  simp only [ENNReal.toNNReal_coe] at htr
  have e1 : (61 / 53 : ℝ≥0∞) = ((61 / 53 : ℝ≥0) : ℝ≥0∞) := by
    rw [ENNReal.coe_div (by norm_num)]; norm_num
  rw [e1]
  norm_cast at h ⊢
  rw [← NNReal.coe_le_coe] at h htr ⊢
  push_cast at h htr ⊢
  nlinarith [mul_le_mul_of_nonneg_left htr Y.coe_nonneg]

/-- **The total.** Wherever `61/8 · t ≤ 1`: with `X ≤ a₁ + 5 t X`, `a₁ ≤ t`, `a₁ + a₂ ≤ 4 t`, the
hidden-input bounds `Y ≤ y + t Y`, `Y' ≤ y' + t Y'` with `y, y' ≤ t`, and `s ≤ 1/8`, the sum
`a₁ + a₂ + t² + 8 t X + t Y + t Y' + s t` is at most `61/8 · t`. -/
theorem total_le {t X a₁ a₂ Y Y' y y' s : ℝ≥0∞} (hX : X ≠ ⊤) (hY : Y ≠ ⊤) (hY' : Y' ≠ ⊤)
    (ht : 61 / 8 * t ≤ 1) (h : X ≤ a₁ + 5 * t * X) (ha₁ : a₁ ≤ t) (ha : a₁ + a₂ ≤ 4 * t)
    (hYb : Y ≤ y + t * Y) (hy : y ≤ t) (hYb' : Y' ≤ y' + t * Y') (hy' : y' ≤ t)
    (hs : s ≤ 1 / 8) :
    a₁ + a₂ + t * t + 8 * t * X + t * Y + t * Y' + s * t ≤ 61 / 8 * t := by
  obtain ⟨ht', htr⟩ := toNNReal_le ht
  have hX3 := (selfBound hX ht h).trans (mul_le_mul_right ha₁ _)
  have hY3 := (hiddenBound hY ht hYb).trans (mul_le_mul_right hy _)
  have hY3' := (hiddenBound hY' ht hYb').trans (mul_le_mul_right hy' _)
  have h1 : a₁ + a₂ + t * t + 8 * t * X + t * Y + t * Y' + s * t ≤
      4 * t + t * t + 8 * t * (61 / 21 * t) + t * (61 / 53 * t) + t * (61 / 53 * t) +
        1 / 8 * t := by
    gcongr
  refine h1.trans ?_
  lift t to ℝ≥0 using ht'
  simp only [ENNReal.toNNReal_coe] at htr
  have e1 : (61 / 21 : ℝ≥0∞) = ((61 / 21 : ℝ≥0) : ℝ≥0∞) := by
    rw [ENNReal.coe_div (by norm_num)]; norm_num
  have e2 : (61 / 53 : ℝ≥0∞) = ((61 / 53 : ℝ≥0) : ℝ≥0∞) := by
    rw [ENNReal.coe_div (by norm_num)]; norm_num
  have e3 : (1 / 8 : ℝ≥0∞) = ((1 / 8 : ℝ≥0) : ℝ≥0∞) := by
    rw [ENNReal.coe_div (by norm_num)]; norm_num
  have e4 : (61 / 8 : ℝ≥0∞) = ((61 / 8 : ℝ≥0) : ℝ≥0∞) := by
    rw [ENNReal.coe_div (by norm_num)]; norm_num
  rw [e1, e2, e3, e4]
  norm_cast
  rw [← NNReal.coe_le_coe] at htr ⊢
  push_cast at htr ⊢
  nlinarith [mul_le_mul_of_nonneg_left htr t.coe_nonneg, t.coe_nonneg]

end BonsaiProof.Numerics.IcmTotal
