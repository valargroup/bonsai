import Mathlib.Basic.ENNReal.Real
import Mathlib.Basic.ENNReal.Inv
import Mathlib.Basic.ENNReal.Operations
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The total of the compression model with class counts, in `ℝ≥0∞`

The arithmetic of `BonsaiProof/Numerics/IcmConstants.lean` for the quantities of the proof, which
are extended non-negative reals. Write `t = q / 2^160`.

- `selfBound`: the sum `X` of the bounds of the six SM-UD hops, with `X ≤ a + 5 t X` for the
  weighted count `a` of their classes in the last hybrid, is at most `3 a` wherever
  `15/2 · t ≤ 1`.
- `total_le`: with weighted counts `a₁ + a₂ ≤ 4 t` in the last hybrid, `a₁ ≤ t` that of the
  six hops, the term `t²` of the hop for SK.prf, the transfers `8 t X` and a slack `s t` with
  `s ≤ 1/6`, the total is at most `15/2 · t` there.
-/

open ENNReal

namespace BonsaiProof.Numerics.IcmTotal

/-- `15/2 · t ≤ 1` for the real number of `t`. -/
theorem toReal_le {t : ℝ≥0∞} (ht : 15 / 2 * t ≤ 1) : t ≠ ⊤ ∧ 15 / 2 * t.toReal ≤ 1 := by
  have h : t ≠ ⊤ := fun h => by
    rw [h, ENNReal.mul_top (by norm_num)] at ht
    exact absurd ht (by simp)
  refine ⟨h, ?_⟩
  have h2 := ENNReal.toReal_mono one_ne_top ht
  rw [ENNReal.toReal_mul, ENNReal.toReal_one] at h2
  have h3 : (15 / 2 : ℝ≥0∞).toReal = 15 / 2 := by
    rw [ENNReal.toReal_div]
    norm_num
  rwa [h3] at h2

/-- **The six hops bound themselves.** If `X` is finite, `X ≤ a + 5 t X` and `15/2 · t ≤ 1`,
then `X ≤ 3 a`. -/
theorem selfBound {t X a : ℝ≥0∞} (hX : X ≠ ⊤) (ht : 15 / 2 * t ≤ 1)
    (h : X ≤ a + 5 * t * X) : X ≤ 3 * a := by
  rcases eq_or_ne a ⊤ with rfl | ha
  · rw [ENNReal.mul_top (by norm_num)]
    exact le_top
  obtain ⟨ht', htr⟩ := toReal_le ht
  have hr : X.toReal ≤ a.toReal + 5 * t.toReal * X.toReal := by
    have h2 := ENNReal.toReal_mono
      (ENNReal.add_ne_top.2 ⟨ha, ENNReal.mul_ne_top (ENNReal.mul_ne_top (by norm_num) ht') hX⟩) h
    rw [ENNReal.toReal_add ha (ENNReal.mul_ne_top (ENNReal.mul_ne_top (by norm_num) ht') hX),
      ENNReal.toReal_mul, ENNReal.toReal_mul] at h2
    simpa using h2
  have hx0 : 0 ≤ X.toReal := ENNReal.toReal_nonneg
  have h3 : X.toReal ≤ 3 * a.toReal := by nlinarith
  have h4 : X.toReal ≤ (3 * a).toReal := by
    rw [ENNReal.toReal_mul]
    simpa using h3
  exact (ENNReal.toReal_le_toReal hX (ENNReal.mul_ne_top (by norm_num) ha)).1 h4

/-- **The total.** Wherever `15/2 · t ≤ 1`: with `X ≤ a₁ + 5 t X`, `a₁ ≤ t`, `a₁ + a₂ ≤ 4 t` and
`s ≤ 1/6`, the sum `a₁ + a₂ + t² + 8 t X + s t` is at most `15/2 · t`. -/
theorem total_le {t X a₁ a₂ s : ℝ≥0∞} (hX : X ≠ ⊤) (ht : 15 / 2 * t ≤ 1)
    (h : X ≤ a₁ + 5 * t * X) (ha₁ : a₁ ≤ t) (ha : a₁ + a₂ ≤ 4 * t) (hs : s ≤ 1 / 6) :
    a₁ + a₂ + t * t + 8 * t * X + s * t ≤ 15 / 2 * t := by
  obtain ⟨ht', htr⟩ := toReal_le ht
  have hXa : X ≤ 3 * t := (selfBound hX ht h).trans (mul_le_mul_right ha₁ 3)
  have h1 : a₁ + a₂ + t * t + 8 * t * X + s * t ≤
      4 * t + t * t + 8 * t * (3 * t) + 1 / 6 * t :=
    add_le_add (add_le_add (add_le_add ha le_rfl) (mul_le_mul_right hXa _))
      (mul_le_mul_left hs t)
  refine h1.trans ?_
  have hfin : 4 * t + t * t + 8 * t * (3 * t) + 1 / 6 * t ≠ ⊤ := by
    have h4 : (4 : ℝ≥0∞) * t ≠ ⊤ := ENNReal.mul_ne_top (by norm_num) ht'
    have h8 : 8 * t * (3 * t) ≠ ⊤ :=
      ENNReal.mul_ne_top (ENNReal.mul_ne_top (by norm_num) ht')
        (ENNReal.mul_ne_top (by norm_num) ht')
    have h6 : (1 / 6 : ℝ≥0∞) * t ≠ ⊤ := ENNReal.mul_ne_top (by simp) ht'
    exact ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2
      ⟨h4, ENNReal.mul_ne_top ht' ht'⟩, h8⟩, h6⟩
  have h15 : (15 / 2 : ℝ≥0∞) ≠ ⊤ := ENNReal.div_ne_top (by norm_num) (by norm_num)
  refine (ENNReal.toReal_le_toReal hfin (ENNReal.mul_ne_top h15 ht')).1 ?_
  have e6 : (1 / 6 : ℝ≥0∞).toReal = 1 / 6 := by
    rw [ENNReal.toReal_div]
    norm_num
  have e15 : (15 / 2 : ℝ≥0∞).toReal = 15 / 2 := by
    rw [ENNReal.toReal_div]
    norm_num
  have h4 : (4 : ℝ≥0∞) * t ≠ ⊤ := ENNReal.mul_ne_top (by norm_num) ht'
  have h8 : 8 * t * (3 * t) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top (by norm_num) ht')
      (ENNReal.mul_ne_top (by norm_num) ht')
  have h6 : (1 / 6 : ℝ≥0∞) * t ≠ ⊤ := ENNReal.mul_ne_top (by simp) ht'
  rw [ENNReal.toReal_add (ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2
      ⟨h4, ENNReal.mul_ne_top ht' ht'⟩, h8⟩) h6,
    ENNReal.toReal_add (ENNReal.add_ne_top.2 ⟨h4, ENNReal.mul_ne_top ht' ht'⟩) h8,
    ENNReal.toReal_add h4 (ENNReal.mul_ne_top ht' ht')]
  simp only [ENNReal.toReal_mul, e6, e15, ENNReal.toReal_ofNat]
  have ht0 : 0 ≤ t.toReal := ENNReal.toReal_nonneg
  nlinarith

end BonsaiProof.Numerics.IcmTotal
