import Mathlib.Basic.ENNReal.Real
import Mathlib.Basic.ENNReal.Inv
import Mathlib.Basic.ENNReal.Operations
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The total of the compression model with class counts, in `ℝ≥0∞`

The arithmetic of `BonsaiProof/Numerics/IcmConstants.lean` for the quantities of the proof, which
are extended non-negative reals. Write `t = q / 2^160`; the released constant is `63/8`.

- `selfBound`: the sum `X` of the bounds of the six SM-UD hops, with `X ≤ a + 5 t X` for the
  weighted count `a` of their classes in the last hybrid, is at most `63/23 · a` wherever
  `63/8 · t ≤ 1`.
- `hiddenBound`: the bound `Y` of a hidden-input hop, with `Y ≤ a + t Y` for its class count `a`
  in the real world, is at most `63/55 · a` there.
- `total_le`: with weighted counts `a₁ + a₂ ≤ 4 t` in the last hybrid, `a₁ ≤ t` that of the six
  hops, the term `t²` of the hop for SK.prf, the transfers `8 t X`, the second-order terms
  `2 t Y + 2 t Y'` of the hidden inputs of SM-PRE and T-openPRE (each notion is at most twice its
  bound) and a term `s t` with `s ≤ 3/8`, the total is at most `63/8 · t` there. The term `s t`
  holds the covered digests, which are charged to the budget `q` and not to a class (`t/8` for
  custody keys, `t/4` for regular keys), the summands of second order of the digit hash and of
  the key `K`, and the terms of lower order, which are below `t/16` each for `q ≥ 1`.
- `sum_le`: **the sum of the bounds of the hops** is at most `63/8 · t`, from the bound of each
  hop by the count of its class, the self-bounding hops, the transfer of the counts of `game3`
  and of hybrid 0 to the last hybrid, and the count of the last hybrid.
- `inv_two_pow_add`, `two_pow_mul_inv`, `inv_two_pow_le`, `natCast_mul_inv_le`,
  `le_of_mul_inv_le`, `three_eighths`: powers of two and numerals in `ℝ≥0∞`, for the numbers of
  the assembly.
-/

open ENNReal NNReal

namespace BonsaiProof.Numerics.IcmTotal

/-- `63/8 · t ≤ 1` gives `t` finite and `t ≤ 8/63` in `ℝ≥0`. -/
theorem toNNReal_le {t : ℝ≥0∞} (ht : 63 / 8 * t ≤ 1) :
    t ≠ ⊤ ∧ 63 / 8 * t.toNNReal ≤ 1 := by
  have h : t ≠ ⊤ := fun h => by
    rw [h, ENNReal.mul_top (by norm_num)] at ht
    exact absurd ht (by simp)
  refine ⟨h, ?_⟩
  lift t to ℝ≥0 using h
  have e : (63 / 8 : ℝ≥0∞) = ((63 / 8 : ℝ≥0) : ℝ≥0∞) := by
    rw [ENNReal.coe_div (by norm_num)]
    norm_num
  rw [e, ← ENNReal.coe_mul, ← ENNReal.coe_one, ENNReal.coe_le_coe] at ht
  simpa using ht

/-- **The six hops bound themselves.** If `X` is finite, `X ≤ a + 5 t X` and `63/8 · t ≤ 1`,
then `X ≤ 63/23 · a`. -/
theorem selfBound {t X a : ℝ≥0∞} (hX : X ≠ ⊤) (ht : 63 / 8 * t ≤ 1)
    (h : X ≤ a + 5 * t * X) : X ≤ 63 / 23 * a := by
  obtain ⟨ht', htr⟩ := toNNReal_le ht
  rcases eq_or_ne a ⊤ with rfl | ha
  · rw [ENNReal.mul_top (by norm_num)]
    exact le_top
  lift X to ℝ≥0 using hX
  lift t to ℝ≥0 using ht'
  lift a to ℝ≥0 using ha
  simp only [ENNReal.toNNReal_coe] at htr
  have e1 : (63 / 23 : ℝ≥0∞) = ((63 / 23 : ℝ≥0) : ℝ≥0∞) := by
    rw [ENNReal.coe_div (by norm_num)]; norm_num
  rw [e1]
  norm_cast at h ⊢
  rw [← NNReal.coe_le_coe] at h htr ⊢
  push_cast at h htr ⊢
  nlinarith [mul_le_mul_of_nonneg_left htr X.coe_nonneg]

/-- **A hidden-input hop bounds itself.** If `Y` is finite, `Y ≤ a + t Y` and `63/8 · t ≤ 1`,
then `Y ≤ 63/55 · a`. -/
theorem hiddenBound {t Y a : ℝ≥0∞} (hY : Y ≠ ⊤) (ht : 63 / 8 * t ≤ 1)
    (h : Y ≤ a + t * Y) : Y ≤ 63 / 55 * a := by
  obtain ⟨ht', htr⟩ := toNNReal_le ht
  rcases eq_or_ne a ⊤ with rfl | ha
  · rw [ENNReal.mul_top (by norm_num)]
    exact le_top
  lift Y to ℝ≥0 using hY
  lift t to ℝ≥0 using ht'
  lift a to ℝ≥0 using ha
  simp only [ENNReal.toNNReal_coe] at htr
  have e1 : (63 / 55 : ℝ≥0∞) = ((63 / 55 : ℝ≥0) : ℝ≥0∞) := by
    rw [ENNReal.coe_div (by norm_num)]; norm_num
  rw [e1]
  norm_cast at h ⊢
  rw [← NNReal.coe_le_coe] at h htr ⊢
  push_cast at h htr ⊢
  nlinarith [mul_le_mul_of_nonneg_left htr Y.coe_nonneg]

/-- **The total.** Wherever `63/8 · t ≤ 1`: with `X ≤ a₁ + 5 t X`, `a₁ ≤ t`, `a₁ + a₂ ≤ 4 t`, the
hidden-input bounds `Y ≤ y + t Y`, `Y' ≤ y' + t Y'` with `y, y' ≤ t`, and `s ≤ 3/8`, the sum
`a₁ + a₂ + t² + 8 t X + 2 t Y + 2 t Y' + s t` is at most `63/8 · t`. -/
theorem total_le {t X a₁ a₂ Y Y' y y' s : ℝ≥0∞} (hX : X ≠ ⊤) (hY : Y ≠ ⊤) (hY' : Y' ≠ ⊤)
    (ht : 63 / 8 * t ≤ 1) (h : X ≤ a₁ + 5 * t * X) (ha₁ : a₁ ≤ t) (ha : a₁ + a₂ ≤ 4 * t)
    (hYb : Y ≤ y + t * Y) (hy : y ≤ t) (hYb' : Y' ≤ y' + t * Y') (hy' : y' ≤ t)
    (hs : s ≤ 3 / 8) :
    a₁ + a₂ + t * t + 8 * t * X + 2 * t * Y + 2 * t * Y' + s * t ≤ 63 / 8 * t := by
  obtain ⟨ht', htr⟩ := toNNReal_le ht
  have hX3 := (selfBound hX ht h).trans (mul_le_mul_right ha₁ _)
  have hY3 := (hiddenBound hY ht hYb).trans (mul_le_mul_right hy _)
  have hY3' := (hiddenBound hY' ht hYb').trans (mul_le_mul_right hy' _)
  have h1 : a₁ + a₂ + t * t + 8 * t * X + 2 * t * Y + 2 * t * Y' + s * t ≤
      4 * t + t * t + 8 * t * (63 / 23 * t) + 2 * t * (63 / 55 * t) + 2 * t * (63 / 55 * t) +
        3 / 8 * t := by
    gcongr
  refine h1.trans ?_
  lift t to ℝ≥0 using ht'
  simp only [ENNReal.toNNReal_coe] at htr
  have e1 : (63 / 23 : ℝ≥0∞) = ((63 / 23 : ℝ≥0) : ℝ≥0∞) := by
    rw [ENNReal.coe_div (by norm_num)]; norm_num
  have e2 : (63 / 55 : ℝ≥0∞) = ((63 / 55 : ℝ≥0) : ℝ≥0∞) := by
    rw [ENNReal.coe_div (by norm_num)]; norm_num
  have e3 : (3 / 8 : ℝ≥0∞) = ((3 / 8 : ℝ≥0) : ℝ≥0∞) := by
    rw [ENNReal.coe_div (by norm_num)]; norm_num
  have e4 : (63 / 8 : ℝ≥0∞) = ((63 / 8 : ℝ≥0) : ℝ≥0∞) := by
    rw [ENNReal.coe_div (by norm_num)]; norm_num
  rw [e1, e2, e3, e4]
  norm_cast
  rw [← NNReal.coe_le_coe] at htr ⊢
  push_cast at htr ⊢
  nlinarith [mul_le_mul_of_nonneg_left htr t.coe_nonneg, t.coe_nonneg]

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

/-- `q · 2^-(j+d) ≤ 2^-j` gives `q ≤ 2^d`, for a natural number `q`. -/
theorem le_of_mul_inv_le {q j d : ℕ} (h : (q : ℝ≥0∞) * (1 / 2 ^ (j + d)) ≤ 1 / 2 ^ j) :
    q ≤ 2 ^ d := by
  rw [inv_two_pow_add, mul_left_comm] at h
  have h0 : (1 : ℝ≥0∞) / 2 ^ j ≠ 0 := by simp
  have hT : (1 : ℝ≥0∞) / 2 ^ j ≠ ⊤ := by simp
  have h1 : (q : ℝ≥0∞) * (1 / 2 ^ d) ≤ 1 :=
    (ENNReal.mul_le_mul_iff_right h0 hT).1 (h.trans_eq (mul_one _).symm)
  rw [mul_one_div, ENNReal.div_le_iff (by positivity) (by simp), one_mul] at h1
  exact_mod_cast h1

/-- `3/8 = 1/4 + (1/16 + 1/16)`. -/
theorem three_eighths : (3 / 8 : ℝ≥0∞) = 1 / 4 + (1 / 16 + 1 / 16) := by
  have e1 : (3 / 8 : ℝ≥0∞) = ((3 / 8 : ℝ≥0) : ℝ≥0∞) := by
    rw [ENNReal.coe_div (by norm_num)]; norm_num
  have e2 : (1 / 4 : ℝ≥0∞) = ((1 / 4 : ℝ≥0) : ℝ≥0∞) := by
    rw [ENNReal.coe_div (by norm_num)]; norm_num
  have e3 : (1 / 16 : ℝ≥0∞) = ((1 / 16 : ℝ≥0) : ℝ≥0∞) := by
    rw [ENNReal.coe_div (by norm_num)]; norm_num
  rw [e1, e2, e3, ← ENNReal.coe_add, ← ENNReal.coe_add, ENNReal.coe_inj, ← NNReal.coe_inj]
  push_cast
  norm_num

/-! ## The sum of the hops -/

/-- `63/8 · t ≤ 1` gives `4 t ≤ 1`. -/
theorem four_mul_le {t : ℝ≥0∞} (ht : 63 / 8 * t ≤ 1) : 4 * t ≤ 1 := by
  refine (mul_le_mul_left ?_ t).trans ht
  rw [ENNReal.le_div_iff_mul_le (by norm_num) (by norm_num)]
  norm_num

/-- **The sum of the bounds of the hops.** Wherever `63/8 · t ≤ 1`. The left side is the sum of
the bounds in the order of the chain of T6-B: the keys `K`, SK.seed and SK.prf, the covered
digest, T-openPRE, the two terms of H, the two of T, the FORS leaves, the digit hash, the six
hops `X`, and SM-TCR and SM-PRE in the chains, then the exhausted searches. The letters `G`
are counts in `game3`, `Rg` is a count in hybrid 0, and `a₁`, `A`, `U` are counts in the last
hybrid, each times `2^-160`; `hmove` moves the first two kinds to the last hybrid, and `hcount`
is the count there, at most 4 for one query. The terms `η`, `E` and `E'` are of lower order;
`hsm` puts them, with the term `Rc` of the covered digests and the summands `Gx` and `Kq` of
second order, below `s t`. -/
theorem sum_le {t X a₁ A U Y Y' K Kq S P Cd Rc Gs Gk Gf Gh Gb Gr Go Rg Gx ηK ηP ηI ηT E E' s :
      ℝ≥0∞}
    (hX : X ≠ ⊤) (hY : Y ≠ ⊤) (hY' : Y' ≠ ⊤) (ht : 63 / 8 * t ≤ 1)
    (hK : K ≤ Kq + ηK) (hS : S ≤ Gs + t * P) (hP : P ≤ Gk + ηP) (hGk : Gk ≤ t)
    (hXb : X ≤ a₁ + 5 * t * X) (ha₁ : a₁ ≤ t)
    (hYb : Y ≤ U + t * Y) (hU : U ≤ t) (hYb' : Y' ≤ Gf + t * Y') (hGf : Gf ≤ t)
    (hmove : Gs + Gk + Cd + 3 * Gf + Gh + Gb + Gr + Go + Rg ≤ A + 3 * t * (X + E))
    (hcount : a₁ + (A + 3 * U) ≤ 4 * t)
    (hsm : Rc + Gx + Kq + (ηK + (ηP + ηP) + ηI + (ηT + ηT) + (E + E + E')) ≤ s * t)
    (hs : s ≤ 3 / 8) :
    K + S + P + ((Cd + Rc + ηI) + 2 * Y' + Gh + Gb + (Gr + ηT) + (Go + ηT) + Gf +
        ((Rg + Gx + (t * E + E)) + (X + (U + 2 * Y))) + E') ≤ 63 / 8 * t := by
  have h4 := four_mul_le ht
  have ht1 : t ≤ 1 := (le_mul_of_one_le_left zero_le (by norm_num)).trans h4
  have hT := total_le (a₂ := A + 3 * U) hX hY hY' ht hXb ha₁ hcount hYb hU hYb' hGf hs
  calc K + S + P + ((Cd + Rc + ηI) + 2 * Y' + Gh + Gb + (Gr + ηT) + (Go + ηT) + Gf +
        ((Rg + Gx + (t * E + E)) + (X + (U + 2 * Y))) + E')
      ≤ (Kq + ηK) + (Gs + t * (Gk + ηP)) + (Gk + ηP) + ((Cd + Rc + ηI) + 2 * (Gf + t * Y') +
          Gh + Gb + (Gr + ηT) + (Go + ηT) + Gf +
          ((Rg + Gx + (t * E + E)) + ((a₁ + 5 * t * X) + (U + 2 * (U + t * Y)))) + E') := by
        gcongr
        exact hS.trans (by gcongr)
    _ = (Gs + Gk + Cd + 3 * Gf + Gh + Gb + Gr + Go + Rg) +
          (a₁ + 3 * U + t * Gk + 5 * t * X + 2 * t * Y + 2 * t * Y' + t * ηP + t * E) +
          (Rc + Gx + Kq + (ηK + ηP + ηI + ηT + ηT + E + E')) := by ring
    _ ≤ (A + 3 * t * (X + E)) +
          (a₁ + 3 * U + t * t + 5 * t * X + 2 * t * Y + 2 * t * Y' + 1 * ηP + t * E) +
          (Rc + Gx + Kq + (ηK + ηP + ηI + ηT + ηT + E + E')) := by gcongr
    _ = (a₁ + (A + 3 * U) + t * t + 8 * t * X + 2 * t * Y + 2 * t * Y') + 4 * t * E +
          (Rc + Gx + Kq + (ηK + ηP + ηP + ηI + ηT + ηT + E + E')) := by ring
    _ ≤ (a₁ + (A + 3 * U) + t * t + 8 * t * X + 2 * t * Y + 2 * t * Y') + 1 * E +
          (Rc + Gx + Kq + (ηK + ηP + ηP + ηI + ηT + ηT + E + E')) := by gcongr
    _ = (a₁ + (A + 3 * U) + t * t + 8 * t * X + 2 * t * Y + 2 * t * Y') +
          (Rc + Gx + Kq + (ηK + (ηP + ηP) + ηI + (ηT + ηT) + (E + E + E'))) := by ring
    _ ≤ (a₁ + (A + 3 * U) + t * t + 8 * t * X + 2 * t * Y + 2 * t * Y') + s * t := by gcongr
    _ ≤ 63 / 8 * t := hT

end BonsaiProof.Numerics.IcmTotal
