import BonsaiProof.Compression.SimulationAssembly
import BonsaiProof.ROM.SharedPrfAssembly

/-!
# The transfer

The bounds of the idealized model carry over to the compression experiment
(`BonsaiSpec/Security/Compression.lean`) through the simulation bound
(`BonsaiProof/Compression/SimulationAssembly.lean`).

The loss `lossC` has two terms. The term of BLAKE2s, `C(N_s, 2) / 2^256`, is the probability
that two chains of BLAKE2s have one chaining value, for `N_s = q + 2^35 qs + 3 + 2^16 · 427`
chaining values. It is quadratic in `q`, so it is no lower-order term: below `2^128` compression
queries it is at most `2^32 · q / 2^160`, and from `2^128` compression queries on the bound with
the constant `2^32` is at least 1. The term of BLAKE2b, `lossB`, is added to `η`.

- `choose_blake2sBudget_le`, `lossS_le`: the term of BLAKE2s is at most `2^32 · q / 2^160` for
  `1 ≤ q < 2^128`.
- `lossB`, `lossB_le`: the term of BLAKE2b is at most `2^323 / 2^512` for `q ≤ 2^160`.
- `boundC_of_bound`: a bound of the idealized model with constants `c` and `c₀ = 0` gives the
  bound of the compression model with `c + 2^32` and `lossB` added to `η`.
- `custody_eta_lossB_le`, `regular_eta_lossB_le`: the lower-order terms with `lossB` are at most
  `2^-160`.
-/

open OracleSpec OracleComp ENNReal NNReal

namespace BonsaiProof.Compression

open BonsaiSpec BonsaiSpec.Scheme BonsaiSpec.Security BonsaiProof.ROM

/-! ## The term of BLAKE2s -/

set_option exponentiation.threshold 600 in
/-- `C(N_s, 2) ≤ q · 2^128` for `1 ≤ q < 2^128` and `qs ≤ 2^28`. -/
theorem choose_blake2sBudget_le {q qs : ℕ} (hq1 : 1 ≤ q) (hq : q < 2 ^ 128)
    (hqs : qs ≤ 2 ^ 28) : (blake2sBudget q qs).choose 2 ≤ q * 2 ^ 128 := by
  have hh : qs * 2 ^ 35 + (3 + 2 ^ 16 * 427) ≤ 2 ^ 63 + 2 ^ 25 := by omega
  obtain ⟨h, hdef⟩ : ∃ h, h = qs * 2 ^ 35 + (3 + 2 ^ 16 * 427) := ⟨_, rfl⟩
  rw [← hdef] at hh
  have hN : blake2sBudget q qs = q + h := by rw [hdef, blake2sBudget, add_assoc]
  rw [hN, Nat.choose_two_right]
  refine Nat.div_le_of_le_mul ?_
  have h1 : q * q ≤ q * 2 ^ 128 := Nat.mul_le_mul_left q hq.le
  have h2 : q * (2 * h) ≤ q * (2 * (2 ^ 63 + 2 ^ 25)) :=
    Nat.mul_le_mul_left q (Nat.mul_le_mul_left 2 hh)
  have h3 : h * h ≤ q * ((2 ^ 63 + 2 ^ 25) * (2 ^ 63 + 2 ^ 25)) :=
    (Nat.mul_le_mul hh hh).trans (Nat.le_mul_of_pos_left _ hq1)
  calc (q + h) * (q + h - 1) ≤ (q + h) * (q + h) := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    _ = q * q + q * (2 * h) + h * h := by ring
    _ ≤ q * 2 ^ 128 + q * (2 * (2 ^ 63 + 2 ^ 25)) +
        q * ((2 ^ 63 + 2 ^ 25) * (2 ^ 63 + 2 ^ 25)) := Nat.add_le_add (Nat.add_le_add h1 h2) h3
    _ = q * (2 ^ 128 + 2 * (2 ^ 63 + 2 ^ 25) + (2 ^ 63 + 2 ^ 25) * (2 ^ 63 + 2 ^ 25)) := by ring
    _ ≤ q * (2 * 2 ^ 128) := Nat.mul_le_mul_left _ (by norm_num)
    _ = 2 * (q * 2 ^ 128) := by ring

set_option exponentiation.threshold 600 in
/-- **The term of BLAKE2s.** For `1 ≤ q < 2^128` and `qs ≤ 2^28`, the probability that two chains
of BLAKE2s have one chaining value is at most `2^32 · q / 2^160`. -/
theorem lossS_le {q qs : ℕ} (hq1 : 1 ≤ q) (hq : q < 2 ^ 128) (hqs : qs ≤ 2 ^ 28) :
    (((blake2sBudget q qs).choose 2 : ℕ) : ℝ≥0∞) / 2 ^ 256 ≤ 2 ^ 32 * q / 2 ^ 160 := by
  have h := choose_blake2sBudget_le hq1 hq hqs
  have h2 : (2 : ℝ≥0∞) ^ 128 ≠ 0 := by positivity
  have h2' : (2 : ℝ≥0∞) ^ 128 ≠ ⊤ := by simp
  have h3 : (2 : ℝ≥0∞) ^ 32 ≠ 0 := by positivity
  have h3' : (2 : ℝ≥0∞) ^ 32 ≠ ⊤ := by simp
  calc (((blake2sBudget q qs).choose 2 : ℕ) : ℝ≥0∞) / 2 ^ 256
      ≤ ((q * 2 ^ 128 : ℕ) : ℝ≥0∞) / 2 ^ 256 := ENNReal.div_le_div_right (Nat.cast_le.2 h) _
    _ = (q : ℝ≥0∞) / 2 ^ 128 := by
        rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
          show (2 : ℝ≥0∞) ^ 256 = 2 ^ 128 * 2 ^ 128 by rw [← pow_add],
          ENNReal.mul_div_mul_right _ _ h2 h2']
    _ = 2 ^ 32 * q / 2 ^ 160 := by
        rw [mul_comm, show (2 : ℝ≥0∞) ^ 160 = 2 ^ 128 * 2 ^ 32 by rw [← pow_add],
          ENNReal.mul_div_mul_right _ _ h3 h3']

/-- From `2^128` compression queries on, `2^32 · q / 2^160` is at least 1. -/
theorem one_le_of_le {q : ℕ} (hq : 2 ^ 128 ≤ q) : (1 : ℝ≥0∞) ≤ 2 ^ 32 * q / 2 ^ 160 := by
  rw [ENNReal.le_div_iff_mul_le (Or.inl (by positivity)) (Or.inl (by simp)), one_mul]
  have h1 : (2 : ℝ≥0∞) ^ 160 = 2 ^ 32 * 2 ^ 128 := by rw [← pow_add]
  have h2 : (2 : ℝ≥0∞) ^ 128 ≤ (q : ℝ≥0∞) := by exact_mod_cast hq
  rw [h1]
  gcongr

/-! ## The term of BLAKE2b -/

/-- The term of BLAKE2b of the loss: two chains of BLAKE2b with one chaining value. -/
noncomputable def lossB (q qs : ℕ) : ℝ≥0∞ :=
  (blake2bBudget q qs ^ 2 + 5 * blake2bBudget q qs : ℕ) / 2 ^ 512

/-- The loss is its term of BLAKE2s and its term of BLAKE2b. -/
theorem lossC_eq (q qs : ℕ) :
    lossC q qs = ((blake2sBudget q qs).choose 2 : ℕ) / 2 ^ 256 + lossB q qs := rfl

set_option exponentiation.threshold 600 in
/-- `N_b² + 5 N_b ≤ 2^323` for `q ≤ 2^160` and `qs ≤ 2^28`. -/
theorem blake2bBudget_sq_le {q qs : ℕ} (hq : q ≤ 2 ^ 160) (hqs : qs ≤ 2 ^ 28) :
    blake2bBudget q qs ^ 2 + 5 * blake2bBudget q qs ≤ 2 ^ 323 := by
  have hb : blake2bBudget q qs ≤ 2 ^ 160 + 2 ^ 125 := by
    unfold blake2bBudget
    have : qs * 2 ^ 96 ≤ 2 ^ 28 * 2 ^ 96 := Nat.mul_le_mul_right _ hqs
    have h2 : (2 : ℕ) ^ 160 + 2 ^ 28 * 2 ^ 96 + 2 ^ 64 ≤ 2 ^ 160 + 2 ^ 125 := by norm_num
    omega
  calc blake2bBudget q qs ^ 2 + 5 * blake2bBudget q qs
      ≤ (2 ^ 160 + 2 ^ 125) ^ 2 + 5 * (2 ^ 160 + 2 ^ 125) := by gcongr
    _ ≤ 2 ^ 323 := by norm_num

/-- `lossB q qs ≤ 2^323 / 2^512`. -/
theorem lossB_le {q qs : ℕ} (hq : q ≤ 2 ^ 160) (hqs : qs ≤ 2 ^ 28) :
    lossB q qs ≤ ((2 ^ 323 : ℕ) : ℝ≥0∞) / 2 ^ 512 :=
  ENNReal.div_le_div_right (Nat.cast_le.2 (blake2bBudget_sq_le hq hqs)) _

set_option exponentiation.threshold 600 in
/-- **The lower-order terms of the custody bound with the loss.** For `q ≤ 2^160` and
`qs ≤ 2^28`, the lower-order term of `custody_release_shared_prf` plus `lossB` is at most
`2^-160`. -/
theorem custody_eta_lossB_le {q qs E : ℕ} (hq : q ≤ 2 ^ 160) (hqs : qs ≤ 2 ^ 28) (hE : 200 ≤ E) :
    2 / 2 ^ E + (q * qs : ℕ) / 2 ^ 512 + ((q + qs) ^ 2 : ℕ) / 2 ^ 513 + lossB q qs ≤
      (1 / 2 ^ 160 : ℝ≥0∞) := by
  have h1 : q * qs ≤ 2 ^ 188 := (Nat.mul_le_mul hq hqs).trans_eq (by norm_num)
  have h2 : (q + qs) ^ 2 ≤ 2 ^ 322 :=
    (Nat.pow_le_pow_left (Nat.add_le_add hq hqs) 2).trans (by norm_num)
  have key : 2 / 2 ^ 200 + ((2 ^ 188 : ℕ) : ℝ≥0) / 2 ^ 512 + ((2 ^ 322 : ℕ) : ℝ≥0) / 2 ^ 513 +
      ((2 ^ 323 : ℕ) : ℝ≥0) / 2 ^ 512 ≤ 1 / 2 ^ 160 := by
    rw [← NNReal.coe_le_coe]
    push_cast
    norm_num
  have key' := ENNReal.coe_le_coe.2 key
  rw [ENNReal.coe_add, ENNReal.coe_add, ENNReal.coe_add,
    Numerics.FinishConstants.coe_div_two_pow, Numerics.FinishConstants.coe_div_two_pow,
    Numerics.FinishConstants.coe_div_two_pow, Numerics.FinishConstants.coe_div_two_pow,
    Numerics.FinishConstants.coe_div_two_pow, ENNReal.coe_one, ENNReal.coe_ofNat,
    ENNReal.coe_natCast, ENNReal.coe_natCast, ENNReal.coe_natCast] at key'
  exact (add_le_add (add_le_add (add_le_add
    (ENNReal.div_le_div_left (pow_le_pow_right₀ one_le_two hE) 2)
    (ENNReal.div_le_div_right (Nat.cast_le.2 h1) _))
    (ENNReal.div_le_div_right (Nat.cast_le.2 h2) _)) (lossB_le hq hqs)).trans key'

set_option exponentiation.threshold 600 in
/-- **The lower-order terms of the regular bound with the loss.** For `q ≤ 2^160` and
`qs ≤ 2^21`, the lower-order term of `regular_release_shared_prf` plus `lossB` is at most
`2^-160`. -/
theorem regular_eta_lossB_le {q qs E : ℕ} {t : ℝ≥0∞} (hq : q ≤ 2 ^ 160) (hqs : qs ≤ 2 ^ 21)
    (hE : 200 ≤ E) (ht : t ≤ 1 / 2 ^ 189) :
    2 / 2 ^ E + t + lossB q qs ≤ (1 / 2 ^ 160 : ℝ≥0∞) := by
  have key : 2 / 2 ^ 200 + 1 / 2 ^ 189 + ((2 ^ 323 : ℕ) : ℝ≥0) / 2 ^ 512 ≤
      (1 / 2 ^ 160 : ℝ≥0) := by
    rw [← NNReal.coe_le_coe]
    push_cast
    norm_num
  have key' := ENNReal.coe_le_coe.2 key
  rw [ENNReal.coe_add, ENNReal.coe_add, Numerics.FinishConstants.coe_div_two_pow,
    Numerics.FinishConstants.coe_div_two_pow, Numerics.FinishConstants.coe_div_two_pow,
    Numerics.FinishConstants.coe_div_two_pow, ENNReal.coe_one, ENNReal.coe_ofNat,
    ENNReal.coe_natCast] at key'
  exact (add_le_add (add_le_add (ENNReal.div_le_div_left (pow_le_pow_right₀ one_le_two hE) 2) ht)
    (lossB_le hq (hqs.trans (by norm_num)))).trans key'

/-! ## The transfer -/

/-- **The transfer.** A bound of the idealized model with constants `c` and `c₀ = 0`, for a
signing budget of at most `2^28`, gives the bound of the compression model with the constant
`c + 2^32` and `lossB` added to `η`: an adversary of cost zero has advantage zero, below `2^128`
compression queries the simulation bound applies, and from `2^128` on the bound is at least 1. -/
theorem boundC_of_bound {mode : Mode} {c : ℝ≥0∞} {η : ℕ → ℕ → ℝ≥0∞}
    (hB : Statements.Bound mode c 0 η) (hbud : signingBudget mode ≤ 2 ^ 28) :
    Security.Compression.BoundC mode (c + 2 ^ 32) 0 fun q qs => η q qs + lossB q qs := by
  intro A q qs hs hA
  rw [securityBits_eq, add_zero]
  rcases Nat.eq_zero_or_pos q with rfl | hq1
  · rw [advantage_eq_zero mode A hA]
    exact zero_le
  by_cases hq : q < 2 ^ 128
  · have h1 := simulates mode A q qs hA
    have h2 := hB (simAdversary A) q qs hs (simAdversary_queryBound hA)
    rw [securityBits_eq, add_zero] at h2
    have h3 := lossS_le hq1 hq (hs.trans hbud)
    calc Security.Compression.advantage mode A
        ≤ Games.advantage mode (simAdversary A) + lossC q qs := h1
      _ ≤ (c * q / 2 ^ 160 + η q qs) + (2 ^ 32 * q / 2 ^ 160 + lossB q qs) :=
          add_le_add h2 (add_le_add h3 le_rfl)
      _ = (c + 2 ^ 32) * q / 2 ^ 160 + (η q qs + lossB q qs) := by
          rw [add_mul, ENNReal.add_div]
          ring
  · have h1 : Security.Compression.advantage mode A ≤ 1 := by
      unfold Security.Compression.advantage
      exact prEvent_le_one _
    refine h1.trans ((one_le_of_le (not_lt.1 hq)).trans (le_add_right ?_))
    gcongr
    exact le_add_self

end BonsaiProof.Compression
