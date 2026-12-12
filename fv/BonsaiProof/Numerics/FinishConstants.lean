import BonsaiProof.Numerics.WotsCAcceptance
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Basic.ENNReal.Inv
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# The constants of the finishes (NUM3)

The constants c, c0 and η of each finish, for both modes.

Source: the release statements `CustodyBound c c₀ η` and `RegularBound c c₀ η` of
`BonsaiSpec/Security/Statements.lean`, whose docstring describes the finishes and gives these
constants. NUM3 is the arithmetic that evaluates them.

## The exhaustion part of η (PROB2)

The arithmetic of the exhausted counter searches (PROB2). A signature whose counter search is
exhausted is not produced, and the bounds charge the probability of that event to η. A search
tries `2^32` counters, and each counter is accepted with probability `p`. The probability that
all fail is `(1 - p)^(2^32)`.

* `pow_le_half_pow`: from `x^m ≤ 1/2` and `m * N ≤ n`, `x^n ≤ (1/2)^N`. The powers are never
  expanded.
* One-time counter search, `p = acceptProb 53 8 232` (NUM1): `(1 - p)^2870 ≤ 1/2`
  (`otsMiss_pow_le_half`, one comparison of two numbers of 459,200 bits by kernel evaluation), so
  `(1 - p)^(2^32) ≤ 2^(-1496504)` (`otsMiss_pow_le`). The exponent `otsExhaustionBits = 1496504`
  is `⌊2^32 / 2870⌋`; the exact value is about `2^(-1496653)`.
* Randomizer search of a regular key, `p = 2^(-9)`: `(1 - 2^(-9))^355 ≤ 1/2`, so
  `(1 - 2^(-9))^(2^32) ≤ 2^(-12098499)` (`randomizerMiss_pow_le`). The exponent
  `randomizerExhaustionBits = 12098499` is `⌊2^32 / 355⌋`; the exact value is about
  `2^(-12114037)`.
* `mul_half_pow_le`: a union over at most `2^a` searches costs `a` bits of the exponent.
  `ots_union_le`: `2^a · (1 - p)^(2^32) ≤ 2^(-(1496504 - a))`. With `a = 33` it covers all
  one-time keys of the hypertree, of which there are fewer than `2^33`
  (`bonsai_wots_lt` in `BonsaiProof/Generic/TargetCounts.lean`);
  `BonsaiProof/ROM/Exhaustion.lean` uses `a = 194`, a union over the one-time keys on all paths
  and all `2^160` nodes that a key could sign.

## The constants of the direct finish

The arithmetic in `ℝ≥0∞` that `BonsaiProof/ROM/DirectAssembly.lean` uses.

* `custody_linear_eq`: the terms linear in `q` sum to `c · q / 2^160` with `c = 41/8 + 2 / 2^160`.
  Here `41/8 = 3 + 17/8`: one unit for the collisions of F, H and T, one for the digit hash, one
  for the hidden inputs, and `17/8` for FORS coverage. A term `q / 2^320` adds `2^(-160)`; the
  hidden inputs and FORS coverage have one each.
* `custody_eta_le`: for `q ≤ 2^160` and `qs ≤ 2^28`, the two exhaustion terms and the two terms of
  the first digest stage are together at most `2^(-160)`.
* `regular_linear_eq` and `regular_eta_le` are the same for a regular key, with
  `c = 109/16 + 2 / 2^160`. Here `109/16 = 4 + 45/16`: one more unit for the preimage of a derived
  sibling, and `45/16` for FORS coverage.
* The coverage bound of regular keys (`CoverageRegularGuess.lean` and
  `CoverageRegularBound.lean` in `BonsaiProof/ROM/`): `weight_cancel` and `weight_le` for the
  weight of a prepared randomizer, `div_le_mul_div` and `guess_le` for the constant `25/16` of the
  guessed randomizers, and `regular_cover_eta_le` for the two 512-bit terms.
  `div_le_mul_div_of_le` is `div_le_mul_div` for a constant `c/16`.

## The constants of the shared-budget finish

The arithmetic in `ℝ≥0∞` that `BonsaiProof/ROM/SharedAssembly.lean` uses.

* `shared_custody_linear_eq`: the terms linear in `q` sum to `c · q / 2^160` with
  `c = 25/8 + 2 / 2^160`. Here `25/8 = 3 + 1/8`: one unit for the target hits with the guessed
  randomizers, one for the hidden inputs, one for the query keyed by SK.prf, and `1/8` for the
  covered digests.
* `shared_regular_linear_eq` is the same for a regular key, with `c = 59/16 + 2 / 2^160`. Here
  `59/16 = 23/16 + 2 + 1/4` (`fiftyNine_sixteenths`): `23/16` for the target hits with the
  accepted randomizers, two units, and `1/4` for the covered digests.
* `div_le_mul_div_23` for the constant `23/16`.

## The constants with the query keyed by SK.prf on the shared budget

The arithmetic in `ℝ≥0∞` that `BonsaiProof/ROM/SharedPrfAssembly.lean` uses.

* `prf_custody_linear_eq`: the terms linear in `q` sum to `c · q / 2^160` with
  `c = 17/8 + 2 / 2^160`. Here `17/8 = 2 + 1/8`: one unit for the target hits with the guessed
  randomizers and the query keyed by SK.prf, one for the hidden inputs, and `1/8` for the covered
  digests.
* `prf_regular_linear_eq` is the same for a regular key, with `c = 45/16 + 2 / 2^160`. Here
  `45/16 = 25/16 + 1 + 1/4` (`fortyFive_sixteenths`).
* `one_le_mul_div_of_le`, `one_le_coe_mul_div`: a linear bound with the constant `c/16`, or
  `c/16 + x`, is at least 1 once `c · q ≥ 16 · 2^160`.
-/

namespace BonsaiProof.Numerics.FinishConstants

open WotsCAcceptance

/-! ## Powers of a miss probability -/

/-- If `x^m ≤ 1/2` for some `x` in `[0, 1]`, then `x^n ≤ (1/2)^N` whenever `m * N ≤ n`. -/
theorem pow_le_half_pow {x : ℚ} (h0 : 0 ≤ x) (h1 : x ≤ 1) {m N n : ℕ} (hm : x ^ m ≤ 1 / 2)
    (hn : m * N ≤ n) : x ^ n ≤ (1 / 2) ^ N :=
  calc x ^ n ≤ x ^ (m * N) := pow_le_pow_of_le_one h0 h1 hn
    _ = (x ^ m) ^ N := pow_mul x m N
    _ ≤ (1 / 2) ^ N := pow_le_pow_left₀ (pow_nonneg h0 m) hm N

/-- A union bound over at most `2^a` events of probability at most `(1/2)^N` each costs `a` bits:
`k · y ≤ (1/2)^(N - a)` for `0 ≤ k ≤ 2^a` and `0 ≤ y ≤ (1/2)^N`, when `a ≤ N`. -/
theorem mul_half_pow_le {k y : ℚ} {a N : ℕ} (hk : k ≤ 2 ^ a) (hy0 : 0 ≤ y)
    (hy : y ≤ (1 / 2) ^ N) (haN : a ≤ N) : k * y ≤ (1 / 2) ^ (N - a) := by
  have hsplit : ((1 : ℚ) / 2) ^ N = (1 / 2) ^ (N - a) * (1 / 2) ^ a := by
    rw [← pow_add, Nat.sub_add_cancel haN]
  have hone : (2 : ℚ) ^ a * (1 / 2) ^ a = 1 := by
    rw [← mul_pow]
    norm_num
  calc k * y ≤ 2 ^ a * (1 / 2) ^ N := mul_le_mul hk hy hy0 (by positivity)
    _ = (1 / 2) ^ (N - a) * (2 ^ a * (1 / 2) ^ a) := by rw [hsplit]; ring
    _ = (1 / 2) ^ (N - a) := by rw [hone, mul_one]

/-! ## The one-time counter search -/

/-- The number of digit hashes that WOTS+C rejects, `2^160 - |S_{53,8,232}|`. -/
def otsMissCount : ℕ := 1461148670713565371325190568204860557788684285760

/-- The probability that one counter of a one-time search is rejected is
`otsMissCount / 2^160`. -/
theorem one_sub_acceptProb_bonsai : 1 - acceptProb 53 8 232 = (otsMissCount : ℚ) / 2 ^ 160 := by
  rw [acceptProb_bonsai, otsMissCount]
  norm_num

/-- The rejection probability of one counter lies in `[0, 1]`. -/
theorem one_sub_acceptProb_bonsai_mem :
    0 ≤ 1 - acceptProb 53 8 232 ∧ 1 - acceptProb 53 8 232 ≤ 1 := by
  rw [acceptProb_bonsai]
  constructor <;> norm_num

/-- `otsMissCount^2870 · 2 ≤ (2^160)^2870`, by kernel evaluation on numbers of 459,200 bits. -/
theorem otsMissCount_pow : otsMissCount ^ 2870 * 2 ≤ (2 ^ 160) ^ 2870 := by
  decide +kernel

/-- 2870 counters of a one-time search are all rejected with probability at most `1/2`. -/
theorem otsMiss_pow_le_half : (1 - acceptProb 53 8 232) ^ 2870 ≤ 1 / 2 := by
  rw [one_sub_acceptProb_bonsai, div_pow, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  exact_mod_cast otsMissCount_pow

/-- The exponent of the exhaustion bound of a one-time counter search, `⌊2^32 / 2870⌋`. -/
def otsExhaustionBits : ℕ := 1496504

/-- **PROB2, arithmetic for a one-time counter search.** All `2^32` counters are rejected with
probability at most `2^(-1496504)`. -/
theorem otsMiss_pow_le : (1 - acceptProb 53 8 232) ^ 2 ^ 32 ≤ (1 / 2) ^ otsExhaustionBits :=
  pow_le_half_pow one_sub_acceptProb_bonsai_mem.1 one_sub_acceptProb_bonsai_mem.2
    otsMiss_pow_le_half (by norm_num [otsExhaustionBits])

/-- **A union over one-time counter searches.** A union over at most `2^a` one-time counter
searches is exhausted somewhere with probability at most `2^(-(1496504 - a))`. With `a = 33` this
covers all one-time keys of the hypertree, of which there are fewer than `2^33`
(`BonsaiProof.Generic.TargetCounts.bonsai_wots_lt`). -/
theorem ots_union_le {k : ℚ} {a : ℕ} (hk : k ≤ 2 ^ a) (ha : a ≤ otsExhaustionBits) :
    k * (1 - acceptProb 53 8 232) ^ 2 ^ 32 ≤ (1 / 2) ^ (otsExhaustionBits - a) :=
  mul_half_pow_le hk (pow_nonneg one_sub_acceptProb_bonsai_mem.1 _) otsMiss_pow_le ha

/-! ## The randomizer search of a regular key -/

/-- 355 randomizer candidates of a regular key are all rejected with probability at most
`1/2`. -/
theorem randomizerMiss_pow_le_half : (1 - 1 / 2 ^ 9 : ℚ) ^ 355 ≤ 1 / 2 := by
  have h : (511 : ℕ) ^ 355 * 2 ≤ 512 ^ 355 := by decide +kernel
  rw [show (1 - 1 / 2 ^ 9 : ℚ) = 511 / 512 by norm_num, div_pow,
    div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  exact_mod_cast h

/-- The exponent of the exhaustion bound of a randomizer search, `⌊2^32 / 355⌋`. -/
def randomizerExhaustionBits : ℕ := 12098499

/-- **PROB2, arithmetic for the randomizer search of a regular key.** All `2^32` candidates are
rejected with probability at most `2^(-12098499)`. -/
theorem randomizerMiss_pow_le :
    (1 - 1 / 2 ^ 9 : ℚ) ^ 2 ^ 32 ≤ (1 / 2) ^ randomizerExhaustionBits :=
  pow_le_half_pow (by norm_num) (by norm_num) randomizerMiss_pow_le_half
    (by norm_num [randomizerExhaustionBits])

/-- A union over at most `2^a` randomizer searches, for `a ≤ 12098499`. -/
theorem randomizer_union_le {k : ℚ} {a : ℕ} (hk : k ≤ 2 ^ a) (ha : a ≤ randomizerExhaustionBits) :
    k * (1 - 1 / 2 ^ 9 : ℚ) ^ 2 ^ 32 ≤ (1 / 2) ^ (randomizerExhaustionBits - a) :=
  mul_half_pow_le hk (pow_nonneg (by norm_num) _) randomizerMiss_pow_le ha

/-! ## The constants of the direct finish -/

section Direct

open ENNReal NNReal

/-- Division by a power of two commutes with the coercion from `ℝ≥0` to `ℝ≥0∞`. -/
theorem coe_div_two_pow (x : ℝ≥0) (k : ℕ) :
    ((x / 2 ^ k : ℝ≥0) : ℝ≥0∞) = (x : ℝ≥0∞) / 2 ^ k := by
  rw [ENNReal.coe_div (by positivity), ENNReal.coe_pow, ENNReal.coe_ofNat]

/-- **The linear terms of the custody bound.** Three units of `q / 2^160` (the collisions of F, H
and T, the digit hash, and the hidden inputs) with the term `q / 2^320` of the hidden inputs, and
the linear terms `17/8 · q / 2^160 + q / 2^320` of FORS coverage, sum to `c · q / 2^160` with
`c = 41/8 + 2 / 2^160`. -/
theorem custody_linear_eq (q : ℝ≥0∞) :
    3 * q / 2 ^ 160 + q / 2 ^ 320 + (17 / 8 * q / 2 ^ 160 + q / 2 ^ 320) =
      ((41 / 8 + 2 / 2 ^ 160 : ℝ≥0) : ℝ≥0∞) * q / 2 ^ 160 := by
  have h41 : ((41 / 8 : ℝ≥0) : ℝ≥0∞) = 3 + 17 / 8 := by
    rw [show (41 / 8 : ℝ≥0) = 3 + 17 / 8 by norm_num, ENNReal.coe_add,
      ENNReal.coe_div (by norm_num)]
    rfl
  have h320 : ((2 : ℝ≥0∞) ^ 320)⁻¹ = (2 ^ 160)⁻¹ * (2 ^ 160)⁻¹ := by
    rw [ENNReal.inv_pow, ENNReal.inv_pow, ← pow_add]
  rw [ENNReal.coe_add, coe_div_two_pow, ENNReal.coe_ofNat, h41]
  simp only [div_eq_mul_inv, h320]
  ring

set_option exponentiation.threshold 513 in
/-- **The lower-order terms of the custody bound.** For `q ≤ 2^160` hash queries and
`qs ≤ 2^28` signing queries, the exhaustion terms `2 / 2^E`, with `E ≥ 200`, and the two terms of
the first digest stage are together at most `2^(-160)`. -/
theorem custody_eta_le {q qs E : ℕ} (hq : q ≤ 2 ^ 160) (hqs : qs ≤ 2 ^ 28) (hE : 200 ≤ E) :
    2 / 2 ^ E + (q * qs : ℕ) / 2 ^ 512 + ((q + qs) ^ 2 : ℕ) / 2 ^ 513 ≤
      (1 / 2 ^ 160 : ℝ≥0∞) := by
  have h1 : q * qs ≤ 2 ^ 188 := (Nat.mul_le_mul hq hqs).trans_eq (by norm_num)
  have h2 : (q + qs) ^ 2 ≤ 2 ^ 322 :=
    (Nat.pow_le_pow_left (Nat.add_le_add hq hqs) 2).trans (by norm_num)
  have key : 2 / 2 ^ 200 + ((2 ^ 188 : ℕ) : ℝ≥0) / 2 ^ 512 + ((2 ^ 322 : ℕ) : ℝ≥0) / 2 ^ 513 ≤
      1 / 2 ^ 160 := by
    rw [← NNReal.coe_le_coe]
    push_cast
    norm_num
  have key' := ENNReal.coe_le_coe.2 key
  rw [ENNReal.coe_add, ENNReal.coe_add, coe_div_two_pow, coe_div_two_pow, coe_div_two_pow,
    coe_div_two_pow, ENNReal.coe_one, ENNReal.coe_ofNat, ENNReal.coe_natCast,
    ENNReal.coe_natCast] at key'
  exact (add_le_add (add_le_add (ENNReal.div_le_div_left (pow_le_pow_right₀ one_le_two hE) 2)
    (ENNReal.div_le_div_right (Nat.cast_le.2 h1) _))
    (ENNReal.div_le_div_right (Nat.cast_le.2 h2) _)).trans key'

/-- **The linear terms of the regular bound.** The three units of `q / 2^160` and the term
`q / 2^320` of `custody_linear_eq`, one unit for the preimage of a derived sibling, and the linear
terms `45/16 · q / 2^160 + q / 2^320` of FORS coverage, sum to `c · q / 2^160` with
`c = 109/16 + 2 / 2^160`. -/
theorem regular_linear_eq (q : ℝ≥0∞) :
    3 * q / 2 ^ 160 + q / 2 ^ 320 + q / 2 ^ 160 + (45 / 16 * q / 2 ^ 160 + q / 2 ^ 320) =
      ((109 / 16 + 2 / 2 ^ 160 : ℝ≥0) : ℝ≥0∞) * q / 2 ^ 160 := by
  have h109 : ((109 / 16 : ℝ≥0) : ℝ≥0∞) = 4 + 45 / 16 := by
    rw [show (109 / 16 : ℝ≥0) = 4 + 45 / 16 by norm_num, ENNReal.coe_add,
      ENNReal.coe_div (by norm_num)]
    rfl
  have h320 : ((2 : ℝ≥0∞) ^ 320)⁻¹ = (2 ^ 160)⁻¹ * (2 ^ 160)⁻¹ := by
    rw [ENNReal.inv_pow, ENNReal.inv_pow, ← pow_add]
  rw [ENNReal.coe_add, coe_div_two_pow, ENNReal.coe_ofNat, h109]
  simp only [div_eq_mul_inv, h320]
  ring

/-- **The lower-order terms of the regular bound.** The exhaustion terms `2 / 2^E`, with
`E ≥ 200`, and a term of at most `2^(-189)` (the first digest stage, `regularCoverEta_le` in
`BonsaiProof/ROM/CoverageRegularBound.lean`) are together at most `2^(-160)`. -/
theorem regular_eta_le {E : ℕ} {t : ℝ≥0∞} (hE : 200 ≤ E) (ht : t ≤ 1 / 2 ^ 189) :
    2 / 2 ^ E + t ≤ 1 / 2 ^ 160 := by
  have key : 2 / 2 ^ 200 + 1 / 2 ^ 189 ≤ (1 / 2 ^ 160 : ℝ≥0) := by
    rw [← NNReal.coe_le_coe]
    push_cast
    norm_num
  have key' := ENNReal.coe_le_coe.2 key
  rw [ENNReal.coe_add, coe_div_two_pow, coe_div_two_pow, coe_div_two_pow, ENNReal.coe_one,
    ENNReal.coe_ofNat] at key'
  exact (add_le_add (ENNReal.div_le_div_left (pow_le_pow_right₀ one_le_two hE) 2) ht).trans key'

/-- The weight `a / m` cancels the probability `1 / a` and the factor `1 - τ / N`, for
`m + τ = N`. -/
theorem weight_cancel {a : ℝ≥0∞} (ha : a ≠ 0) (haT : a ≠ ⊤) (m : ℕ) :
    1 / a * (a / m) = 1 / (m : ℝ≥0∞) := by
  rw [one_div, ENNReal.div_eq_inv_mul, mul_left_comm, ENNReal.inv_mul_cancel ha haT, mul_one,
    one_div]

@[inherit_doc weight_cancel]
theorem weight_le {a : ℝ≥0∞} (ha : a ≠ 0) (haT : a ≠ ⊤) {m τ N : ℕ} (hm : m ≠ 0)
    (hN : m + τ = N) : 1 / (N : ℝ≥0∞) ≤ 1 / a * (a / m) * (1 - (τ : ℝ≥0∞) / N) := by
  have hN0 : (N : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hNT : (N : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top N
  have hsub : (m : ℝ≥0∞) / N ≤ 1 - (τ : ℝ≥0∞) / N := by
    refine ENNReal.le_sub_of_add_le_right
      (ENNReal.div_ne_top (ENNReal.natCast_ne_top τ) hN0) (le_of_eq ?_)
    rw [ENNReal.div_add_div_same, ← Nat.cast_add, hN]
    exact ENNReal.div_self hN0 hNT
  refine le_trans (le_of_eq ?_) (mul_le_mul_right hsub _)
  rw [weight_cancel ha haT m, one_div, one_div, div_eq_mul_inv, ← mul_assoc,
    ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr hm) (ENNReal.natCast_ne_top m), one_mul]

/-- A ratio of natural numbers is at most `c/16` times another with the same numerator. -/
theorem div_le_mul_div_of_le {c q m N : ℕ} (hm : m ≠ 0) (hN : N ≠ 0) (h : 16 * N ≤ c * m) :
    (q : ℝ≥0∞) / m ≤ c / 16 * q / N := by
  have hmE : (m : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hm
  have hNE : (N : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hN
  have hinv : (m : ℝ≥0∞)⁻¹ ≤ c / 16 * (N : ℝ≥0∞)⁻¹ := by
    rw [ENNReal.inv_le_iff_le_mul (fun _ => hmE) (fun h => absurd h (ENNReal.natCast_ne_top m))]
    have h' : (16 : ℝ≥0∞) * N ≤ c * m := by exact_mod_cast h
    calc (1 : ℝ≥0∞) = (16 * N) * ((16 : ℝ≥0∞)⁻¹ * (N : ℝ≥0∞)⁻¹) := by
          rw [mul_mul_mul_comm, ENNReal.mul_inv_cancel (by norm_num) (by norm_num),
            ENNReal.mul_inv_cancel hNE (ENNReal.natCast_ne_top N), one_mul]
      _ ≤ (c * m) * ((16 : ℝ≥0∞)⁻¹ * (N : ℝ≥0∞)⁻¹) := mul_le_mul_left h' _
      _ = _ := by rw [div_eq_mul_inv]; ring
  calc (q : ℝ≥0∞) / m = q * (m : ℝ≥0∞)⁻¹ := div_eq_mul_inv _ _
    _ ≤ q * (c / 16 * (N : ℝ≥0∞)⁻¹) := mul_le_mul_right hinv _
    _ = _ := by rw [div_eq_mul_inv _ (N : ℝ≥0∞)]; ring

/-- A ratio of natural numbers is at most `25/16` times another with the same numerator. -/
theorem div_le_mul_div {q m N : ℕ} (hm : m ≠ 0) (hN : N ≠ 0) (h : 16 * N ≤ 25 * m) :
    (q : ℝ≥0∞) / m ≤ 25 / 16 * q / N :=
  div_le_mul_div_of_le (c := 25) hm hN h

/-- **The guessed randomizers of a regular key.** The ratio `q / (2^160 - (q + 2^32))` is at most
`25/16 · q / 2^160` as long as `45/16 · q / 2^160 < 1`. The subtraction is truncated. -/
theorem guess_le {q : ℕ} (hq : 45 * q < 16 * 2 ^ 160) :
    (q : ℝ≥0∞) / ((2 ^ 160 - (q + 2 ^ 32) : ℕ) : ℝ≥0∞) ≤ 25 / 16 * q / 2 ^ 160 := by
  have h := div_le_mul_div (q := q) (m := 2 ^ 160 - (q + 2 ^ 32)) (N := 2 ^ 160) (by omega)
    (by norm_num) (by omega)
  have e : ((2 ^ 160 : ℕ) : ℝ≥0∞) = 2 ^ 160 := by rw [Nat.cast_pow, Nat.cast_ofNat]
  rw [e] at h
  exact h

/-- **The first digest stage of a regular key.** Up to `2^160` hash queries and `2^21` signing
queries, with at most `2^32` candidates for each signing query, the two 512-bit terms are together
at most `2^(-189)`. -/
theorem regular_cover_eta_le {q qs : ℕ} (hq : q ≤ 2 ^ 160) (hqs : qs ≤ 2 ^ 21) :
    (((q + qs * 2 ^ 32) ^ 2 : ℕ) : ℝ≥0∞) / 2 ^ 512 + ((q + qs * 2 ^ 32) ^ 2 : ℕ) / 2 ^ 513 ≤
      1 / 2 ^ 189 := by
  have hsum : q + qs * 2 ^ 32 ≤ 2 ^ 161 := by omega
  have hX : (((q + qs * 2 ^ 32) ^ 2 : ℕ) : ℝ≥0∞) ≤ 2 ^ 322 := by
    have h : (q + qs * 2 ^ 32) ^ 2 ≤ (2 ^ 161) ^ 2 := Nat.pow_le_pow_left hsum 2
    refine (Nat.cast_le.mpr h).trans (le_of_eq ?_)
    rw [Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, ← pow_mul]
  have hdiv : ∀ a b : ℕ, (2 : ℝ≥0∞) ^ a / 2 ^ (a + b) = (2 ^ b)⁻¹ := fun a b => by
    rw [pow_add, div_eq_mul_inv, ENNReal.mul_inv (by simp) (by simp), ← mul_assoc,
      ENNReal.mul_inv_cancel (by simp) (by finiteness), one_mul]
  calc _ ≤ (2 : ℝ≥0∞) ^ 322 / 2 ^ (322 + 190) + 2 ^ 322 / 2 ^ (322 + 190) :=
        add_le_add (ENNReal.div_le_div_right hX _)
          (ENNReal.div_le_div hX (pow_le_pow_right₀ one_le_two (by norm_num)))
    _ = 1 / 2 ^ 189 := by
        rw [hdiv, ← two_mul, show (190 : ℕ) = 1 + 189 from rfl, pow_add, pow_one,
          ENNReal.mul_inv (by simp) (by simp), ← mul_assoc,
          ENNReal.mul_inv_cancel (by simp) (by simp), one_mul, one_div]

end Direct

/-! ## The constants of the shared-budget finish -/

section Shared

open ENNReal NNReal

/-- **The linear terms of the custody bound of the shared-budget finish.** Three units of
`q / 2^160` (the target hits with the guessed randomizers, the hidden inputs, the query keyed by
SK.prf), `q / 2^163` for the covered digests and two terms `q / 2^320` sum to `c · q / 2^160`
with `c = 25/8 + 2 / 2^160`. -/
theorem shared_custody_linear_eq (q : ℝ≥0∞) :
    3 * q / 2 ^ 160 + q / 2 ^ 163 + (q / 2 ^ 320 + q / 2 ^ 320) =
      ((25 / 8 + 2 / 2 ^ 160 : ℝ≥0) : ℝ≥0∞) * q / 2 ^ 160 := by
  have h25 : ((25 / 8 : ℝ≥0) : ℝ≥0∞) = 3 + 1 / 8 := by
    rw [show (25 / 8 : ℝ≥0) = 3 + 1 / 8 by norm_num, ENNReal.coe_add,
      ENNReal.coe_div (by norm_num)]
    rfl
  have h320 : ((2 : ℝ≥0∞) ^ 320)⁻¹ = (2 ^ 160)⁻¹ * (2 ^ 160)⁻¹ := by
    rw [ENNReal.inv_pow, ENNReal.inv_pow, ← pow_add]
  have h163 : ((2 : ℝ≥0∞) ^ 163)⁻¹ = (2 ^ 160)⁻¹ * 8⁻¹ := by
    have hp : (2 : ℝ≥0∞) ^ 163 = 2 ^ 160 * 8 := by
      rw [show (163 : ℕ) = 160 + 3 from rfl, pow_add]
      congr 1
      norm_num
    rw [hp, ENNReal.mul_inv (by simp) (by simp)]
  rw [ENNReal.coe_add, coe_div_two_pow, ENNReal.coe_ofNat, h25]
  simp only [div_eq_mul_inv, h320, h163]
  ring

/-- `59/16` is `23/16` for the target hits with the accepted randomizers, 2 for the hidden inputs
and the query keyed by SK.prf, and `1/4` for the covered digests. -/
theorem fiftyNine_sixteenths : ((59 / 16 : ℝ≥0) : ℝ≥0∞) = 23 / 16 + 2 + 1 / 4 := by
  rw [show (59 / 16 : ℝ≥0) = 23 / 16 + 2 + 1 / 4 by norm_num, ENNReal.coe_add,
    ENNReal.coe_add, ENNReal.coe_div (by norm_num), ENNReal.coe_div (by norm_num)]
  rfl

/-- **The linear terms of the regular bound of the shared-budget finish.** The term
`23/16 · q / 2^160` of the target hits with the accepted randomizers, two units of `q / 2^160`
(the hidden inputs, the query keyed by SK.prf), `q / 2^162` for the covered digests and two terms
`q / 2^320` sum to `c · q / 2^160` with `c = 59/16 + 2 / 2^160`. -/
theorem shared_regular_linear_eq (q : ℝ≥0∞) :
    23 / 16 * q / 2 ^ 160 + 2 * q / 2 ^ 160 + q / 2 ^ 162 + (q / 2 ^ 320 + q / 2 ^ 320) =
      ((59 / 16 + 2 / 2 ^ 160 : ℝ≥0) : ℝ≥0∞) * q / 2 ^ 160 := by
  have h320 : ((2 : ℝ≥0∞) ^ 320)⁻¹ = (2 ^ 160)⁻¹ * (2 ^ 160)⁻¹ := by
    rw [ENNReal.inv_pow, ENNReal.inv_pow, ← pow_add]
  have h162 : ((2 : ℝ≥0∞) ^ 162)⁻¹ = (2 ^ 160)⁻¹ * 4⁻¹ := by
    have hp : (2 : ℝ≥0∞) ^ 162 = 2 ^ 160 * 4 := by
      rw [show (162 : ℕ) = 160 + 2 from rfl, pow_add]
      congr 1
      norm_num
    rw [hp, ENNReal.mul_inv (by simp) (by simp)]
  rw [ENNReal.coe_add, coe_div_two_pow, ENNReal.coe_ofNat, fiftyNine_sixteenths]
  simp only [div_eq_mul_inv, h320, h162]
  ring

/-- A ratio of natural numbers is at most `23/16` times another with the same numerator. -/
theorem div_le_mul_div_23 {q m N : ℕ} (hm : m ≠ 0) (hN : N ≠ 0) (h : 16 * N ≤ 23 * m) :
    (q : ℝ≥0∞) / m ≤ 23 / 16 * q / N :=
  div_le_mul_div_of_le (c := 23) hm hN h

end Shared

/-! ## The constants with the query keyed by SK.prf on the shared budget -/

section SharedPrf

open ENNReal NNReal

/-- **The linear terms of the custody bound with the query keyed by SK.prf on the shared
budget.** Two units of `q / 2^160` (the target hits with the guessed randomizers and the query
keyed by SK.prf; the hidden inputs), `q / 2^163` for the covered digests and two terms
`q / 2^320` sum to `c · q / 2^160` with `c = 17/8 + 2 / 2^160`. -/
theorem prf_custody_linear_eq (q : ℝ≥0∞) :
    2 * q / 2 ^ 160 + q / 2 ^ 163 + (q / 2 ^ 320 + q / 2 ^ 320) =
      ((17 / 8 + 2 / 2 ^ 160 : ℝ≥0) : ℝ≥0∞) * q / 2 ^ 160 := by
  have h17 : ((17 / 8 : ℝ≥0) : ℝ≥0∞) = 2 + 1 / 8 := by
    rw [show (17 / 8 : ℝ≥0) = 2 + 1 / 8 by norm_num, ENNReal.coe_add,
      ENNReal.coe_div (by norm_num)]
    rfl
  have h320 : ((2 : ℝ≥0∞) ^ 320)⁻¹ = (2 ^ 160)⁻¹ * (2 ^ 160)⁻¹ := by
    rw [ENNReal.inv_pow, ENNReal.inv_pow, ← pow_add]
  have h163 : ((2 : ℝ≥0∞) ^ 163)⁻¹ = (2 ^ 160)⁻¹ * 8⁻¹ := by
    have hp : (2 : ℝ≥0∞) ^ 163 = 2 ^ 160 * 8 := by
      rw [show (163 : ℕ) = 160 + 3 from rfl, pow_add]
      congr 1
      norm_num
    rw [hp, ENNReal.mul_inv (by simp) (by simp)]
  rw [ENNReal.coe_add, coe_div_two_pow, ENNReal.coe_ofNat, h17]
  simp only [div_eq_mul_inv, h320, h163]
  ring

/-- `45/16` is `25/16` for the target hits with the accepted randomizers and the query keyed by
SK.prf, 1 for the hidden inputs, and `1/4` for the covered digests. -/
theorem fortyFive_sixteenths : ((45 / 16 : ℝ≥0) : ℝ≥0∞) = 25 / 16 + 1 + 1 / 4 := by
  rw [show (45 / 16 : ℝ≥0) = 25 / 16 + 1 + 1 / 4 by norm_num, ENNReal.coe_add,
    ENNReal.coe_add, ENNReal.coe_div (by norm_num), ENNReal.coe_div (by norm_num)]
  rfl

/-- **The linear terms of the regular bound with the query keyed by SK.prf on the shared
budget.** The term `25/16 · q / 2^160` of the target hits with the accepted randomizers and the
query keyed by SK.prf, one unit of `q / 2^160` for the hidden inputs, `q / 2^162` for the covered
digests and two terms `q / 2^320` sum to `c · q / 2^160` with `c = 45/16 + 2 / 2^160`. -/
theorem prf_regular_linear_eq (q : ℝ≥0∞) :
    25 / 16 * q / 2 ^ 160 + q / 2 ^ 160 + q / 2 ^ 162 + (q / 2 ^ 320 + q / 2 ^ 320) =
      ((45 / 16 + 2 / 2 ^ 160 : ℝ≥0) : ℝ≥0∞) * q / 2 ^ 160 := by
  have h320 : ((2 : ℝ≥0∞) ^ 320)⁻¹ = (2 ^ 160)⁻¹ * (2 ^ 160)⁻¹ := by
    rw [ENNReal.inv_pow, ENNReal.inv_pow, ← pow_add]
  have h162 : ((2 : ℝ≥0∞) ^ 162)⁻¹ = (2 ^ 160)⁻¹ * 4⁻¹ := by
    have hp : (2 : ℝ≥0∞) ^ 162 = 2 ^ 160 * 4 := by
      rw [show (162 : ℕ) = 160 + 2 from rfl, pow_add]
      congr 1
      norm_num
    rw [hp, ENNReal.mul_inv (by simp) (by simp)]
  rw [ENNReal.coe_add, coe_div_two_pow, ENNReal.coe_ofNat, fortyFive_sixteenths]
  simp only [div_eq_mul_inv, h320, h162]
  ring

/-- A linear bound with the constant `c/16` is at least 1 once `c · q ≥ 16 · 2^160`. -/
theorem one_le_mul_div_of_le {c q : ℕ} (h : 16 * 2 ^ 160 ≤ c * q) :
    (1 : ℝ≥0∞) ≤ c / 16 * q / 2 ^ 160 := by
  have hn : ((16 * 2 ^ 160 : ℕ) : ℝ≥0∞) ≤ ((c * q : ℕ) : ℝ≥0∞) := Nat.cast_le.mpr h
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_ofNat] at hn
  rw [ENNReal.le_div_iff_mul_le (by simp) (by simp), one_mul, div_eq_mul_inv, mul_right_comm,
    ← div_eq_mul_inv, ENNReal.le_div_iff_mul_le (by simp) (by simp), mul_comm]
  exact hn

/-- A linear bound with a constant `c/16 + x` is at least 1 once `c · q ≥ 16 · 2^160`. -/
theorem one_le_coe_mul_div {c q : ℕ} (x : ℝ≥0) (h : 16 * 2 ^ 160 ≤ c * q) :
    (1 : ℝ≥0∞) ≤ (((c : ℝ≥0) / 16 + x : ℝ≥0) : ℝ≥0∞) * q / 2 ^ 160 := by
  have hc : (c : ℝ≥0∞) / 16 = (((c : ℝ≥0) / 16 : ℝ≥0) : ℝ≥0∞) := by
    rw [ENNReal.coe_div (by norm_num), ENNReal.coe_natCast]
    rfl
  refine (one_le_mul_div_of_le h).trans ?_
  rw [hc, ENNReal.coe_add]
  exact ENNReal.div_le_div_right (mul_le_mul_left le_self_add _) _

end SharedPrf

end BonsaiProof.Numerics.FinishConstants
