import Mathlib.Tactic.NormNum
import Mathlib.Data.Rat.Defs
import Mathlib.Algebra.BigOperators.Group.List.Basic

/-!
# The constants of the compositional finish (NUM3)

The constant `c` that T7-B gives when every term of T6-B is replaced by the classical generic
bound of its notion at `n = 160`.

Source: Theorem T7 and the generic bounds B1 to B5 of `fv/sphincs-roadmap.typ`; the compositional
finish in the docstring of `BonsaiSpec/Security/Statements.lean`. T6-B is the standard-model
bound for Bonsai, a sum of advantages against the notions of `BonsaiSpec/Security/Notions.lean`,
and T7-B its evaluation with a generic bound for each notion.

This file is arithmetic only. The generic bounds B1 to B5 are not proven, so the constant is the
value that T7-B has once they are, with the per-term constants below. Each term is
`a · (q + b) / 2^160` for constants `a` and `b ≤ a`, so the terms together are at most
`c · (q + 1) / 2^160` with `c` the sum of the `a`: the compositional bound has `c₀ = 1`, where the
direct finish has `c₀ = 0`. The table has one row for every advantage of
`BonsaiProof.StandardModel.bound`; the exhaustion term of that bound is not an advantage and is
no part of `c`.

| Term (row of `BonsaiSpec/Security/Notions.lean`) | Generic bound | `a` |
| --- | --- | --- |
| A-PRF-K | B2, key search on 320 bits: `(q + 1) / 2^320` | `2^-160` |
| A-PRF-SEED | B2 on 160 bits | 1 |
| A-PRF-MSG and A-PRF-SIB, one key SK.prf | B2 on 160 bits | 1 |
| A-ITSR | B3, NUM2: `2^-163.48` (custody), `2^-162.70` (regular) per query | `1/8`, `1/4` |
| A-UD-F, six hybrids (`w − 2`) | B4, a query at the hidden input: `q / 2^160` each | 6 |
| A-TCR-H, A-TCR-T18, A-TCR-T53, and A-TCR-F twice: at the FORS leaves and in the chains | B1 | 5 |
| A-PRE-F | B5, the image of a uniform input: `2 (q + 1) / 2^160` | 2 |
| A-FORS-SK, by L7: three SM-TCR and one SM-DSPR | B1 and B5 | 4 |
| A-STCR-G | B1 for S-TCR(Prop) | 1 |
| A-PREU-H (regular keys) | a uniform target: `(q + 1) / 2^160` | 1 |

SM-TCR of F has two advantages outside L7, for two adversaries: one for a collision at a FORS
leaf and one for a collision of a chain step. The generic bound B1 holds for each adversary, so
each counts 1. With the three of L7, the bound has SM-TCR of F five times.

`custody` and `regular` are these sums: `c = 161/8 + 2^-160` (custody) and
`c = 85/4 + 2^-160` (regular) (`custody_eq`, `regular_eq`), so `4.33 < log₂ c < 4.34` and
`4.40 < log₂ c < 4.41` (`custody_bits`, `regular_bits`), security levels of about 155.67 and
155.59 bits.
-/

namespace BonsaiProof.Numerics.CompositionalConstants

/-- The constants `a` of the terms of T6-B at their classical generic bounds, for a custody key,
in the order of the table. -/
def custodyTerms : List ℚ := [1 / 2 ^ 160, 1, 1, 1 / 8, 6, 5, 2, 4, 1]

/-- The constants of the terms for a regular key: the coverage constant is `1/4`, and A-PREU-H
adds 1. -/
def regularTerms : List ℚ := [1 / 2 ^ 160, 1, 1, 1 / 4, 6, 5, 2, 4, 1, 1]

/-- The compositional constant of a custody key. -/
def custody : ℚ := custodyTerms.sum

/-- The compositional constant of a regular key. -/
def regular : ℚ := regularTerms.sum

theorem custody_eq : custody = (161 * 2 ^ 157 + 1 : ℕ) / (2 ^ 160 : ℕ) := by
  norm_num [custody, custodyTerms]

theorem regular_eq : regular = (85 * 2 ^ 158 + 1 : ℕ) / (2 ^ 160 : ℕ) := by
  norm_num [regular, regularTerms]

/-- `2^e < (N / D)^100 < 2^(e + 1)` from the same comparison of natural numbers. -/
theorem bits_of_nat {N D e : ℕ} (hD : 0 < D) (hlo : 2 ^ e * D ^ 100 < N ^ 100)
    (hhi : N ^ 100 < 2 ^ (e + 1) * D ^ 100) :
    (2 : ℚ) ^ e < ((N : ℚ) / D) ^ 100 ∧ ((N : ℚ) / D) ^ 100 < 2 ^ (e + 1) := by
  have hD' : (0 : ℚ) < (D : ℚ) ^ 100 := by positivity
  rw [div_pow, lt_div_iff₀ hD', div_lt_iff₀ hD']
  exact ⟨by exact_mod_cast hlo, by exact_mod_cast hhi⟩

/-- `4.33 < log₂ c < 4.34` for a custody key, from `2^433 < (161/8)^100` and
`(161/8 + 2^-160)^100 < 2^434`; the second gives `log₂ c < 4.34`. -/
theorem custody_bits : (2 : ℚ) ^ 433 < custody ^ 100 ∧ custody ^ 100 < 2 ^ 434 := by
  rw [custody_eq]
  exact bits_of_nat (by norm_num) (by decide +kernel) (by decide +kernel)

/-- `4.40 < log₂ c < 4.41` for a regular key: `2^440 < c^100 < 2^441`. -/
theorem regular_bits : (2 : ℚ) ^ 440 < regular ^ 100 ∧ regular ^ 100 < 2 ^ 441 := by
  rw [regular_eq]
  exact bits_of_nat (by norm_num) (by decide +kernel) (by decide +kernel)

/-- The constants of the direct finish are smaller: `41/8 + 2^-159 < c` for custody keys and
`109/16 + 2^-159 < c` for regular keys. -/
theorem direct_lt : 41 / 8 + 2 / 2 ^ 160 < custody ∧ 109 / 16 + 2 / 2 ^ 160 < regular := by
  rw [custody_eq, regular_eq]
  constructor <;> norm_num

end BonsaiProof.Numerics.CompositionalConstants
