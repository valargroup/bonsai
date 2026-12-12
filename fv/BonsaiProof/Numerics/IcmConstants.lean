import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Data.Rat.Defs
import Mathlib.Algebra.Order.Field.Rat

/-!
# The constant of the compression model with class counts (NUM3)

Arithmetic for the bound of the compression model in which a compression query is charged only
to the terms of T6-B that its class can serve. The released constant is `c = 63/8`, for custody
and for regular keys.

Write `t = q / 2^160`. To first order the terms that are charged to classes add up to `4 t`: a
final compression of F at a chain address serves SM-UD of one hybrid, SM-TCR and twice SM-PRE,
and no class serves more. The six SM-UD hops and the last hybrid are different games, and the
class counts of two of them differ by at most `q` times the distance of the hybrids between
them. With `X` the sum of the bounds of the six SM-UD hops this gives `X ≤ t + 5 t X`, and the
transfers cost `8 t X`. The hidden inputs of SM-PRE and T-openPRE are bounded by class counts of
the ideal worlds of their hops, `Y ≤ t + t Y`; each of the two notions is at most twice its bound
`Y` (the hit in the ideal world and the hop), at a second-order cost `2 t Y` each. The covered
digests are not charged to a class: their rate depends on the signed digests, so they are
charged to the budget `q`, at `t / 8` for custody keys and `t / 4` for regular keys. The term
`s t` holds them, with the summands of second order of the digit hash and of the key `K`, which
are below `2^-30 · t`, and with the terms of lower order (the exhausted searches, at most
`3 · 2^-173`, and the 512-bit chaining values), which are below `2^-10 · t` for an adversary
with `1 ≤ q` and `63/8 · t ≤ 1`. An adversary with `q = 0` has advantage 0, so the released bound
has no term besides `63/8 · t`.

- `selfBound`: `X ≤ 8/23` wherever `63/8 · t ≤ 1`.
- `hiddenBound`: `Y ≤ 8/55` there.
- `classCount_sq_le`: with the term `t²` of the hop for SK.prf and the term `s t`, `s ≤ 3/8`:
  `4 t + t² + 8 t X + 2 t Y + 2 t Y' + s t ≤ 63/8 · t` there. Where `63/8 · t > 1` a bound
  `63/8 · t` on a probability is trivial, so `c = 63/8` holds for every `q`.
- `margin`: at `t = 8/63` the left side is `4 + 8/63 + 64/23 + 32/55 + 3/8 ≤ 63/8`
  (about `7.8664`).
- `margin_custody`, `margin_regular`: the left side with `s = 1/8 + 2^-9` (custody keys) is
  below `7.6184`, and with `s = 1/4 + 2^-9` (regular keys) below `7.7434`.
- `not_fits`: `31/4`, the constant before the covered digests were charged to the budget, does
  not hold the terms of a custody key, and so of neither key mode:
  `4 + 4/31 + 32/11 + 16/27 + 1/8 > 31/4`.
-/

namespace BonsaiProof.Numerics.IcmConstants

/-- The sum `X` of the bounds of the six SM-UD hops is at most `8/23` where `63/8 · t ≤ 1`. -/
theorem selfBound {t X : ℚ} (hX0 : 0 ≤ X) (hc : 63 / 8 * t ≤ 1)
    (hX : X ≤ t + 5 * t * X) : X ≤ 8 / 23 := by
  nlinarith

/-- The bound of a hidden-input hop is at most `8/55` where `63/8 · t ≤ 1`. -/
theorem hiddenBound {t Y : ℚ} (hY0 : 0 ≤ Y) (hc : 63 / 8 * t ≤ 1)
    (hY : Y ≤ t + t * Y) : Y ≤ 8 / 55 := by
  nlinarith

/-- The bound with class counts, the term `t²` of the hop for SK.prf, the two hidden-input
terms `2 t Y`, `2 t Y'` and the term `s t` with `s ≤ 3/8` is at most `63/8 · t` where
`63/8 · t ≤ 1`. -/
theorem classCount_sq_le {t X Y Y' s : ℚ} (ht : 0 ≤ t) (hX0 : 0 ≤ X) (hY0 : 0 ≤ Y)
    (hY0' : 0 ≤ Y') (hc : 63 / 8 * t ≤ 1) (hX : X ≤ t + 5 * t * X) (hY : Y ≤ t + t * Y)
    (hY' : Y' ≤ t + t * Y') (hs : s ≤ 3 / 8) :
    4 * t + t ^ 2 + 8 * t * X + 2 * t * Y + 2 * t * Y' + s * t ≤ 63 / 8 * t := by
  have h1 := selfBound hX0 hc hX
  have h2 := hiddenBound hY0 hc hY
  have h3 := hiddenBound hY0' hc hY'
  nlinarith [mul_le_mul_of_nonneg_left h1 ht, mul_le_mul_of_nonneg_left h2 ht,
    mul_le_mul_of_nonneg_left h3 ht, mul_le_mul_of_nonneg_right hs ht,
    mul_le_mul_of_nonneg_left hc ht]

/-- The margin of `c = 63/8` at `t = 8/63`, with `s = 3/8`. -/
theorem margin : (4 : ℚ) + 8 / 63 + 64 / 23 + 32 / 55 + 3 / 8 ≤ 63 / 8 := by norm_num

/-- The left side at `t = 8/63` for custody keys: the covered digests at `1/8`, and `2^-9` for
the summands of second order and the terms of lower order. -/
theorem margin_custody :
    (4 : ℚ) + 8 / 63 + 64 / 23 + 32 / 55 + (1 / 8 + 1 / 2 ^ 9) ≤ 76184 / 10000 := by norm_num

/-- The left side at `t = 8/63` for regular keys: the covered digests at `1/4`, and `2^-9` for
the summands of second order and the terms of lower order. -/
theorem margin_regular :
    (4 : ℚ) + 8 / 63 + 64 / 23 + 32 / 55 + (1 / 4 + 1 / 2 ^ 9) ≤ 77434 / 10000 := by norm_num

/-- `31/4` does not hold the terms of a custody key: at `t = 4/31` the left side with the
covered digests at `1/8` is above `31/4`. -/
theorem not_fits : (31 / 4 : ℚ) < 4 + 4 / 31 + 32 / 11 + 16 / 27 + 1 / 8 := by norm_num

end BonsaiProof.Numerics.IcmConstants
