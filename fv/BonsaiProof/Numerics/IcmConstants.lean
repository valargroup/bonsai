import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Data.Rat.Defs
import Mathlib.Algebra.Order.Field.Rat

/-!
# The constant of the compression model with class counts (NUM3)

Arithmetic for the bound of the compression model in which a compression query is charged only
to the terms of T6-B that its class can serve.

Write `t = q / 2^160`. To first order the terms add up to `4 t`: a final compression of F at a
chain address serves SM-UD of one hybrid, SM-TCR and twice SM-PRE, and no class serves more. The
six SM-UD hops and the last hybrid are different games, and the class counts of two of them
differ by at most `q` times the distance of the hybrids between them. With `X` the sum of the
bounds of the six SM-UD hops this gives `X ≤ t + 5 t X`, and the whole bound is `4 t + 8 t X`.

- `selfBound`: `X ≤ 2/5` wherever `15/2 · t ≤ 1`.
- `classCount_le`: `4 t + 8 t X ≤ 15/2 · t` there. Where `15/2 · t > 1` a bound `15/2 · t` on a
  probability is trivial, so `c = 15/2` holds for every `q`.
- `classCount_sq_le`: the same with the term `t²` of the hop for SK.prf and a slack `s t`,
  `s ≤ 1/6`: `4 t + t² + 8 t X + s t ≤ 15/2 · t`. The class of SK.seed is counted one game
  before the game in which the classes share the budget, and its transfer costs `t` times the
  bound of the hop for SK.prf. The slack holds the summands of the digit hash.
- `quadratic`: `15/2` meets the condition `(c − 4) (c − 5) ≥ 8` of this argument; the smallest
  such `c` is `(9 + √33) / 2`, about `7.37`.
-/

namespace BonsaiProof.Numerics.IcmConstants

/-- The sum `X` of the bounds of the six SM-UD hops is at most `2/5` where `15/2 · t ≤ 1`. -/
theorem selfBound {t X : ℚ} (hX0 : 0 ≤ X) (hc : 15 / 2 * t ≤ 1)
    (hX : X ≤ t + 5 * t * X) : X ≤ 2 / 5 := by
  nlinarith

/-- The bound with class counts is at most `15/2 · t` where `15/2 · t ≤ 1`. -/
theorem classCount_le {t X : ℚ} (ht : 0 ≤ t) (hX0 : 0 ≤ X) (hc : 15 / 2 * t ≤ 1)
    (hX : X ≤ t + 5 * t * X) : 4 * t + 8 * t * X ≤ 15 / 2 * t := by
  have h := selfBound hX0 hc hX
  nlinarith [mul_le_mul_of_nonneg_left h ht]

/-- The bound with class counts, the term `t²` of the hop for SK.prf and a slack `s t` with
`s ≤ 1/6` is at most `15/2 · t` where `15/2 · t ≤ 1`. -/
theorem classCount_sq_le {t X s : ℚ} (ht : 0 ≤ t) (hX0 : 0 ≤ X) (hc : 15 / 2 * t ≤ 1)
    (hX : X ≤ t + 5 * t * X) (hs : s ≤ 1 / 6) :
    4 * t + t ^ 2 + 8 * t * X + s * t ≤ 15 / 2 * t := by
  have h := selfBound hX0 hc hX
  nlinarith [mul_le_mul_of_nonneg_left h ht, mul_le_mul_of_nonneg_right hs ht,
    mul_le_mul_of_nonneg_left hc ht]

/-- `c = 15/2` satisfies `(c − 4) (c − 5) ≥ 8`. -/
theorem quadratic : (8 : ℚ) ≤ (15 / 2 - 4) * (15 / 2 - 5) := by norm_num

end BonsaiProof.Numerics.IcmConstants
