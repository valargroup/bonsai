import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Data.Rat.Defs
import Mathlib.Algebra.Order.Field.Rat

/-!
# The constant of the compression model with class counts (NUM3)

Arithmetic for the bound of the compression model in which a compression query is charged only
to the terms of T6-B that its class can serve. The released constant is `c = 31/4`.

Write `t = q / 2^160`. To first order the terms add up to `4 t`: a final compression of F at a
chain address serves SM-UD of one hybrid, SM-TCR and twice SM-PRE, and no class serves more. The
six SM-UD hops and the last hybrid are different games, and the class counts of two of them
differ by at most `q` times the distance of the hybrids between them. With `X` the sum of the
bounds of the six SM-UD hops this gives `X ≤ t + 5 t X`, and the transfers cost `8 t X`. The
hidden inputs of SM-PRE and T-openPRE are bounded by class counts of the ideal worlds of their
hops, `Y ≤ t + t Y`; each of the two notions is at most twice its bound `Y` (the hit in the ideal
world and the hop), at a second-order cost `2 t Y` each.

- `selfBound`: `X ≤ 4/11` wherever `31/4 · t ≤ 1`.
- `hiddenBound`: `Y ≤ 4/27` there.
- `classCount_sq_le`: with the term `t²` of the hop for SK.prf and a slack `s t`, `s ≤ 1/16`:
  `4 t + t² + 8 t X + 2 t Y + 2 t Y' + s t ≤ 31/4 · t` there. Where `31/4 · t > 1` a bound
  `31/4 · t` on a probability is trivial, so `c = 31/4` holds for every `q`.
- `margin`: at `t = 4/31` the left side is `4 + 4/31 + 32/11 + 16/27 + 1/16 ≤ 31/4`
  (about `7.693`).
-/

namespace BonsaiProof.Numerics.IcmConstants

/-- The sum `X` of the bounds of the six SM-UD hops is at most `4/11` where `31/4 · t ≤ 1`. -/
theorem selfBound {t X : ℚ} (hX0 : 0 ≤ X) (hc : 31 / 4 * t ≤ 1)
    (hX : X ≤ t + 5 * t * X) : X ≤ 4 / 11 := by
  nlinarith

/-- The bound of a hidden-input hop is at most `4/27` where `31/4 · t ≤ 1`. -/
theorem hiddenBound {t Y : ℚ} (hY0 : 0 ≤ Y) (hc : 31 / 4 * t ≤ 1)
    (hY : Y ≤ t + t * Y) : Y ≤ 4 / 27 := by
  nlinarith

/-- The bound with class counts, the term `t²` of the hop for SK.prf, the two hidden-input
terms `2 t Y`, `2 t Y'` and a slack `s t` with `s ≤ 1/16` is at most `31/4 · t` where
`31/4 · t ≤ 1`. -/
theorem classCount_sq_le {t X Y Y' s : ℚ} (ht : 0 ≤ t) (hX0 : 0 ≤ X) (hY0 : 0 ≤ Y)
    (hY0' : 0 ≤ Y') (hc : 31 / 4 * t ≤ 1) (hX : X ≤ t + 5 * t * X) (hY : Y ≤ t + t * Y)
    (hY' : Y' ≤ t + t * Y') (hs : s ≤ 1 / 16) :
    4 * t + t ^ 2 + 8 * t * X + 2 * t * Y + 2 * t * Y' + s * t ≤ 31 / 4 * t := by
  have h1 := selfBound hX0 hc hX
  have h2 := hiddenBound hY0 hc hY
  have h3 := hiddenBound hY0' hc hY'
  nlinarith [mul_le_mul_of_nonneg_left h1 ht, mul_le_mul_of_nonneg_left h2 ht,
    mul_le_mul_of_nonneg_left h3 ht, mul_le_mul_of_nonneg_right hs ht,
    mul_le_mul_of_nonneg_left hc ht]

/-- The margin of `c = 31/4` at `t = 4/31`. -/
theorem margin : (4 : ℚ) + 4 / 31 + 32 / 11 + 16 / 27 + 1 / 16 ≤ 31 / 4 := by norm_num

end BonsaiProof.Numerics.IcmConstants
