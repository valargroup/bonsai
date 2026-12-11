import BonsaiSpec.Security.Statements
import BonsaiProof.ROM.CoverageRegularBound
import BonsaiProof.ROM.DigitTarget
import BonsaiProof.ROM.HiddenBound
import BonsaiProof.ROM.SiblingPreimage
import BonsaiProof.Numerics.FinishConstants

/-!
# The assembly of the direct finish

The security statements of custody and regular keys, from the bounds of the events of a win, each
bounded on its own against all `q` hash queries (the direct finish).

- `siblingBound mode q` is the bound of the preimage of a derived sibling: 0 for a custody
  key, which has no derived sibling, and `q / 2^160` for a regular key
  (`prEvent_residualWin_siblingPreimage_le`).
- `win_cases`: a winning run shows one of six events: a collision of F, H or T, a digit-hash
  collision, a hidden input (a hidden chain value or an unrevealed FORS secret), an exhausted
  search, the preimage of a derived sibling, or a covered digest.
- `bound_of_coverage` (DIRECT, the sum of the direct finish): from a bound `bCover` on the covered
  digest, the advantage is
  at most `3 · q / 2^160 + q / 2^320 + 2 / 2^1496310 + siblingBound mode q + bCover q qs`. The
  constant 3 is one unit for the collisions of F, H and T together, one for the digit-hash
  collision, and one for the two hidden-input events together (`prEvent_hiddenWin_le`).
- `custodyBound` (NUM3, the constants of `BonsaiProof/Numerics/FinishConstants.lean`):
  `Statements.CustodyBound c 0 η` with `c = 41/8 + 2 / 2^160` and
  `η q qs = 2 / 2^1496310 + q · qs / 2^512 + (q + qs)² / 2^513`.
- `regularBound` (NUM3): `Statements.RegularBound c 0 η` with `c = 109/16 + 2 / 2^160` and
  `η q qs = 2 / 2^1496310 + (q + 2^32 qs)² / 2^512 + (q + 2^32 qs)² / 2^513`.

The release theorems `custody_release` and `regular_release` (`BonsaiProof/Theorems.lean`) are the
last two, with the exponent written out.
-/

open OracleComp ENNReal NNReal

namespace BonsaiProof.ROM

open BonsaiSpec.Scheme BonsaiSpec.Security.Oracle BonsaiSpec.Security.Games BonsaiProof.Scheme
  BonsaiProof.StandardModel BonsaiSpec.Security

/-- The bound of a win by the preimage of a derived sibling: 0 for a custody key, which has no
derived sibling, and `q / 2^160` for a regular key. -/
noncomputable def siblingBound : Mode → ℕ → ℝ≥0∞
  | .custody, _ => 0
  | .regular, q => q / 2 ^ 160

variable {mode : Mode} {A : Adversary} {q qs : ℕ} {bCover : ℕ → ℕ → ℝ≥0∞}

/-- The preimage of a derived sibling has probability at most `siblingBound mode q`. -/
theorem prEvent_siblingPreimage_le_siblingBound (hA : A.QueryBound q qs) (mode : Mode) :
    Pr{let z ← directRun mode A}[ResidualWin .siblingPreimage z] ≤ siblingBound mode q := by
  cases mode with
  | custody => exact (prEvent_eq_zero_of_forall_mem_support _ _ fun z hz =>
      not_residualWin_siblingPreimage hz).le
  | regular => exact prEvent_residualWin_siblingPreimage_le hA

/-- **The events of a winning run.** The two hidden-input events are one case, which
`prEvent_hiddenWin_le` bounds. -/
theorem win_cases {z : Transcript × OwnedCache Owner hashSpec}
    (hz : z ∈ support (directRun mode A)) (hwin : z.1.wins = true) :
    CollisionWin z ∨ ResidualWin .digitCollision z ∨
      (ResidualWin .hiddenChainValue z ∨ UnrevealedWin z) ∨ ResidualWin .searchExhausted z ∨
        ResidualWin .siblingPreimage z ∨ CoveredWin z := by
  rcases collisionWin_or_residualWin hz hwin with h | ⟨kind, h⟩
  · exact .inl h
  · cases kind with
    | digitCollision => exact .inr (.inl h)
    | hiddenChainValue => exact .inr (.inr (.inl (.inl h)))
    | searchExhausted => exact .inr (.inr (.inr (.inl h)))
    | siblingPreimage => exact .inr (.inr (.inr (.inr (.inl h))))
    | secretsHonest =>
      rcases coveredWin_or_unrevealedWin h with h | h
      · exact .inr (.inr (.inr (.inr (.inr h))))
      · exact .inr (.inr (.inl (.inr h)))

/-- **The bound of the direct finish, from a bound on FORS coverage.** For a key of mode `mode`
and an adversary of cost at most `q` with at most `qs` signing queries, the EU-CMA advantage is
at most `3 · q / 2^160 + q / 2^320 + 2 / 2^1496310 + siblingBound mode q + bCover q qs`: the
bounds of the six events of `win_cases`, added. The terms linear in `q` are not sorted into a
constant here; `custodyBound` and `regularBound` do that with the coverage bound of each key
mode. -/
theorem bound_of_coverage (h : CoverageBound mode bCover) (hs : qs ≤ signingBudget mode)
    (hA : A.QueryBound q qs) :
    advantage mode A ≤ 3 * q / 2 ^ 160 + q / 2 ^ 320 + 2 / 2 ^ exhaustionBits +
      siblingBound mode q + bCover q qs := by
  rw [advantage_eq_prEvent_instrumented mode A directPre fun _ => pure ()]
  change Pr{let z ← directRun mode A}[z.1.wins = true] ≤ _
  refine (prEvent_mono_of_support _ _ _ fun z hz hwin => win_cases hz hwin).trans ?_
  refine ((prEvent_or_le _ _ _).trans (add_le_add (prEvent_collisionWin_le hA)
    ((prEvent_or_le _ _ _).trans (add_le_add (prEvent_residualWin_digitCollision_le hA)
    ((prEvent_or_le _ _ _).trans (add_le_add (prEvent_hiddenWin_le hA mode)
    ((prEvent_or_le _ _ _).trans (add_le_add (prEvent_residualWin_searchExhausted_le mode A)
    ((prEvent_or_le _ _ _).trans (add_le_add (prEvent_siblingPreimage_le_siblingBound hA mode)
    (h A q qs hs hA))))))))))).trans (le_of_eq ?_)
  simp only [div_eq_mul_inv]
  ring

/-- The security parameter of the statements is 160. -/
theorem securityBits_eq : Statements.securityBits = 160 := rfl

/-- The exponent of the exhaustion term is at least 200. -/
theorem le_exhaustionBits : 200 ≤ exhaustionBits :=
  Nat.le_sub_of_add_le (by norm_num [Numerics.FinishConstants.otsExhaustionBits])

/-- **NUM3, custody keys, direct finish.** The custody statement holds with
`c = 41/8 + 2 / 2^160`, `c₀ = 0` and the lower-order term
`2 / 2^1496310 + q · qs / 2^512 + (q + qs)² / 2^513`.

In `c`, `41/8` is 1 for the collisions of F, H and T, 1 for the digit-hash collision, 1 for the
hidden inputs and `17/8` for FORS coverage. The hidden inputs and FORS coverage have one term
`q / 2^320` each, which counts `2^-160`. -/
theorem custodyBound : Statements.CustodyBound (41 / 8 + 2 / 2 ^ 160) 0 fun q qs =>
    2 / 2 ^ exhaustionBits + (q * qs : ℕ) / 2 ^ 512 + ((q + qs) ^ 2 : ℕ) / 2 ^ 513 := by
  refine ⟨fun A q qs hs hA => ?_, fun q qs hq hs =>
    Numerics.FinishConstants.custody_eta_le hq hs le_exhaustionBits⟩
  refine (bound_of_coverage coverageBound_custody hs hA).trans (le_of_eq ?_)
  beta_reduce
  rw [securityBits_eq, ENNReal.coe_zero, add_zero, ← Numerics.FinishConstants.custody_linear_eq,
    Coverage.custodyCoverBound_eq, siblingBound]
  ring

/-- **NUM3, regular keys, direct finish.** The regular statement holds with
`c = 109/16 + 2 / 2^160`, `c₀ = 0` and the lower-order term
`2 / 2^1496310 + (q + 2^32 qs)² / 2^512 + (q + 2^32 qs)² / 2^513`.

In `c`, `109/16` is 1 for the collisions of F, H and T, 1 for the digit-hash collision, 1 for the
hidden inputs, 1 for the preimage of a derived sibling and `45/16` for FORS coverage. The hidden
inputs and FORS coverage have one term `q / 2^320` each, which counts `2^-160`. -/
theorem regularBound : Statements.RegularBound (109 / 16 + 2 / 2 ^ 160) 0 fun q qs =>
    2 / 2 ^ exhaustionBits + ((q + qs * 2 ^ 32) ^ 2 : ℕ) / 2 ^ 512 +
      ((q + qs * 2 ^ 32) ^ 2 : ℕ) / 2 ^ 513 := by
  refine ⟨fun A q qs hs hA => ?_, fun q qs hq hs => ?_⟩
  · refine (bound_of_coverage coverageBound_regular hs hA).trans (le_of_eq ?_)
    beta_reduce
    rw [securityBits_eq, ENNReal.coe_zero, add_zero, ← Numerics.FinishConstants.regular_linear_eq,
      Coverage.regularCoverBound, Coverage.regularCoverEta, siblingBound]
    ring
  · beta_reduce
    rw [add_assoc]
    exact Numerics.FinishConstants.regular_eta_le le_exhaustionBits
      (Coverage.regularCoverEta_le hq hs)

end BonsaiProof.ROM
