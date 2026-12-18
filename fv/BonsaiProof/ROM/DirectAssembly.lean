import BonsaiSpec.Security.Statements
import BonsaiProof.ROM.CoverageRegularBound
import BonsaiProof.ROM.DigitTarget
import BonsaiProof.ROM.HiddenPrfBound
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
- `win_cases_prf`: on the run with a query log, the six events with the query keyed by SK.prf
  in the class of the hidden inputs: a hidden input or a logged query keyed by SK.prf, and a
  covered digest with no logged query keyed by SK.prf.
- `bound_of_coverage` (DIRECT, the sum of the direct finish): from a bound `bCover` on the covered
  digest with no logged query keyed by SK.prf (B3: `coverageBound_custody`,
  `coverageBound_regular`), the advantage is at most
  `3 · q / 2^160 + q / 2^320 + 2 / 2^1496310 + siblingBound mode q + bCover`. The constant 3 is one
  unit for the collisions of F, H and T together, one for the digit-hash collision, and one for
  the hidden inputs and the query keyed by SK.prf together
  (`prEvent_hiddenWin_or_prfQueried_le`), whose hop for the master key `K` costs `q / 2^320`.
- `custodyBound` (NUM3, the constants of `BonsaiProof/Numerics/FinishConstants.lean`):
  `Statements.CustodyBound c 0 η` with `c = 33/8 + 1 / 2^160` and
  `η q qs = 2 / 2^1496310 + q · qs / 2^512 + (q + qs)² / 2^513`.
- `regularBound` (NUM3): `Statements.RegularBound c 0 η` with `c = 11/2 + 1 / 2^160` and
  `η q qs = 2 / 2^1496310 + (q + 2^32 qs)² / 2^512 + (q + 2^32 qs)² / 2^513`. The accepted
  randomizers cost `q / (2^160 - (q + 2^32))`, which is at most `5/4 · q / 2^160` as long as
  `11/2 · q / 2^160 < 1` (`Numerics.FinishConstants.guess_le`); beyond that the bound is at
  least 1.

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

variable {mode : Mode} {A : Adversary} {q qs : ℕ} {bCover : ℝ≥0∞}

/-- The preimage of a derived sibling has probability at most `siblingBound mode q`. -/
theorem prEvent_siblingPreimage_le_siblingBound (hA : A.QueryBound q qs) (mode : Mode) :
    Pr{let z ← directRun mode A}[ResidualWin .siblingPreimage z] ≤ siblingBound mode q := by
  cases mode with
  | custody => exact (prEvent_eq_zero_of_forall_mem_support _ _ fun z hz =>
      not_residualWin_siblingPreimage hz).le
  | regular => exact prEvent_residualWin_siblingPreimage_le hA

/-- **The events of a winning run.** The two hidden-input events are one case. -/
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

/-- **The events of a winning run, with the query keyed by SK.prf.** On the run with a query
log, a win shows a collision of F, H or T, a digit-hash collision, a hidden input or a logged
query keyed by SK.prf, an exhausted search, the preimage of a derived sibling, or a covered digest
with no logged query keyed by SK.prf. -/
theorem win_cases_prf {z : Transcript × OwnedCache Owner hashSpec × List Point}
    (hz : z ∈ support (directRunQ mode A)) (hwin : z.1.wins = true) :
    CollisionWin (z.1, z.2.1) ∨ ResidualWin .digitCollision (z.1, z.2.1) ∨
      ((ResidualWin .hiddenChainValue (z.1, z.2.1) ∨ UnrevealedWin (z.1, z.2.1)) ∨
        ∃ person input, Point.blake2bKey20 z.1.sk.skPrf person input ∈ z.2.2) ∨
      ResidualWin .searchExhausted (z.1, z.2.1) ∨ ResidualWin .siblingPreimage (z.1, z.2.1) ∨
      (CoveredWin (z.1, z.2.1) ∧
        ¬ ∃ person input, Point.blake2bKey20 z.1.sk.skPrf person input ∈ z.2.2) := by
  rcases win_cases (mem_support_directRun_of_directRunQ hz) hwin with h | h | h | h | h | h
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl (.inl h)))
  · exact .inr (.inr (.inr (.inl h)))
  · exact .inr (.inr (.inr (.inr (.inl h))))
  · by_cases hprf : ∃ person input, Point.blake2bKey20 z.1.sk.skPrf person input ∈ z.2.2
    · exact .inr (.inr (.inl (.inr hprf)))
    · exact .inr (.inr (.inr (.inr (.inr ⟨h, hprf⟩))))

/-- **The bound of the direct finish, from a bound on FORS coverage.** For a key of mode `mode`
and an adversary of cost at most `q`, if a covered digest with no logged query keyed by SK.prf
has probability at most `bCover`, the EU-CMA advantage is at most
`3 · q / 2^160 + q / 2^320 + 2 / 2^1496310 + siblingBound mode q + bCover`: the bounds of the six
events of `win_cases_prf`, added. The terms linear in `q` are not sorted into a constant here;
`custodyBound` and `regularBound` do that with the coverage bound of each key mode. -/
theorem bound_of_coverage (hA : A.QueryBound q qs)
    (h : Pr{let z ← directRunQ mode A}[CoveredWin (z.1, z.2.1) ∧
        ¬ ∃ person input, Point.blake2bKey20 z.1.sk.skPrf person input ∈ z.2.2] ≤ bCover) :
    advantage mode A ≤ 3 * q / 2 ^ 160 + q / 2 ^ 320 + 2 / 2 ^ exhaustionBits +
      siblingBound mode q + bCover := by
  have hC := prEvent_collisionWin_le (mode := mode) hA
  have hD := prEvent_residualWin_digitCollision_le (mode := mode) hA
  have hX := prEvent_residualWin_searchExhausted_le mode A
  have hS := prEvent_siblingPreimage_le_siblingBound hA mode
  rw [prEvent_directRun_eq] at hC hD hX hS
  rw [advantage_eq_prEvent_instrumented mode A directPre fun _ => pure ()]
  change Pr{let z ← directRun mode A}[z.1.wins = true] ≤ _
  rw [prEvent_directRun_eq]
  refine (prEvent_mono_of_support _ _ _ fun z hz hwin => win_cases_prf hz hwin).trans ?_
  refine ((prEvent_or_le _ _ _).trans (add_le_add hC
    ((prEvent_or_le _ _ _).trans (add_le_add hD
    ((prEvent_or_le _ _ _).trans (add_le_add (prEvent_hiddenWin_or_prfQueried_le hA mode)
    ((prEvent_or_le _ _ _).trans (add_le_add hX
    ((prEvent_or_le _ _ _).trans (add_le_add hS h)))))))))).trans (le_of_eq ?_)
  simp only [div_eq_mul_inv]
  ring

/-- The security parameter of the statements is 160. -/
theorem securityBits_eq : Statements.securityBits = 160 := rfl

/-- The exponent of the exhaustion term is at least 200. -/
theorem le_exhaustionBits : 200 ≤ exhaustionBits :=
  Nat.le_sub_of_add_le (by norm_num [Numerics.FinishConstants.otsExhaustionBits])

/-- **NUM3, custody keys, direct finish.** The custody statement holds with
`c = 33/8 + 1 / 2^160`, `c₀ = 0` and the lower-order term
`2 / 2^1496310 + q · qs / 2^512 + (q + qs)² / 2^513`.

In `c`, `33/8` is 1 for the collisions of F, H and T, 1 for the digit-hash collision, 1 for the
hidden inputs with the query keyed by SK.prf, 1 for the guessed randomizers and `1/8` for the
covered digests. The hidden inputs have one term `q / 2^320`, which counts `2^-160`. -/
theorem custodyBound : Statements.CustodyBound (33 / 8 + 1 / 2 ^ 160) 0 fun q qs =>
    2 / 2 ^ exhaustionBits + (q * qs : ℕ) / 2 ^ 512 + ((q + qs) ^ 2 : ℕ) / 2 ^ 513 := by
  refine ⟨fun A q qs hs hA => ?_, fun q qs hq hs =>
    Numerics.FinishConstants.custody_eta_le hq hs le_exhaustionBits⟩
  refine (bound_of_coverage hA (coverageBound_custody hs hA)).trans (le_of_eq ?_)
  beta_reduce
  rw [securityBits_eq, ENNReal.coe_zero, add_zero, ← Numerics.FinishConstants.custody_linear_eq,
    siblingBound, Nat.mul_comm qs q]
  simp only [div_eq_mul_inv]
  ring

/-- **NUM3, regular keys, direct finish.** The regular statement holds with
`c = 11/2 + 1 / 2^160`, `c₀ = 0` and the lower-order term
`2 / 2^1496310 + (q + 2^32 qs)² / 2^512 + (q + 2^32 qs)² / 2^513`.

In `c`, `11/2` is 1 for the collisions of F, H and T, 1 for the digit-hash collision, 1 for the
hidden inputs with the query keyed by SK.prf, 1 for the preimage of a derived sibling, `5/4` for
the accepted randomizers and `1/4` for the covered digests. The hidden inputs have one term
`q / 2^320`, which counts `2^-160`. The constant `5/4` bounds `2^160 / (2^160 - (q + 2^32))` as
long as `11 · q < 2 · 2^160`; beyond that the bound is at least 1. -/
theorem regularBound : Statements.RegularBound (11 / 2 + 1 / 2 ^ 160) 0 fun q qs =>
    2 / 2 ^ exhaustionBits + ((q + qs * 2 ^ 32) ^ 2 : ℕ) / 2 ^ 512 +
      ((q + qs * 2 ^ 32) ^ 2 : ℕ) / 2 ^ 513 := by
  refine ⟨fun A q qs hs hA => ?_, fun q qs hq hs => ?_⟩
  · beta_reduce
    rw [securityBits_eq, ENNReal.coe_zero, add_zero]
    by_cases hq : 11 * q < 2 * 2 ^ 160
    · refine (bound_of_coverage hA (coverageBound_regular hs hA)).trans ?_
      refine (add_le_add le_rfl (add_le_add (Numerics.FinishConstants.guess_le hq)
        le_rfl)).trans (le_of_eq ?_)
      rw [← Numerics.FinishConstants.regular_linear_eq, Coverage.regularCoverEta, siblingBound]
      simp only [div_eq_mul_inv]
      ring
    · have h1 := Numerics.FinishConstants.one_le_coe_mul_div (c := 11) (d := 2) (q := q)
        (by norm_num) (1 / 2 ^ 160) (by omega)
      simp only [Nat.cast_ofNat] at h1
      rw [advantage_eq_prEvent_instrumented .regular A directPre fun _ => pure ()]
      exact (prEvent_le_one _).trans (h1.trans le_self_add)
  · beta_reduce
    rw [add_assoc]
    exact Numerics.FinishConstants.regular_eta_le le_exhaustionBits
      (Coverage.regularCoverEta_le hq hs)

end BonsaiProof.ROM
