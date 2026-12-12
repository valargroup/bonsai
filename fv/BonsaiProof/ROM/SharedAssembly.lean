import BonsaiProof.ROM.DirectAssembly
import BonsaiProof.ROM.SharedBudget
import BonsaiProof.ROM.SharedRegular

/-!
# The assembly of the shared-budget finish

The security statements of custody and regular keys with the events that are hits of a value
fixed before the adversary runs bounded on one query budget
(`BonsaiProof/ROM/SharedBudget.lean`).

- `sharedBound_custody`: for a custody key the advantage is at most
  `3 · q / 2^160 + q / 2^163 + 2 · q / 2^320 + 2 / 2^1496310 + q · qs / 2^512 + (q + qs)² / 2^513`.
  The three units are the target hits with the guessed randomizers
  (`prEvent_targetWin_or_guess_le`), the hidden inputs (`prEvent_hiddenWin_le`) and the
  query keyed by SK.prf (`prEvent_prfQueried_le`); `q / 2^163` is the covered digests.
- `sharedBound_regular`: for a regular key and `q + 2^32 < 2^160` the advantage is at most
  `q / (2^160 - (q + 2^32)) + 2 · q / 2^160 + q / 2^162 + 2 · q / 2^320 + 2 / 2^1496310` plus the
  two 512-bit terms. The first term is the target hits, which include the preimage of a derived
  sibling, with the accepted randomizers (`prEvent_targetWin_or_badAt_le`); the two units are
  the hidden inputs and the query keyed by SK.prf; `q / 2^162` is the covered digests.
- `custodyBoundShared` (NUM3): `Statements.CustodyBound c 0 η` with `c = 25/8 + 2 / 2^160`.
- `regularBoundShared` (NUM3): `Statements.RegularBound c 0 η` with `c = 59/16 + 2 / 2^160`.
  The first term is at most `23/16 · q / 2^160` wherever the bound is below 1
  (`guessBound_le_23`).

The lower-order terms `η` are those of the direct finish (`BonsaiProof/ROM/DirectAssembly.lean`).
The arithmetic of the constants is in `BonsaiProof/Numerics/FinishConstants.lean`
(`shared_custody_linear_eq`, `shared_regular_linear_eq`, `div_le_mul_div_23`). The release
theorems `custody_release_shared` and `regular_release_shared` (`BonsaiProof/Theorems.lean`) are
the last two, with the exponent written out.

`BonsaiProof/ROM/SharedPrfAssembly.lean` has the bounds with the query keyed by SK.prf on the
budget of the first event: `c = 17/8 + 2 / 2^160` and `c = 45/16 + 2 / 2^160`.
-/

open OracleComp ENNReal NNReal

namespace BonsaiProof.ROM

open BonsaiSpec.Scheme BonsaiSpec.Security.Oracle BonsaiSpec.Security.Games BonsaiProof.Scheme
  BonsaiProof.StandardModel BonsaiSpec.Security

attribute [local irreducible] allPositions

/-! ## The bounds -/

section Bounds

variable {A : Adversary} {q qs : ℕ}

/-- **The bound of the shared-budget finish, custody keys.** For a custody key and an adversary
of cost at most `q` with at most `qs ≤ 2^28` signing queries, the EU-CMA advantage is at most
`3 · q / 2^160 + q / 2^163 + 2 · q / 2^320 + 2 / 2^1496310 + q · qs / 2^512 + (q + qs)² / 2^513`.
The events of a win are grouped into five: the target hits with the guessed randomizers, the
hidden inputs, an exhausted search, a query keyed by SK.prf, and the other events of a covered
digest. -/
theorem sharedBound_custody (hs : qs ≤ signingBudget .custody) (hA : A.QueryBound q qs) :
    advantage .custody A ≤ q / 2 ^ 160 + (q / 2 ^ 160 + q / 2 ^ 320 + 1 / 2 ^ exhaustionBits) +
      1 / 2 ^ exhaustionBits + (q / 2 ^ 160 + q / 2 ^ 320) +
      (q / 2 ^ 163 + ((qs * q : ℕ) / 2 ^ 512 + ((q + qs) ^ 2 : ℕ) / 2 ^ 513)) := by
  have hqs : qs ≤ 2 ^ 28 := hs
  -- the five bounds, on the run with a query log
  have hJ := prEvent_targetWin_or_guess_le hA
  have hH := prEvent_hiddenWin_le hA .custody
  have hX := prEvent_residualWin_searchExhausted_le .custody A
  have hC := prEvent_prfQueried_le hA .custody
  have hR : Pr{let z ← directRun .custody A}[
      Coverage.CovHit qs z.2 ∨ PairHit Coverage.linkP Coverage.hitP z.2 ∨
        PairHit Coverage.linkC Coverage.hitC z.2] ≤
      q / 2 ^ 163 + ((qs * q : ℕ) / 2 ^ 512 + ((q + qs) ^ 2 : ℕ) / 2 ^ 513) :=
    prEvent_directRun_le_of_body
      (P := fun _ z => Coverage.CovHit qs z.2 ∨ PairHit Coverage.linkP Coverage.hitP z.2 ∨
        PairHit Coverage.linkC Coverage.hitC z.2)
      fun K S => Coverage.prEvent_body_rest_le hA hqs K S
  rw [prEvent_directRun_eq] at hJ hH hX hR
  rw [advantage_eq_prEvent_instrumented .custody A directPre fun _ => pure ()]
  change Pr{let z ← directRun .custody A}[z.1.wins = true] ≤ _
  rw [prEvent_directRun_eq]
  refine (prEvent_mono_of_support _ _ _ fun z hz hwin => ?_).trans
    ((prEvent_or_le _ _ _).trans (add_le_add ((prEvent_or_le _ _ _).trans (add_le_add
      ((prEvent_or_le _ _ _).trans (add_le_add ((prEvent_or_le _ _ _).trans
        (add_le_add hJ hH)) hX)) hC)) hR))
  have hzD := mem_support_directRun_of_directRunQ hz
  rcases win_cases hzD hwin with h | h | h | h | h | h
  · exact .inl (.inl (.inl (.inl (.inl (.inl h)))))
  · exact .inl (.inl (.inl (.inl (.inl (.inr (.inl h))))))
  · exact .inl (.inl (.inl (.inr h)))
  · exact .inl (.inl (.inr h))
  · exact .inl (.inl (.inl (.inl (.inl (.inr (.inr h))))))
  · rcases Coverage.events_of_coveredWin hA hz h with h | h | h | h | h
    · exact .inl (.inr h)
    · exact .inr (.inl h)
    · exact .inl (.inl (.inl (.inl (.inr h))))
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr h))

/-- **The bound of the shared-budget finish, regular keys.** For a regular key and an adversary
of cost at most `q`, with `q + 2^32 < 2^160`, with at most `qs ≤ 2^21` signing queries, the
EU-CMA advantage is at most
`q / (2^160 - (q + 2^32)) + 2 · q / 2^160 + q / 2^162 + 2 · q / 2^320 + 2 / 2^1496310` plus the
two 512-bit terms. The events of a win are grouped into five: the target hits with the accepted
randomizers, the hidden inputs, an exhausted search, a query keyed by SK.prf, and the other
events of a covered digest. -/
theorem sharedBound_regular (hs : qs ≤ signingBudget .regular) (hA : A.QueryBound q qs)
    (hlt : q + 2 ^ 32 < 2 ^ 160) :
    advantage .regular A ≤ Coverage.guessBound q +
      (q / 2 ^ 160 + q / 2 ^ 320 + 1 / 2 ^ exhaustionBits) + 1 / 2 ^ exhaustionBits +
      (q / 2 ^ 160 + q / 2 ^ 320) + (q / 2 ^ 162 + Coverage.regularCoverEta q qs) := by
  have hqs : qs ≤ 2 ^ 21 := hs
  have hJ := prEvent_targetWin_or_badAt_le hA hlt
  have hH := prEvent_hiddenWin_le hA .regular
  have hX := prEvent_residualWin_searchExhausted_le .regular A
  have hC := prEvent_prfQueried_le hA .regular
  have hR : Pr{let z ← directRun .regular A}[
      ((Coverage.liveHist z.2).length ≤ qs ∧
        ∃ a ∈ otherTags Owner.honest (Coverage.isRole .D) Coverage.digestTag z.2,
          Numerics.ForsCoverage.Covered (Coverage.liveHist z.2) a) ∨
      PairHit Coverage.linkID Coverage.hitP z.2 ∨
        PairHit Coverage.linkC Coverage.hitC z.2] ≤
      q / 2 ^ 162 + Coverage.regularCoverEta q qs :=
    prEvent_directRun_le_of_body
      (P := fun _ z => ((Coverage.liveHist z.2).length ≤ qs ∧
        ∃ a ∈ otherTags Owner.honest (Coverage.isRole .D) Coverage.digestTag z.2,
          Numerics.ForsCoverage.Covered (Coverage.liveHist z.2) a) ∨
        PairHit Coverage.linkID Coverage.hitP z.2 ∨
          PairHit Coverage.linkC Coverage.hitC z.2)
      fun K S => Coverage.prEvent_regular_body_le hA hqs K S
  rw [prEvent_directRun_eq] at hJ hH hX hR
  rw [advantage_eq_prEvent_instrumented .regular A directPre fun _ => pure ()]
  change Pr{let z ← directRun .regular A}[z.1.wins = true] ≤ _
  rw [prEvent_directRun_eq]
  refine (prEvent_mono_of_support _ _ _ fun z hz hwin => ?_).trans
    ((prEvent_or_le _ _ _).trans (add_le_add ((prEvent_or_le _ _ _).trans (add_le_add
      ((prEvent_or_le _ _ _).trans (add_le_add ((prEvent_or_le _ _ _).trans
        (add_le_add hJ hH)) hX)) hC)) hR))
  have hzD := mem_support_directRun_of_directRunQ hz
  rcases win_cases hzD hwin with h | h | h | h | h | h
  · exact .inl (.inl (.inl (.inl (.inl (.inl h)))))
  · exact .inl (.inl (.inl (.inl (.inl (.inr (.inl h))))))
  · exact .inl (.inl (.inl (.inr h)))
  · exact .inl (.inl (.inr h))
  · exact .inl (.inl (.inl (.inl (.inl (.inr (.inr h))))))
  · rcases Coverage.regular_events_of_coveredWin hA hzD h with
      (⟨o, person, input, hm, ho⟩ | hd) | hb | hc
    · exact .inl (.inr ⟨person, input, Coverage.mem_qlog_of_other _ hz _ hm ho⟩)
    · exact .inr (.inr hd)
    · exact .inl (.inl (.inl (.inl (.inr hb))))
    · exact .inr (.inl hc)

end Bounds

/-! ## The constants (NUM3) -/

section Constants

/-- **The target hits with the accepted randomizers of a regular key.** The ratio
`q / (2^160 - (q + 2^32))` is at most `23/16 · q / 2^160` as long as `59/16 · q / 2^160 < 1`. -/
theorem guessBound_le_23 {q : ℕ} (hq : 59 * q < 16 * 2 ^ 160) :
    Coverage.guessBound q ≤ 23 / 16 * q / 2 ^ 160 := by
  have h := Numerics.FinishConstants.div_le_mul_div_23 (q := q) (m := 2 ^ 160 - (q + 2 ^ 32))
    (N := 2 ^ 160) (by omega) (by norm_num) (by omega)
  have e : ((2 ^ 160 : ℕ) : ℝ≥0∞) = 2 ^ 160 := by rw [Nat.cast_pow, Nat.cast_ofNat]
  rw [e] at h
  exact h

/-- The linear bound of a regular key is at least 1 once `59 · q ≥ 16 · 2^160`. -/
theorem one_le_shared_regular {q : ℕ} (hq : ¬ 59 * q < 16 * 2 ^ 160) :
    (1 : ℝ≥0∞) ≤ ((59 / 16 + 2 / 2 ^ 160 : ℝ≥0) : ℝ≥0∞) * q / 2 ^ 160 := by
  have h := Numerics.FinishConstants.one_le_coe_mul_div (c := 59) (q := q) (2 / 2 ^ 160)
    (Nat.le_of_not_lt hq)
  rwa [Nat.cast_ofNat] at h

/-- **NUM3, custody keys, shared-budget finish.** The custody statement holds with
`c = 25/8 + 2 / 2^160`, `c₀ = 0` and the lower-order term
`2 / 2^1496310 + q · qs / 2^512 + (q + qs)² / 2^513`.

In `c`, `25/8` is 1 for the collisions of F, H and T, the digit-hash collision and the guessed
randomizers together, 1 for the hidden inputs, 1 for the query keyed by SK.prf and `1/8` for the
covered digests. The hidden inputs and the query keyed by SK.prf have one term `q / 2^320` each,
which counts `2^-160`. -/
theorem custodyBoundShared : Statements.CustodyBound (25 / 8 + 2 / 2 ^ 160) 0 fun q qs =>
    2 / 2 ^ exhaustionBits + (q * qs : ℕ) / 2 ^ 512 + ((q + qs) ^ 2 : ℕ) / 2 ^ 513 := by
  refine ⟨fun A q qs hs hA => ?_, fun q qs hq hs =>
    Numerics.FinishConstants.custody_eta_le hq hs le_exhaustionBits⟩
  refine (sharedBound_custody hs hA).trans (le_of_eq ?_)
  beta_reduce
  rw [securityBits_eq, ENNReal.coe_zero, add_zero,
    ← Numerics.FinishConstants.shared_custody_linear_eq, Nat.mul_comm qs q]
  simp only [div_eq_mul_inv]
  ring

/-- **NUM3, regular keys, shared-budget finish.** The regular statement holds with
`c = 59/16 + 2 / 2^160`, `c₀ = 0` and the lower-order term
`2 / 2^1496310 + (q + 2^32 qs)² / 2^512 + (q + 2^32 qs)² / 2^513`.

In `c`, `59/16` is `23/16` for the collisions of F, H and T, the digit-hash collision, the
preimage of a derived sibling and the accepted randomizers together, 1 for the hidden inputs, 1
for the query keyed by SK.prf and `1/4` for the covered digests. The hidden inputs and the query
keyed by SK.prf have one term `q / 2^320` each, which counts `2^-160`. The constant `23/16` bounds
`2^160 / (2^160 - (q + 2^32))` as long as `59 · q < 16 · 2^160`; beyond that the bound is at
least 1. -/
theorem regularBoundShared : Statements.RegularBound (59 / 16 + 2 / 2 ^ 160) 0 fun q qs =>
    2 / 2 ^ exhaustionBits + ((q + qs * 2 ^ 32) ^ 2 : ℕ) / 2 ^ 512 +
      ((q + qs * 2 ^ 32) ^ 2 : ℕ) / 2 ^ 513 := by
  refine ⟨fun A q qs hs hA => ?_, fun q qs hq hs => ?_⟩
  · beta_reduce
    rw [securityBits_eq, ENNReal.coe_zero, add_zero]
    by_cases hq : 59 * q < 16 * 2 ^ 160
    · refine (sharedBound_regular hs hA (by omega)).trans ?_
      refine (add_le_add (add_le_add (add_le_add (add_le_add (guessBound_le_23 hq) le_rfl)
        le_rfl) le_rfl) le_rfl).trans (le_of_eq ?_)
      rw [← Numerics.FinishConstants.shared_regular_linear_eq, Coverage.regularCoverEta]
      simp only [div_eq_mul_inv]
      ring
    · rw [advantage_eq_prEvent_instrumented .regular A directPre fun _ => pure ()]
      exact (prEvent_le_one _).trans ((one_le_shared_regular hq).trans le_self_add)
  · beta_reduce
    rw [add_assoc]
    exact Numerics.FinishConstants.regular_eta_le le_exhaustionBits
      (Coverage.regularCoverEta_le hq hs)

end Constants

end BonsaiProof.ROM
