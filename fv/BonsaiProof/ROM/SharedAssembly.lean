import BonsaiProof.ROM.DirectAssembly
import BonsaiProof.ROM.SharedBudget
import BonsaiProof.ROM.TargetWinOrBadAtUnit

/-!
# The assembly of the shared-budget finish

The security statements of custody and regular keys with the target hits, the events that are
hits of a value fixed before the adversary runs, and the guessed or accepted randomizers bounded
on one query budget (`BonsaiProof/ROM/SharedBudget.lean`).

- `sharedBound_custody`: for a custody key the advantage is at most
  `2 · q / 2^160 + q / 2^163 + q / 2^320 + 2 / 2^1496310 + q · qs / 2^512 + (q + qs)² / 2^513`.
  The two units are the target hits with the guessed randomizers
  (`prEvent_targetWin_or_guess_le`) and the hidden inputs with the query keyed by SK.prf
  (`prEvent_hiddenWin_or_prfQueried_le`); `q / 2^163` is the covered digests.
- `sharedBound_regular`: for a regular key and `q + 2^32 ≤ 2^159` the advantage is at most
  `2 · q / 2^160 + q / 2^162 + q / 2^320 + 2 / 2^1496310` plus the two 512-bit terms. The two
  units are the target hits, which include the preimage of a derived sibling, with the accepted
  randomizers (`prEvent_targetWin_or_badAt_le_unit`), and the hidden inputs with the query keyed
  by SK.prf; `q / 2^162` is the covered digests.
- `custodyBoundShared` (NUM3): `Statements.CustodyBound c 0 η` with `c = 17/8 + 1 / 2^160`.
- `regularBoundShared` (NUM3): `Statements.RegularBound c 0 η` with `c = 9/4 + 1 / 2^160`. For
  `q + 2^32 > 2^159` the bound is at least 1, since then `9 · q ≥ 4 · 2^160`.

The lower-order terms `η` are those of the direct finish (`BonsaiProof/ROM/DirectAssembly.lean`).
The arithmetic of the constants is in `BonsaiProof/Numerics/FinishConstants.lean`
(`shared_custody_linear_eq`, `shared_regular_linear_eq`). The release theorems
`custody_release_shared` and `regular_release_shared` (`BonsaiProof/Theorems.lean`) are the last
two, with the exponent written out.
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
`2 · q / 2^160 + q / 2^163 + q / 2^320 + 2 / 2^1496310 + q · qs / 2^512 + (q + qs)² / 2^513`.
The events of a win are grouped into four: the target hits with the guessed randomizers, the
hidden inputs with the query keyed by SK.prf, an exhausted search, and the other events of a
covered digest. -/
theorem sharedBound_custody (hs : qs ≤ signingBudget .custody) (hA : A.QueryBound q qs) :
    advantage .custody A ≤ q / 2 ^ 160 + (q / 2 ^ 160 + q / 2 ^ 320 + 1 / 2 ^ exhaustionBits) +
      1 / 2 ^ exhaustionBits +
      (q / 2 ^ 163 + ((qs * q : ℕ) / 2 ^ 512 + ((q + qs) ^ 2 : ℕ) / 2 ^ 513)) := by
  have hqs : qs ≤ 2 ^ 28 := hs
  -- the four bounds, on the run with a query log
  have hJ := prEvent_targetWin_or_guess_le hA
  have hH := prEvent_hiddenWin_or_prfQueried_le hA .custody
  have hX := prEvent_residualWin_searchExhausted_le .custody A
  have hR : Pr{let z ← directRun .custody A}[
      Coverage.CovHit qs z.2 ∨ PairHit Coverage.linkP Coverage.hitP z.2 ∨
        PairHit Coverage.linkC Coverage.hitC z.2] ≤
      q / 2 ^ 163 + ((qs * q : ℕ) / 2 ^ 512 + ((q + qs) ^ 2 : ℕ) / 2 ^ 513) :=
    prEvent_directRun_le_of_body
      (P := fun _ z => Coverage.CovHit qs z.2 ∨ PairHit Coverage.linkP Coverage.hitP z.2 ∨
        PairHit Coverage.linkC Coverage.hitC z.2)
      fun K S => Coverage.prEvent_body_rest_le hA hqs K S
  rw [prEvent_directRun_eq] at hJ hX hR
  rw [advantage_eq_prEvent_instrumented .custody A directPre fun _ => pure ()]
  change Pr{let z ← directRun .custody A}[z.1.wins = true] ≤ _
  rw [prEvent_directRun_eq]
  refine (prEvent_mono_of_support _ _ _ fun z hz hwin => ?_).trans
    ((prEvent_or_le _ _ _).trans (add_le_add ((prEvent_or_le _ _ _).trans (add_le_add
      ((prEvent_or_le _ _ _).trans (add_le_add hJ hH)) hX)) hR))
  have hzD := mem_support_directRun_of_directRunQ hz
  rcases win_cases hzD hwin with h | h | h | h | h | h
  · exact .inl (.inl (.inl (.inl (.inl h))))
  · exact .inl (.inl (.inl (.inl (.inr (.inl h)))))
  · exact .inl (.inl (.inr (.inl h)))
  · exact .inl (.inr h)
  · exact .inl (.inl (.inl (.inl (.inr (.inr h)))))
  · rcases Coverage.events_of_coveredWin hA hz h with h | h | h | h | h
    · exact .inl (.inl (.inr (.inr h)))
    · exact .inr (.inl h)
    · exact .inl (.inl (.inl (.inr h)))
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr h))

/-- **The bound of the shared-budget finish, regular keys.** For a regular key and an adversary
of cost at most `q`, with `q + 2^32 ≤ 2^159`, with at most `qs ≤ 2^21` signing queries, the
EU-CMA advantage is at most `2 · q / 2^160 + q / 2^162 + q / 2^320 + 2 / 2^1496310` plus the two
512-bit terms. The events of a win are grouped into four: the target hits with the accepted
randomizers, the hidden inputs with the query keyed by SK.prf, an exhausted search, and the other
events of a covered digest. -/
theorem sharedBound_regular (hs : qs ≤ signingBudget .regular) (hA : A.QueryBound q qs)
    (hq : q + 2 ^ 32 ≤ 2 ^ 159) :
    advantage .regular A ≤ q / 2 ^ 160 +
      (q / 2 ^ 160 + q / 2 ^ 320 + 1 / 2 ^ exhaustionBits) + 1 / 2 ^ exhaustionBits +
      (q / 2 ^ 162 + Coverage.regularCoverEta q qs) := by
  have hqs : qs ≤ 2 ^ 21 := hs
  have hJ := prEvent_targetWin_or_badAt_le_unit hA hq
  have hH := prEvent_hiddenWin_or_prfQueried_le hA .regular
  have hX := prEvent_residualWin_searchExhausted_le .regular A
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
  rw [prEvent_directRun_eq] at hJ hX hR
  rw [advantage_eq_prEvent_instrumented .regular A directPre fun _ => pure ()]
  change Pr{let z ← directRun .regular A}[z.1.wins = true] ≤ _
  rw [prEvent_directRun_eq]
  refine (prEvent_mono_of_support _ _ _ fun z hz hwin => ?_).trans
    ((prEvent_or_le _ _ _).trans (add_le_add ((prEvent_or_le _ _ _).trans (add_le_add
      ((prEvent_or_le _ _ _).trans (add_le_add hJ hH)) hX)) hR))
  have hzD := mem_support_directRun_of_directRunQ hz
  rcases win_cases hzD hwin with h | h | h | h | h | h
  · exact .inl (.inl (.inl (.inl (.inl h))))
  · exact .inl (.inl (.inl (.inl (.inr (.inl h)))))
  · exact .inl (.inl (.inr (.inl h)))
  · exact .inl (.inr h)
  · exact .inl (.inl (.inl (.inl (.inr (.inr h)))))
  · rcases Coverage.regular_events_of_coveredWin hA hzD h with
      (⟨o, person, input, hm, ho⟩ | hd) | hb | hc
    · exact .inl (.inl (.inr (.inr ⟨person, input, Coverage.mem_qlog_of_other _ hz _ hm ho⟩)))
    · exact .inr (.inr hd)
    · exact .inl (.inl (.inl (.inr hb)))
    · exact .inr (.inl hc)

end Bounds

/-! ## The constants (NUM3) -/

section Constants

/-- **NUM3, custody keys, shared-budget finish.** The custody statement holds with
`c = 17/8 + 1 / 2^160`, `c₀ = 0` and the lower-order term
`2 / 2^1496310 + q · qs / 2^512 + (q + qs)² / 2^513`.

In `c`, `17/8` is 1 for the collisions of F, H and T, the digit-hash collision and the guessed
randomizers together, 1 for the hidden inputs with the query keyed by SK.prf and `1/8` for the
covered digests. The hidden inputs have one term `q / 2^320`, which counts `2^-160`. -/
theorem custodyBoundShared : Statements.CustodyBound (17 / 8 + 1 / 2 ^ 160) 0 fun q qs =>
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
`c = 9/4 + 1 / 2^160`, `c₀ = 0` and the lower-order term
`2 / 2^1496310 + (q + 2^32 qs)² / 2^512 + (q + 2^32 qs)² / 2^513`.

In `c`, `9/4` is 1 for the collisions of F, H and T, the digit-hash collision, the preimage of a
derived sibling and the accepted randomizers together, 1 for the hidden inputs with the query
keyed by SK.prf and `1/4` for the covered digests. The hidden inputs have one term `q / 2^320`,
which counts `2^-160`. The first unit needs `q + 2^32 ≤ 2^159`; beyond that `9 · q ≥ 4 · 2^160`,
and the bound is at least 1. -/
theorem regularBoundShared : Statements.RegularBound (9 / 4 + 1 / 2 ^ 160) 0 fun q qs =>
    2 / 2 ^ exhaustionBits + ((q + qs * 2 ^ 32) ^ 2 : ℕ) / 2 ^ 512 +
      ((q + qs * 2 ^ 32) ^ 2 : ℕ) / 2 ^ 513 := by
  refine ⟨fun A q qs hs hA => ?_, fun q qs hq hs => ?_⟩
  · beta_reduce
    rw [securityBits_eq, ENNReal.coe_zero, add_zero]
    by_cases hq : q + 2 ^ 32 ≤ 2 ^ 159
    · refine (sharedBound_regular hs hA hq).trans (le_of_eq ?_)
      rw [← Numerics.FinishConstants.shared_regular_linear_eq, Coverage.regularCoverEta]
      simp only [div_eq_mul_inv]
      ring
    · have h1 := Numerics.FinishConstants.one_le_coe_mul_div (c := 9) (d := 4) (q := q)
        (by norm_num) (1 / 2 ^ 160) (by omega)
      simp only [Nat.cast_ofNat] at h1
      rw [advantage_eq_prEvent_instrumented .regular A directPre fun _ => pure ()]
      exact (prEvent_le_one _).trans (h1.trans le_self_add)
  · beta_reduce
    rw [add_assoc]
    exact Numerics.FinishConstants.regular_eta_le le_exhaustionBits
      (Coverage.regularCoverEta_le hq hs)

end Constants

end BonsaiProof.ROM
