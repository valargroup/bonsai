import BonsaiProof.Compression.IcmAssembly

/-!
# The chain of the hops with the covered digest bounded directly

T6-B bounds the covered digest of `game3` by the ITSR advantage of `redItsr`
(`prEvent_covered_le`), and `Hops.itsr` asks for the average of that advantage. The ITSR notion
is won by every output whose digest is covered, also by one whose signature does not verify or
does not decode, and the cost of the adversary does not bound the message of such an output.
The covered digest of `game3` is an event of a winning run: the forgery verifies, and its digest
is hashed by the verification, inside the cost. So the compression model bounds the covered
digest of `game3` itself, and this file has the chain of `advantage_le_of_hops` with that bound
in the place of `Hops.itsr`.

- `avg_itsrAdvantage_le_one`: the field `Hops.itsr` holds with the bound 1.
- `advantage_le_of_hops_covered`: **the chain.**
-/

open OracleSpec OracleComp ENNReal

namespace BonsaiProof.Compression

open BonsaiSpec BonsaiSpec.Scheme BonsaiSpec.Security BonsaiSpec.Security.Notions
  BonsaiProof.Scheme BonsaiProof.StandardModel BonsaiProof.StandardModel.Collection
  BonsaiProof.Generic.Wots PRFScheme

/-- The field `Hops.itsr` holds with the bound 1. -/
theorem avg_itsrAdvantage_le_one (mode : Mode) (A : Security.Compression.Adversary) :
    avg (fun g => itsrAdvantage (hashesAt g) mode
      (redItsr (hashesAt g) mode (stdAdv g A))) ≤ 1 :=
  BonsaiProof.ROM.tsum_prEvent_mul_le_of_forall_mem_support _ fun _ _ => prEvent_le_one _

/-- **The chain with the covered digest bounded directly.** With the hops of T6-B in the
compression model and a bound `c` of the average probability of the covered digest in `game3`,
the compression advantage is at most the sum of the bounds, with `c` in the place of the bound
of ITSR. The field `Hops.itsr` is not used. -/
theorem advantage_le_of_hops_covered {mode : Mode} {A : Security.Compression.Adversary}
    {ε : HopBounds} {c : ℝ≥0∞} (h : Hops mode A ε)
    (hcov : avg (fun g => Pr{let o ← game3 (hashesAt g) mode (stdAdv g A)}[
      CoveredEv (hashesAt g) mode o]) ≤ c) :
    Security.Compression.advantage mode A ≤
      ε.key + ε.seed + ε.prf + (c + ε.openPre + ε.tree + ε.sibling + ε.roots + ε.otsKey +
        ε.leaf + (ε.stcr + ((∑ k ∈ Finset.range 6, ε.ud k) + (ε.tcr + ε.pre))) +
          ε.exhaustion) := by
  -- The key hops.
  have h0 : Security.Compression.advantage mode A ≤
      avg (fun g => prTrue (game2 (hashesAt g) mode (stdAdv g A))) +
        ε.prf + ε.seed + ε.key := by
    rw [advantage_eq_avg]
    have e1 : avg (fun g => StandardModel.advantage (hashesAt g) mode (stdAdv g A)) =
        avg (fun g => prTrue ((prfK (hashesAt g)).prfRealExperiment
          (redK (hashesAt g) mode (stdAdv g A)))) :=
      avg_congr fun g => by rw [prTrue, prfRealExperiment_redK]; rfl
    have e2 : avg (fun g => prTrue (prfIdealExperiment (redK (hashesAt g) mode (stdAdv g A)))) =
        avg (fun g => prTrue ((prfSeed (hashesAt g)).prfRealExperiment
          (redSeed (hashesAt g) mode (stdAdv g A)))) :=
      avg_congr fun g => by
        rw [prTrue, prTrue, prfIdealExperiment_redK,
          (game0F_evalDistEq _ mode _).prEvent_eq (· = true),
          (prfRealExperiment_redSeed _ mode _).prEvent_eq (· = true)]
    have e3 : avg (fun g => prTrue (prfIdealExperiment (redSeed (hashesAt g) mode (stdAdv g A)))) =
        avg (fun g => prTrue ((prfPrf (hashesAt g)).prfRealExperiment
          (redPrf (hashesAt g) mode (stdAdv g A)))) :=
      avg_congr fun g => by
        rw [prTrue, prTrue, prfIdealExperiment_redSeed,
          (prfRealExperiment_redPrf _ mode _).prEvent_eq (· = true)]
    have e4 : avg (fun g => prTrue (prfIdealExperiment (redPrf (hashesAt g) mode (stdAdv g A)))) =
        avg (fun g => prTrue (game2 (hashesAt g) mode (stdAdv g A))) :=
      avg_congr fun g => by rw [prTrue, prfIdealExperiment_redPrf]
    rw [e1]
    refine h.key.trans (add_le_add ?_ le_rfl)
    rw [e2]
    refine h.seed.trans (add_le_add ?_ le_rfl)
    rw [e3]
    refine h.prf.trans (add_le_add ?_ le_rfl)
    rw [e4]
  -- The one-time keys.
  have hw : avg (fun g => (wotsC (hashesAt g)).advantage
      (redWots (hashesAt g) mode (stdAdv g A))) ≤
      ε.stcr + ((∑ k ∈ Finset.range 6, ε.ud k) + (ε.tcr + ε.pre)) := by
    have h8 : ∀ g, (wotsC (hashesAt g)).advantage (redWots (hashesAt g) mode (stdAdv g A)) ≤
        sTcrAdvantage (collection (hashesAt g)) (memberG (hashesAt g)) qualifies smallest
          ((wotsC (hashesAt g)).stcrRed (redWots (hashesAt g) mode (stdAdv g A))) +
        prTrue ((wots (hashesAt g)).game (startAt 0) (wotsAdv mode A g)) :=
      fun g => by
        have hsearch : (wotsC (hashesAt g)).search = smallest := funext (search_wotsC _)
        have h8 := (wotsC (hashesAt g)).advantage_le (wots_lawful _) (wotsC_lawful _)
          (redWots (hashesAt g) mode (stdAdv g A))
        rw [hsearch] at h8
        exact h8
    refine (avg_mono h8).trans ?_
    rw [avg_add]
    refine add_le_add h.stcr ((avg_hybrid_le h 6 le_rfl).trans (add_le_add le_rfl ?_))
    have hl : ∀ g, prTrue ((wots (hashesAt g)).game (startAt 6) (wotsAdv mode A g)) ≤
        tcrAdvantage (collection (hashesAt g)) (memberF (hashesAt g))
          ((wots (hashesAt g)).tcrRed (wotsAdv mode A g)) +
        preAdvantage (collection (hashesAt g)) (memberF (hashesAt g))
          ((wots (hashesAt g)).preRed (wotsAdv mode A g)) :=
      fun g => game_last_le (wots (hashesAt g)) (wots_lawful _) (wotsAdv mode A g)
    refine (avg_mono hl).trans ?_
    rw [avg_add]
    exact add_le_add h.tcr h.pre
  -- The events of `game3`.
  have h3 : avg (fun g => prTrue (game2 (hashesAt g) mode (stdAdv g A))) ≤
      c + ε.openPre + ε.tree + ε.sibling + ε.roots + ε.otsKey + ε.leaf +
        (ε.stcr + ((∑ k ∈ Finset.range 6, ε.ud k) + (ε.tcr + ε.pre))) + ε.exhaustion := by
    have hg : ∀ g, prTrue (game2 (hashesAt g) mode (stdAdv g A)) ≤
        Pr{let o ← game3 (hashesAt g) mode (stdAdv g A)}[CoveredEv (hashesAt g) mode o] +
        openPreAdvantage (collection (hashesAt g)) (memberF (hashesAt g))
          (redOpen (hashesAt g) mode (stdAdv g A)) +
        tcrAdvantage (collection (hashesAt g)) (memberH (hashesAt g))
          (redTreeColl (hashesAt g) mode (stdAdv g A)) +
        preUAdvantage (collection (hashesAt g)) (memberH (hashesAt g))
          (redSibling (hashesAt g) mode (stdAdv g A)) +
        tcrAdvantage (collection (hashesAt g)) (memberT (hashesAt g) 18)
          (redRootsColl (hashesAt g) mode (stdAdv g A)) +
        tcrAdvantage (collection (hashesAt g)) (memberT (hashesAt g) 53)
          (redOtsKeyColl (hashesAt g) mode (stdAdv g A)) +
        tcrAdvantage (collection (hashesAt g)) (memberF (hashesAt g))
          (redLeafColl (hashesAt g) mode (stdAdv g A)) +
        (wotsC (hashesAt g)).advantage (redWots (hashesAt g) mode (stdAdv g A)) +
        StandardModel.exhaustion (hashesAt g) mode := fun g => by
      rw [prTrue, prEvent_game2_eq_game3]
      refine (prEvent_game3_le_exhausted _ mode _).trans ?_
      rw [prEvent_anyExhausted]
      gcongr
      · exact prEvent_unrevealed_le _ mode _
      · exact prEvent_treeColl_le _ mode _
      · exact prEvent_sibling_le _ mode _
      · exact prEvent_rootsColl_le _ mode _
      · exact prEvent_otsKeyColl_le _ mode _
      · exact prEvent_leafColl_le _ mode _
      · exact prEvent_wotsForge_le _ mode _
    refine (avg_mono hg).trans ?_
    simp only [avg_add]
    gcongr
    · exact h.openPre
    · exact h.tree
    · exact h.sibling
    · exact h.roots
    · exact h.otsKey
    · exact h.leaf
    · exact h.exhaustion
  refine h0.trans ?_
  calc avg (fun g => prTrue (game2 (hashesAt g) mode (stdAdv g A))) +
        ε.prf + ε.seed + ε.key
      ≤ (c + ε.openPre + ε.tree + ε.sibling + ε.roots + ε.otsKey + ε.leaf +
          (ε.stcr + ((∑ k ∈ Finset.range 6, ε.ud k) + (ε.tcr + ε.pre))) + ε.exhaustion) +
        ε.prf + ε.seed + ε.key := by gcongr
    _ = _ := by ring

end BonsaiProof.Compression
