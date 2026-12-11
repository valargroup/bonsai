import BonsaiProof.Compression.Averaging
import BonsaiProof.StandardModel.GamesBound

/-!
# The compression advantage from the hops of T6-B, averaged over tables

The game sequence of T6-B at the hash family of a uniform compression table.

For a fixed table `g` the compression experiment is the standard-model experiment against
`hashesAt g` (`advantage_eq_average`), and the hops of T6-B hold for it. This file averages them
over `g`.

A distinguishing hop is averaged as a signed difference. T6-B bounds such a hop by an advantage,
the absolute difference of two probabilities for the fixed hash family. Its average over the
tables is not the difference of the averages, and only the latter is a statement about two
experiments with a lazily sampled compression function. So the hops for `K`, SK.seed, SK.prf and
the six hybrids of the chains enter as inequalities between the averages of the real and the
ideal experiment (`Hops.key`, `Hops.seed`, `Hops.prf`, `Hops.ud`), and the identities of T6-B
(`prfRealExperiment_redK`, …, `prEvent_game2_eq_game3`, `prEvent_smUd_udRed`) link them. A hop
that is bounded by the probability of a win enters as the average of that probability.

The unrevealed FORS secret is bounded by T-openPRE (`prEvent_unrevealed_le`), not through L7.

- `avg f`: the average of `f` over a uniform compression table.
- `stdAdv g A`: the adversary of T6-B for the table `g`.
- `HopBounds`, `Hops mode A ε`: the bounds of the hops and what each of them says.
- `advantage_le_of_hops`: the compression advantage is at most the sum of the bounds.
-/

open OracleSpec OracleComp ENNReal

namespace BonsaiProof.Compression

open BonsaiSpec BonsaiSpec.Scheme BonsaiSpec.Security BonsaiSpec.Security.Notions
  BonsaiProof.Scheme BonsaiProof.StandardModel BonsaiProof.StandardModel.Collection
  BonsaiProof.Generic.Wots PRFScheme

/-! ## Averages over tables -/

/-- The average of `f` over a uniform compression table. -/
noncomputable def avg (f : Table → ℝ≥0∞) : ℝ≥0∞ :=
  ∑' g, Pr{let z ← ($ᵗ Table : ProbComp Table)}[z = g] * f g

theorem avg_mono {f h : Table → ℝ≥0∞} (hfh : ∀ g, f g ≤ h g) : avg f ≤ avg h :=
  tsum_le_tsum fun g => mul_le_mul_right (hfh g) _

theorem avg_congr {f h : Table → ℝ≥0∞} (hfh : ∀ g, f g = h g) : avg f = avg h :=
  congrArg avg (funext hfh)

theorem avg_add (f h : Table → ℝ≥0∞) : avg (fun g => f g + h g) = avg f + avg h := by
  simp only [avg, mul_add]
  exact tsum_add

/-- An event after a uniform table is the average of the event. -/
theorem prEvent_table_bind {α : Type} (X : Table → ProbComp α) (P : α → Prop) :
    Pr{let x ← ($ᵗ Table : ProbComp Table) >>= X}[P x] = avg fun g => Pr{let x ← X g}[P x] :=
  prEvent_bind_eq_tsum _ _ _

/-- The probability that a computation returns `true`. -/
noncomputable abbrev prTrue (X : ProbComp Bool) : ℝ≥0∞ := Pr{let b ← X}[b = true]

/-! ## The hops -/

/-- The adversary of T6-B for the table `g`: the adversary under `g`, against the scheme on
messages with their contexts. -/
def stdAdv (g : Table) (A : Security.Compression.Adversary) : StandardModel.Adversary :=
  TableExperiment.toStandard (fixAdv g A)

/-- The adversary against WOTS-TW that T8 makes from the adversary against the one-time keys. -/
noncomputable def wotsAdv (mode : Mode) (A : Security.Compression.Adversary) (g : Table) :
    (wots (hashesAt g)).Adversary :=
  (wotsC (hashesAt g)).wotsRed (redWots (hashesAt g) mode (stdAdv g A))

/-- The bounds of the hops. -/
structure HopBounds where
  key : ℝ≥0∞
  seed : ℝ≥0∞
  prf : ℝ≥0∞
  itsr : ℝ≥0∞
  openPre : ℝ≥0∞
  tree : ℝ≥0∞
  sibling : ℝ≥0∞
  roots : ℝ≥0∞
  otsKey : ℝ≥0∞
  leaf : ℝ≥0∞
  stcr : ℝ≥0∞
  ud : ℕ → ℝ≥0∞
  tcr : ℝ≥0∞
  pre : ℝ≥0∞
  exhaustion : ℝ≥0∞

/-- The sum of the bounds. -/
noncomputable def HopBounds.total (ε : HopBounds) : ℝ≥0∞ :=
  ε.key + ε.seed + ε.prf + (ε.itsr + ε.openPre + ε.tree + ε.sibling + ε.roots + ε.otsKey +
    ε.leaf + (ε.stcr + ((∑ k ∈ Finset.range 6, ε.ud k) + (ε.tcr + ε.pre))) + ε.exhaustion)

/-- **The hops of T6-B in the compression model**, for the adversaries of T6-B at the hash family
of a uniform table. A distinguishing hop compares the averages of the real and the ideal
experiment; every other hop bounds the average probability of a win. -/
structure Hops (mode : Mode) (A : Security.Compression.Adversary) (ε : HopBounds) : Prop where
  /-- A-PRF-K. -/
  key : avg (fun g => prTrue ((prfK (hashesAt g)).prfRealExperiment
      (redK (hashesAt g) mode (stdAdv g A)))) ≤
    avg (fun g => prTrue (prfIdealExperiment (redK (hashesAt g) mode (stdAdv g A)))) + ε.key
  /-- A-PRF-SEED. -/
  seed : avg (fun g => prTrue ((prfSeed (hashesAt g)).prfRealExperiment
      (redSeed (hashesAt g) mode (stdAdv g A)))) ≤
    avg (fun g => prTrue (prfIdealExperiment (redSeed (hashesAt g) mode (stdAdv g A)))) + ε.seed
  /-- A-PRF-MSG and A-PRF-SIB. -/
  prf : avg (fun g => prTrue ((prfPrf (hashesAt g)).prfRealExperiment
      (redPrf (hashesAt g) mode (stdAdv g A)))) ≤
    avg (fun g => prTrue (prfIdealExperiment (redPrf (hashesAt g) mode (stdAdv g A)))) + ε.prf
  /-- A-ITSR. -/
  itsr : avg (fun g => itsrAdvantage (hashesAt g) mode
    (redItsr (hashesAt g) mode (stdAdv g A))) ≤ ε.itsr
  /-- A-FORS-SK, as T-openPRE. -/
  openPre : avg (fun g => openPreAdvantage (collection (hashesAt g)) (memberF (hashesAt g))
    (redOpen (hashesAt g) mode (stdAdv g A))) ≤ ε.openPre
  /-- A-TCR-H. -/
  tree : avg (fun g => tcrAdvantage (collection (hashesAt g)) (memberH (hashesAt g))
    (redTreeColl (hashesAt g) mode (stdAdv g A))) ≤ ε.tree
  /-- A-PREU-H. -/
  sibling : avg (fun g => preUAdvantage (collection (hashesAt g)) (memberH (hashesAt g))
    (redSibling (hashesAt g) mode (stdAdv g A))) ≤ ε.sibling
  /-- A-TCR-T18. -/
  roots : avg (fun g => tcrAdvantage (collection (hashesAt g)) (memberT (hashesAt g) 18)
    (redRootsColl (hashesAt g) mode (stdAdv g A))) ≤ ε.roots
  /-- A-TCR-T53. -/
  otsKey : avg (fun g => tcrAdvantage (collection (hashesAt g)) (memberT (hashesAt g) 53)
    (redOtsKeyColl (hashesAt g) mode (stdAdv g A))) ≤ ε.otsKey
  /-- A-TCR-F at the FORS leaves. -/
  leaf : avg (fun g => tcrAdvantage (collection (hashesAt g)) (memberF (hashesAt g))
    (redLeafColl (hashesAt g) mode (stdAdv g A))) ≤ ε.leaf
  /-- A-STCR-G. -/
  stcr : avg (fun g => sTcrAdvantage (collection (hashesAt g)) (memberG (hashesAt g)) qualifies
    smallest ((wotsC (hashesAt g)).stcrRed (redWots (hashesAt g) mode (stdAdv g A)))) ≤ ε.stcr
  /-- A-UD-F, hybrid `k`. -/
  ud : ∀ k < 6,
    avg (fun g => prTrue (smUd (collection (hashesAt g)) (memberF (hashesAt g)) true
      ((wots (hashesAt g)).udRed k (wotsAdv mode A g)))) ≤
    avg (fun g => prTrue (smUd (collection (hashesAt g)) (memberF (hashesAt g)) false
      ((wots (hashesAt g)).udRed k (wotsAdv mode A g)))) + ε.ud k
  /-- A-TCR-F in the chains. -/
  tcr : avg (fun g => tcrAdvantage (collection (hashesAt g)) (memberF (hashesAt g))
    ((wots (hashesAt g)).tcrRed (wotsAdv mode A g))) ≤ ε.tcr
  /-- A-PRE-F. -/
  pre : avg (fun g => preAdvantage (collection (hashesAt g)) (memberF (hashesAt g))
    ((wots (hashesAt g)).preRed (wotsAdv mode A g))) ≤ ε.pre
  /-- The exhaustion term. -/
  exhaustion : avg (fun g => StandardModel.exhaustion (hashesAt g) mode) ≤ ε.exhaustion

/-! ## The chain -/

/-- The compression advantage is the average standard-model advantage. -/
theorem advantage_eq_avg (mode : Mode) (A : Security.Compression.Adversary) :
    Security.Compression.advantage mode A =
      avg fun g => StandardModel.advantage (hashesAt g) mode (stdAdv g A) := by
  rw [advantage_eq_average, prEvent_table_bind]
  exact avg_congr fun g => (TableExperiment.advantage_eq_advantageAt _ mode _).symm

/-- The hybrids of the chains: hybrid 0 is at most the bounds of the first `n` hops and hybrid
`n`. -/
theorem avg_hybrid_le {mode : Mode} {A : Security.Compression.Adversary} {ε : HopBounds}
    (h : Hops mode A ε) (n : ℕ) (hn : n ≤ 6) :
    avg (fun g => prTrue ((wots (hashesAt g)).game (startAt 0) (wotsAdv mode A g))) ≤
      (∑ k ∈ Finset.range n, ε.ud k) +
        avg (fun g => prTrue ((wots (hashesAt g)).game (startAt n) (wotsAdv mode A g))) := by
  induction n with
  | zero => simp
  | succ n ih =>
    refine (ih (by omega)).trans ?_
    rw [Finset.sum_range_succ, add_assoc]
    refine add_le_add le_rfl ?_
    have er : ∀ g, prTrue (smUd (collection (hashesAt g)) (memberF (hashesAt g)) true
        ((wots (hashesAt g)).udRed n (wotsAdv mode A g))) =
        prTrue ((wots (hashesAt g)).game (startAt n) (wotsAdv mode A g)) := fun g =>
      prEvent_smUd_udRed (wots (hashesAt g)) (wots_lawful _) n true (wotsAdv mode A g)
    have ei : ∀ g, prTrue (smUd (collection (hashesAt g)) (memberF (hashesAt g)) false
        ((wots (hashesAt g)).udRed n (wotsAdv mode A g))) =
        prTrue ((wots (hashesAt g)).game (startAt (n + 1)) (wotsAdv mode A g)) := fun g =>
      prEvent_smUd_udRed (wots (hashesAt g)) (wots_lawful _) n false (wotsAdv mode A g)
    have e := h.ud n (by omega)
    rw [avg_congr er, avg_congr ei] at e
    rwa [add_comm]

/-- **The chain.** With the hops of T6-B in the compression model, the compression advantage is
at most the sum of their bounds. -/
theorem advantage_le_of_hops {mode : Mode} {A : Security.Compression.Adversary} {ε : HopBounds}
    (h : Hops mode A ε) : Security.Compression.advantage mode A ≤ ε.total := by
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
      ε.itsr + ε.openPre + ε.tree + ε.sibling + ε.roots + ε.otsKey + ε.leaf +
        (ε.stcr + ((∑ k ∈ Finset.range 6, ε.ud k) + (ε.tcr + ε.pre))) + ε.exhaustion := by
    have hg : ∀ g, prTrue (game2 (hashesAt g) mode (stdAdv g A)) ≤
        itsrAdvantage (hashesAt g) mode (redItsr (hashesAt g) mode (stdAdv g A)) +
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
      · exact prEvent_covered_le _ mode _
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
    · exact h.itsr
    · exact h.openPre
    · exact h.tree
    · exact h.sibling
    · exact h.roots
    · exact h.otsKey
    · exact h.leaf
    · exact h.exhaustion
  refine h0.trans ?_
  rw [HopBounds.total]
  calc avg (fun g => prTrue (game2 (hashesAt g) mode (stdAdv g A))) +
        ε.prf + ε.seed + ε.key
      ≤ (ε.itsr + ε.openPre + ε.tree + ε.sibling + ε.roots + ε.otsKey + ε.leaf +
          (ε.stcr + ((∑ k ∈ Finset.range 6, ε.ud k) + (ε.tcr + ε.pre))) + ε.exhaustion) +
        ε.prf + ε.seed + ε.key := by gcongr
    _ = _ := by ring

end BonsaiProof.Compression
