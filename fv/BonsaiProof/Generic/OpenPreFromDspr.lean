import BonsaiSpec.Security.Notions
import VCVio.OracleComp.SimSemantics.StateT.Measure
import VCVio.OracleComp.Constructions.SampleableType.Measure
import VCVio.OracleComp.EvalDist.Sum

/-!
# T-openPRE from SM-DSPR and SM-TCR (L7)

T-openPRE of a tweakable hash from SM-DSPR and SM-TCR.

Source: lemma L7 (FORS secrets) of `fv/sphincs-roadmap.typ`, for the notions of
`BonsaiSpec/Security/Notions.lean`: for every T-openPRE adversary `adv`,
`openPreAdvantage C m adv ≤ dsprAdvantage C m (toDspr m adv) + 3 * tcrAdvantage C m (toTcr m adv)`
(`openPreAdvantage_le`). The proof is Claim 23 of [BHK+19], which follows [BH19]; the reductions
are those of the EasyCrypt proof `OpenPRE_From_TCR_DSPR_THF.eca` (repository
`MM45/FV-SPHINCSPLUS-EC`).

**The reductions.** Both run the first stage of `adv` and answer each of its challenges on a
tweak by a challenge of SM-TCR on that tweak and a uniform message (`choose`). In the second
stage they know the messages of the targets, so they answer the opening queries of `adv`
themselves (`forgeWith`). `toTcr` returns the output of `adv`. `toDspr` names the same target and
says that it has a second preimage, unless `adv` returned the message of the target without
opening it.

**The common experiment.** `experiment C m adv p` runs both stages of `adv` at the public
parameter `p` and returns a `Run`: the targets with their hidden messages, the tweaks of the
collection queries, the output of `adv` and the opened indices. `game` draws `p` first. T-openPRE,
SM-TCR and the two experiments of SM-DSPR for the reductions are the events `Run.winsOpen`,
`Run.winsTcr`, `Run.winsDspr false` and `Run.winsDspr true` of `game` (`openPre_evalDistEq`,
`smTcr_toTcr`, `smDspr_toDspr`).

**The symmetry.** Let `π a` be a permutation of the messages for every tweak `a` that preserves
the digests under `a`. Replacing the message `x` of target `n`, with tweak `a`, by `π a x`
preserves the probability of every event of the runs that do not open `n`
(`prEvent_experiment_swap`): the first stage sees only the digest of `x`, and `π a x` is uniform
when `x` is (`first_swapAt`); the second stage sees `x` only if it opens `n`
(`prEvent_openOracles_congr`).

**The accounting.** `Run.Same` is the event that a valid run returns the message of an unopened
target that has a second preimage, and `Run.Other` the event that it returns a second preimage of
the message of an unopened target. On every run, the indicators satisfy
`winsOpen + winsDspr true + 2 · Other ≤ winsDspr false + 3 · winsTcr + 2 · Same` (`Run.account`).
The symmetry for the permutation that exchanges a message `v` with a second preimage of `v` gives
`Pr[Same] ≤ Pr[Other]` (`prEvent_same_le_other`): it maps the runs of `Same` that return `v` at
index `n` into the runs of `Other` that return `v` at index `n`. The two together are the bound.
[BHK+19] conditions on the number `i` of preimages of the target digest and uses that the
adversary returns the hidden message with probability `1/i`; the inequality `Pr[Same] ≤ Pr[Other]`
is the consequence `1/i ≤ (i − 1)/i` for `i ≥ 2` that the bound needs.

References: [BHK+19] Bernstein, Hülsing, Kölbl, Niederhagen, Rijneveld, Schwabe, "The SPHINCS+
signature framework" (ePrint 2019/1086); [BH19] Bernstein, Hülsing, "Decisional second-preimage
resistance: when does SPR imply PRE?" (ePrint 2019/492).
-/

open OracleSpec OracleComp ENNReal

namespace BonsaiProof.Generic.OpenPreFromDspr

open BonsaiSpec.Security.Notions

variable {P T Q A X Y : Type}

/-! ## The reductions -/

/-- The oracles of the first stage of SM-TCR and SM-DSPR. -/
abbrev tcrSpec (Q A X Y : Type) := unifSpec + ((A × X →ₒ Y) + (Q →ₒ Y))

/-- The handler of the first stage of both reductions: uniform sampling and collection queries
are passed on, and a challenge on a tweak is answered by a challenge of SM-TCR on that tweak and
a uniform message. -/
def chooseImpl [SampleableType X] :
    QueryImpl (unifSpec + ((A →ₒ Y) + (Q →ₒ Y))) (OracleComp (tcrSpec Q A X Y)) where
  toFun
    | .inl n => liftM ((tcrSpec Q A X Y).query (Sum.inl n))
    | .inr (.inl a) => do
      let x ← ($ᵗ X : OracleComp (tcrSpec Q A X Y) X)
      liftM ((tcrSpec Q A X Y).query (Sum.inr (Sum.inl (a, x))))
    | .inr (.inr q) => liftM ((tcrSpec Q A X Y).query (Sum.inr (Sum.inr q)))

/-- The first stage of both reductions: the first stage of the T-openPRE adversary, with each of
its challenges answered by a challenge of SM-TCR on a uniform message. -/
def choose [SampleableType X] (adv : OpenPreAdversary P Q A X Y) :
    OracleComp (unifSpec + ((A × X →ₒ Y) + (Q →ₒ Y))) adv.State :=
  simulateQ chooseImpl adv.choose

/-- The targets with their digests: the record of the challenge oracle of T-openPRE. -/
def withDigests (m : Member P T A X Y) (p : P) (targets : List (A × X)) : List (A × X × Y) :=
  targets.map fun t => (t.1, t.2, m.eval p t.1 t.2)

/-- The oracles of the second stage of T-openPRE: uniform sampling and the opening oracle. -/
def openOracles (targets : List (A × X × Y)) :
    QueryImpl (unifSpec + (ℕ →ₒ Option X)) (StateT (List ℕ) ProbComp) :=
  (QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (List ℕ) ProbComp) + openOracle targets

/-- The second stage of the adversary with its opening queries answered from the targets:
its output and the opened indices. -/
def forgeWith (m : Member P T A X Y) (adv : OpenPreAdversary P Q A X Y) (targets : List (A × X))
    (st : adv.State) (p : P) : ProbComp ((ℕ × X) × List ℕ) :=
  (simulateQ (openOracles (withDigests m p targets))
    (adv.forge (targets.map fun t => (t.1, m.eval p t.1 t.2)) st p)).run []

/-- The SM-TCR adversary: the output of the T-openPRE adversary. -/
def toTcr [SampleableType X] (m : Member P T A X Y) (adv : OpenPreAdversary P Q A X Y) :
    TcrAdversary P Q A X Y where
  State := adv.State
  choose := choose adv
  forge targets st p := Prod.fst <$> forgeWith m adv targets st p

/-- The SM-DSPR adversary: it names the target of the T-openPRE adversary and says that it has a
second preimage unless the adversary returned the target message itself without opening it. -/
def toDspr [SampleableType X] [DecidableEq X] (m : Member P T A X Y)
    (adv : OpenPreAdversary P Q A X Y) : DsprAdversary P Q A X Y where
  State := adv.State
  choose := choose adv
  decide targets st p :=
    (fun out => (out.1.1, match targets[out.1.1]? with
      | none => true
      | some t => decide (out.1.1 ∈ out.2 ∨ out.1.2 ≠ t.2))) <$> forgeWith m adv targets st p

/-! ## The common experiment -/

/-- The challenge oracle of the common experiment: the digest of a hidden uniform message under
the queried tweak. The record keeps the tweak and the message. -/
def hidChallenge [SampleableType X] (m : Member P T A X Y) (p : P) :
    QueryImpl (A →ₒ Y) (StateT (List (A × X) × List T) ProbComp) where
  toFun a := do
    let x ← (($ᵗ X : ProbComp X) : StateT _ ProbComp X)
    record (a, x)
    return m.eval p a x

/-- The first stage of the common experiment at the public parameter `p`. -/
def first [SampleableType X] (C : Collection P T Q Y) (m : Member P T A X Y)
    (adv : OpenPreAdversary P Q A X Y) (p : P) : ProbComp (adv.State × List (A × X) × List T) :=
  (simulateQ (stageOracles (hidChallenge m p) C p) adv.choose).run ([], [])

/-- An outcome of the common experiment: the targets, the tweaks of the collection queries, the
index and the message that the adversary returns, and the indices that it opened. -/
structure Run (T A X : Type) where
  targets : List (A × X)
  coll : List T
  index : ℕ
  message : X
  opened : List ℕ

/-- The second stage of the common experiment after the first stage ended in `z`. -/
def second (m : Member P T A X Y) (adv : OpenPreAdversary P Q A X Y) (p : P)
    (z : adv.State × List (A × X) × List T) : ProbComp (Run T A X) :=
  (fun out => ⟨z.2.1, z.2.2, out.1.1, out.1.2, out.2⟩) <$> forgeWith m adv z.2.1 z.1 p

/-- The common experiment at the public parameter `p`: both stages of the T-openPRE adversary,
with the hidden messages in the record. -/
def experiment [SampleableType X] (C : Collection P T Q Y) (m : Member P T A X Y)
    (adv : OpenPreAdversary P Q A X Y) (p : P) : ProbComp (Run T A X) :=
  first C m adv p >>= second m adv p

/-- The common experiment with its public parameter. -/
def game [SampleableType P] [SampleableType X] (C : Collection P T Q Y) (m : Member P T A X Y)
    (adv : OpenPreAdversary P Q A X Y) : ProbComp (P × Run T A X) := do
  let p ← $ᵗ P
  let r ← experiment C m adv p
  return (p, r)

section Events

variable [DecidableEq T] (m : Member P T A X Y) (p : P) (r : Run T A X)

/-- The first stage of the run is valid. -/
def Run.valid : Bool := Valid (r.targets.map fun t => m.tweak t.1) r.coll

variable [DecidableEq Y]

/-- The run wins T-openPRE. -/
def Run.winsOpen : Bool :=
  match r.targets[r.index]? with
  | none => false
  | some (a, x) => decide (r.index ∉ r.opened ∧ m.eval p a r.message = m.eval p a x) && r.valid m

variable [DecidableEq X]

/-- The run wins SM-TCR. -/
def Run.winsTcr : Bool :=
  match r.targets[r.index]? with
  | none => false
  | some (a, x) => decide (r.message ≠ x ∧ m.eval p a r.message = m.eval p a x) && r.valid m

open scoped Classical in
/-- The run wins the experiment of SM-DSPR with `trivial`. -/
noncomputable def Run.winsDspr (trivial : Bool) : Bool :=
  match r.targets[r.index]? with
  | none => false
  | some (a, x) => (decide (SecondPreimage m p a x) ==
      (trivial || decide (r.index ∈ r.opened ∨ r.message ≠ x))) && r.valid m

end Events

/-! ## The four experiments as events of the common experiment -/

section Composites

variable [SampleableType X] (C : Collection P T Q Y) (m : Member P T A X Y)
  (adv : OpenPreAdversary P Q A X Y) (p : P)

/-- The first stage of the reductions under the oracles of SM-TCR is the first stage of the
common experiment. -/
theorem simulateQ_choose :
    simulateQ (stageOracles (tcrChallenge m p) C p) (choose adv) =
      simulateQ (stageOracles (hidChallenge m p) C p) adv.choose := by
  refine QueryImpl.simulateQ_simulateQ_eq_of_apply (fun t => ?_) adv.choose
  rcases t with n | a | q
  · simp [chooseImpl, stageOracles]
  · simp [chooseImpl, stageOracles, hidChallenge, tcrChallenge,
      QueryImpl.simulateQ_add_liftM_left]
  · simp [chooseImpl, stageOracles]

/-- SM-TCR of the reduction is the event `winsTcr` of the common experiment. -/
theorem smTcr_toTcr [SampleableType P] [DecidableEq T] [DecidableEq X] [DecidableEq Y] :
    smTcr C m (toTcr m adv) = (fun z => z.2.winsTcr m z.1) <$> game C m adv := by
  simp only [smTcr, toTcr, simulateQ_choose, game, experiment, first, second, Run.winsTcr,
    Run.valid, map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_apply]
  rfl

/-- SM-DSPR of the reduction is the event `winsDspr` of the common experiment. -/
theorem smDspr_toDspr [SampleableType P] [DecidableEq T] [DecidableEq X] (trivial : Bool) :
    smDspr C m trivial (toDspr m adv) =
      (fun z => z.2.winsDspr m z.1 trivial) <$> game C m adv := by
  simp only [smDspr, toDspr, simulateQ_choose, game, experiment, first, second, Run.winsDspr,
    Run.valid, map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_apply]
  refine bind_congr fun p => bind_congr fun z => bind_congr fun out => ?_
  cases h : z.2.1[out.1.1]? <;> simp

end Composites

section Transport

variable [SampleableType X] (C : Collection P T Q Y) (m : Member P T A X Y)
  (adv : OpenPreAdversary P Q A X Y) (p : P)

/-- A challenge of T-openPRE is a challenge of the common experiment, with the digest added to
the record. -/
theorem run_preChallenge (a : A) (s : List (A × X) × List T) :
    (preChallenge m p a).run (withDigests m p s.1, s.2) =
      Prod.map id (fun s : List (A × X) × List T => (withDigests m p s.1, s.2)) <$>
        (hidChallenge m p a).run s := by
  simp [preChallenge, hidChallenge, record, withDigests]

/-- The first stage of T-openPRE is the first stage of the common experiment, with the digests
added to the record. -/
theorem run_preChallenge_stage :
    (simulateQ (stageOracles (preChallenge m p) C p) adv.choose).run ([], []) =ᵈ
      Prod.map id (fun s : List (A × X) × List T => (withDigests m p s.1, s.2)) <$>
        first C m adv p := by
  refine evalDistEq_simulateQ_run_map (stageOracles (preChallenge m p) C p)
    (stageOracles (hidChallenge m p) C p) (fun s => (withDigests m p s.1, s.2))
    (fun t s => ?_) adv.choose ([], [])
  rcases t with n | a | q
  · simp [stageOracles]
  · simpa [stageOracles] using (run_preChallenge m p a s) ▸ EvalDistEq.rfl
  · simp [stageOracles, collectionOracle]

/-- T-openPRE is the event `winsOpen` of the common experiment. -/
theorem openPre_evalDistEq [SampleableType P] [DecidableEq T] [DecidableEq Y] :
    openPre C m adv =ᵈ (fun z => z.2.winsOpen m z.1) <$> game C m adv := by
  simp only [openPre, game, experiment, map_bind, map_pure]
  refine EvalDistEq.bind_right _ fun p => ?_
  refine ((run_preChallenge_stage C m adv p).bind_left _).trans ?_
  simp only [second, forgeWith, openOracles, withDigests, Prod.map, id_eq,
    List.map_map, Function.comp_def, map_eq_bind_pure_comp, bind_assoc, pure_bind]
  refine EvalDistEq.bind_right _ fun z => EvalDistEq.bind_right _ fun out => ?_
  simp only [Run.winsOpen, Run.valid, List.getElem?_map]
  cases z.2.1[out.1.1]? <;> exact EvalDistEq.rfl

end Transport

/-! ## The symmetry of a hidden message -/

section Symmetry

/-- The targets with the message of target `n` replaced by its image under the permutation of
its tweak. -/
def swapAt (n : ℕ) (π : A → Equiv.Perm X) (targets : List (A × X)) : List (A × X) :=
  targets.mapIdx fun i t => if i = n then (t.1, π t.1 t.2) else t

variable (n : ℕ) (π : A → Equiv.Perm X)

/-- The entries of the targets after the replacement. -/
theorem getElem?_swapAt (targets : List (A × X)) (i : ℕ) :
    (swapAt n π targets)[i]? =
      targets[i]?.map fun t => if i = n then (t.1, π t.1 t.2) else t := by
  simp [swapAt]

/-- The replacement after a new target is recorded. -/
theorem swapAt_append_singleton (targets : List (A × X)) (t : A × X) :
    swapAt n π (targets ++ [t]) =
      swapAt n π targets ++ [if targets.length = n then (t.1, π t.1 t.2) else t] := by
  simp [swapAt, List.mapIdx_append]

/-- The replacement keeps the tweaks of the targets. -/
theorem map_swapAt {β : Type} (f : A → β) (targets : List (A × X)) :
    (swapAt n π targets).map (fun t => f t.1) = targets.map fun t => f t.1 := by
  refine List.ext_getElem? fun i => ?_
  simp only [List.getElem?_map, getElem?_swapAt, Option.map_map]
  cases targets[i]? with
  | none => rfl
  | some t => by_cases h : i = n <;> simp [h]

/-- The run with the message of target `n` replaced by its image under the permutation of its
tweak. -/
def Run.swap (r : Run T A X) : Run T A X := { r with targets := swapAt n π r.targets }

variable [SampleableType X] (C : Collection P T Q Y) (m : Member P T A X Y)
  (adv : OpenPreAdversary P Q A X Y) (p : P)

/-- A challenge of the common experiment from the record `s`. -/
theorem run_hidChallenge (a : A) (s : List (A × X) × List T) :
    (hidChallenge m p a).run s =
      (fun x => (m.eval p a x, (s.1 ++ [(a, x)], s.2))) <$> ($ᵗ X : ProbComp X) := by
  simp [hidChallenge, record]

variable {m p π}

/-- A challenge of the common experiment commutes with the replacement, if the permutations
preserve the digests. -/
theorem hidChallenge_swapAt (hπ : ∀ a x, m.eval p a (π a x) = m.eval p a x) (a : A)
    (s : List (A × X) × List T) :
    (hidChallenge m p a).run (swapAt n π s.1, s.2) =ᵈ
      Prod.map id (fun s : List (A × X) × List T => (swapAt n π s.1, s.2)) <$>
        (hidChallenge m p a).run s := by
  rw [run_hidChallenge, run_hidChallenge]
  simp only [Functor.map_map, Prod.map, id_eq, swapAt_append_singleton]
  by_cases h : s.1.length = n
  · have key := (SampleableType.map_uniformSample_evalDistEq_of_bijective
      (π a).bijective).map fun x => (m.eval p a x, (swapAt n π s.1 ++ [(a, x)], s.2))
    simp only [Functor.map_map] at key
    simpa only [h, ite_true, hπ a] using key.symm
  · simp only [h, ite_false]
    exact EvalDistEq.rfl

/-- The first stage of the common experiment is invariant under the replacement, if the
permutations preserve the digests. -/
theorem first_swapAt (hπ : ∀ a x, m.eval p a (π a x) = m.eval p a x) :
    Prod.map id (fun s : List (A × X) × List T => (swapAt n π s.1, s.2)) <$> first C m adv p =ᵈ
      first C m adv p := by
  refine (evalDistEq_simulateQ_run_map (stageOracles (hidChallenge m p) C p)
    (stageOracles (hidChallenge m p) C p) (fun s => (swapAt n π s.1, s.2))
    (fun t s => ?_) adv.choose ([], [])).symm
  rcases t with u | a | q
  · simp [stageOracles]
  · simpa [stageOracles] using hidChallenge_swapAt n hπ a s
  · simp [stageOracles, collectionOracle]

end Symmetry

section Opening

variable {n : ℕ}

/-- Uniform sampling in the second stage leaves the opened indices unchanged. -/
theorem run_openOracles_inl (targets : List (A × X × Y)) (u : unifSpec.Domain) (s : List ℕ) :
    (openOracles targets (Sum.inl u)).run s =
      (fun x => (x, s)) <$> (liftM (unifSpec.query u) : ProbComp _) := by
  simp [openOracles]

/-- An opening query is answered with the message of the target and recorded. -/
theorem run_openOracles_inr (targets : List (A × X × Y)) (i : ℕ) (s : List ℕ) :
    (openOracles targets (Sum.inr i)).run s =
      pure (targets[i]?.map fun t => t.2.1, s ++ [i]) := by
  simp [openOracles, openOracle]

/-- An opened index stays opened. -/
theorem mem_opened {α : Type} (targets : List (A × X × Y))
    (oa : OracleComp (unifSpec + (ℕ →ₒ Option X)) α) (s : List ℕ) (hn : n ∈ s) :
    ∀ z ∈ support ((simulateQ (openOracles targets) oa).run s), n ∈ z.2 := by
  refine simulateQ_run_preservesInv (openOracles targets) (fun s => n ∈ s) (fun t s hs z hz => ?_)
    oa s hn
  rcases t with u | i
  · rw [run_openOracles_inl] at hz
    simp only [support_map, Set.mem_image] at hz
    obtain ⟨y, -, rfl⟩ := hz
    exact hs
  · rw [run_openOracles_inr] at hz
    simp only [support_pure, Set.mem_singleton_iff] at hz
    subst hz
    exact List.mem_append_left _ hs

/-- Two lists of targets with the same messages except at index `n` give the second stage the
same distribution on the runs that do not open `n`. -/
theorem prEvent_openOracles_congr {α : Type} {targets targets' : List (A × X × Y)}
    (h : ∀ i, i ≠ n → (targets[i]?.map fun t => t.2.1) = targets'[i]?.map fun t => t.2.1)
    (oa : OracleComp (unifSpec + (ℕ →ₒ Option X)) α) (s : List ℕ) (E : α × List ℕ → Prop) :
    Pr{let z ← (simulateQ (openOracles targets) oa).run s}[n ∉ z.2 ∧ E z] =
      Pr{let z ← (simulateQ (openOracles targets') oa).run s}[n ∉ z.2 ∧ E z] := by
  induction oa using OracleComp.inductionOn generalizing s with
  | pure a => simp
  | query_bind t k ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
    rcases t with u | i
    · rw [run_openOracles_inl, run_openOracles_inl]
      simp only [bind_map_left]
      exact prEvent_bind_congr _ _ _ _ _ fun x => ih x s
    · rw [run_openOracles_inr, run_openOracles_inr, pure_bind, pure_bind]
      by_cases hi : i = n
      · subst hi
        rw [prEvent_eq_zero_of_forall_mem_support _ _ fun z hz hE =>
            hE.1 (mem_opened _ _ _ (List.mem_append_right s List.mem_cons_self) z hz),
          prEvent_eq_zero_of_forall_mem_support _ _ fun z hz hE =>
            hE.1 (mem_opened _ _ _ (List.mem_append_right s List.mem_cons_self) z hz)]
      · rw [h i hi]
        exact ih _ _

end Opening

section Experiment

variable {m : Member P T A X Y} (adv : OpenPreAdversary P Q A X Y) {p : P} {n : ℕ}
  {π : A → Equiv.Perm X}

/-- The replacement keeps the digests of the targets, if the permutations preserve the
digests. -/
theorem map_digest_swapAt (hπ : ∀ a x, m.eval p a (π a x) = m.eval p a x)
    (targets : List (A × X)) :
    (swapAt n π targets).map (fun t => (t.1, m.eval p t.1 t.2)) =
      targets.map fun t => (t.1, m.eval p t.1 t.2) := by
  refine List.ext_getElem? fun i => ?_
  simp only [List.getElem?_map, getElem?_swapAt, Option.map_map]
  cases targets[i]? with
  | none => rfl
  | some t => by_cases h : i = n <;> simp [h, hπ]

/-- The second stage after a first stage with the message of target `n` replaced has the
distribution of the second stage after the first stage itself, on the runs that do not open
`n`. -/
theorem prEvent_second_swapAt (hπ : ∀ a x, m.eval p a (π a x) = m.eval p a x)
    (z : adv.State × List (A × X) × List T) (E : Run T A X → Prop) :
    Pr{let r ← second m adv p z}[n ∉ r.opened ∧ E (r.swap n π)] =
      Pr{let r ← second m adv p (z.1, swapAt n π z.2.1, z.2.2)}[n ∉ r.opened ∧ E r] := by
  simp only [second, forgeWith, prEvent_map, Run.swap, map_digest_swapAt hπ]
  refine prEvent_openOracles_congr (fun i hi => ?_) _ _
    (fun out : (ℕ × X) × List ℕ => E ⟨swapAt n π z.2.1, z.2.2, out.1.1, out.1.2, out.2⟩)
  simp only [withDigests, List.getElem?_map, getElem?_swapAt, Option.map_map]
  cases z.2.1[i]? with
  | none => rfl
  | some t => simp [hi]

variable [SampleableType X] (C : Collection P T Q Y)

/-- **The symmetry.** If the permutations preserve the digests, replacing the message of target
`n` by its image preserves the probability of every event of the runs that do not open `n`. -/
theorem prEvent_experiment_swap (hπ : ∀ a x, m.eval p a (π a x) = m.eval p a x)
    (E : Run T A X → Prop) :
    Pr{let r ← experiment C m adv p}[n ∉ r.opened ∧ E (r.swap n π)] =
      Pr{let r ← experiment C m adv p}[n ∉ r.opened ∧ E r] := by
  have key := ((first_swapAt n C adv hπ).bind_left (second m adv p)).prEvent_eq
    fun r => n ∉ r.opened ∧ E r
  rw [bind_map_left] at key
  rw [experiment, ← key]
  exact prEvent_bind_congr _ _ _ _ _ fun z => prEvent_second_swapAt adv hπ z E

end Experiment

/-! ## Probabilities as weighted sums -/

section Sums

variable {α κ : Type} (mx : ProbComp α)

/-- An event is the sum, over the values of a function of the output, of the event with that
value. -/
theorem prEvent_eq_tsum_fiber (E : α → Prop) (key : α → κ) :
    Pr{let x ← mx}[E x] = ∑' k, Pr{let x ← mx}[E x ∧ key x = k] := by
  classical
  rw [prEvent_eq_tsum_ite, tsum_congr fun k => prEvent_eq_tsum_ite mx fun x => E x ∧ key x = k,
    tsum_comm]
  refine tsum_congr fun x => ?_
  by_cases h : E x <;> simp [h]

/-- A pointwise inequality between the indicators of six events, with the coefficients of the
proof of L7, gives the inequality between their probabilities. -/
theorem prEvent_account (a b c d e f : α → Prop) [DecidablePred a] [DecidablePred b]
    [DecidablePred c] [DecidablePred d] [DecidablePred e] [DecidablePred f]
    (h : ∀ x, (if a x then 1 else 0) + (if b x then 1 else 0) + 2 * (if c x then 1 else 0) ≤
      (if d x then 1 else 0) + 3 * (if e x then 1 else 0) + 2 * (if f x then 1 else 0)) :
    Pr{let x ← mx}[a x] + Pr{let x ← mx}[b x] + 2 * Pr{let x ← mx}[c x] ≤
      Pr{let x ← mx}[d x] + 3 * Pr{let x ← mx}[e x] + 2 * Pr{let x ← mx}[f x] := by
  rw [prEvent_eq_tsum_ite mx a, prEvent_eq_tsum_ite mx b, prEvent_eq_tsum_ite mx c,
    prEvent_eq_tsum_ite mx d, prEvent_eq_tsum_ite mx e, prEvent_eq_tsum_ite mx f]
  simp only [← ENNReal.tsum_mul_left, ← tsum_add]
  refine tsum_le_tsum fun x => ?_
  have hx := mul_le_mul_right (Nat.cast_le (α := ℝ≥0∞).2 (h x)) Pr{let y ← mx}[y = x]
  push_cast at hx
  refine le_trans (le_of_eq ?_) (hx.trans (le_of_eq ?_)) <;> split_ifs <;> ring

end Sums

/-! ## The case with a second preimage -/

section Cases

variable [DecidableEq T] (m : Member P T A X Y) (p : P) (r : Run T A X)

/-- The run is valid and returns the message of an unopened target that has a second
preimage. -/
def Run.Same : Prop :=
  r.valid m = true ∧ r.index ∉ r.opened ∧
    ∃ a, r.targets[r.index]? = some (a, r.message) ∧ SecondPreimage m p a r.message

/-- The run is valid and returns a second preimage of the message of an unopened target. -/
def Run.Other : Prop :=
  r.valid m = true ∧ r.index ∉ r.opened ∧
    ∃ a x, r.targets[r.index]? = some (a, x) ∧ r.message ≠ x ∧
      m.eval p a r.message = m.eval p a x

variable [DecidableEq X] [DecidableEq Y]

open scoped Classical in
/-- The accounting of the proof on one run. -/
theorem Run.account :
    (if r.winsOpen m p = true then 1 else 0) + (if r.winsDspr m p true = true then 1 else 0) +
        2 * (if r.Other m p then 1 else 0) ≤
      (if r.winsDspr m p false = true then 1 else 0) +
        3 * (if r.winsTcr m p = true then 1 else 0) + 2 * (if r.Same m p then 1 else 0) := by
  unfold Run.winsOpen Run.winsDspr Run.winsTcr Run.Other Run.Same
  cases h : r.targets[r.index]? with
  | none => simp
  | some t =>
    obtain ⟨a, x⟩ := t
    by_cases hv : r.valid m = true <;> by_cases ho : r.index ∈ r.opened <;>
      by_cases he : r.message = x <;> by_cases hs : SecondPreimage m p a x <;>
      by_cases hf : m.eval p a r.message = m.eval p a x <;> simp [hv, ho, he, hs, hf]

end Cases

section Star

variable [DecidableEq X] (m : Member P T A X Y) (p : P)

open scoped Classical in
/-- The permutation of the messages of the tweak `a` that exchanges `v` with a second preimage
of `v`, if there is one. -/
noncomputable def swapPerm (v : X) (a : A) : Equiv.Perm X :=
  if h : SecondPreimage m p a v then Equiv.swap v h.choose else Equiv.refl X

/-- The permutation `swapPerm m p v a` preserves the digests under the tweak `a`. -/
theorem eval_swapPerm (v : X) (a : A) (x : X) :
    m.eval p a (swapPerm m p v a x) = m.eval p a x := by
  unfold swapPerm
  split
  next h =>
    rw [Equiv.swap_apply_def]
    split_ifs with h1 h2
    · rw [h1, h.choose_spec.2]
    · rw [h2, h.choose_spec.2]
    · rfl
  next => rfl

variable [DecidableEq T] [SampleableType X] (C : Collection P T Q Y)
  (adv : OpenPreAdversary P Q A X Y)

/-- **(★)** In the common experiment at `p`, returning the message of an unopened target with a
second preimage is at most as likely as returning a second preimage of an unopened target. -/
theorem prEvent_same_le_other :
    Pr{let r ← experiment C m adv p}[r.Same m p] ≤
      Pr{let r ← experiment C m adv p}[r.Other m p] := by
  rw [prEvent_eq_tsum_fiber _ _ fun r : Run T A X => (r.index, r.message),
    prEvent_eq_tsum_fiber _ (fun r : Run T A X => r.Other m p)
      fun r : Run T A X => (r.index, r.message)]
  refine tsum_le_tsum fun k => ?_
  obtain ⟨n, v⟩ := k
  let E : Run T A X → Prop := fun r => r.valid m = true ∧ r.index = n ∧ r.message = v ∧
    ∃ a x, r.targets[n]? = some (a, x) ∧ x ≠ v ∧ m.eval p a v = m.eval p a x
  calc Pr{let r ← experiment C m adv p}[r.Same m p ∧ (r.index, r.message) = (n, v)]
      ≤ Pr{let r ← experiment C m adv p}[n ∉ r.opened ∧ E (r.swap n (swapPerm m p v))] := by
        refine prEvent_mono_of_support _ _ _ fun r _ h => ?_
        obtain ⟨⟨hv, ho, a, ht, hs⟩, hk⟩ := h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hk
        refine ⟨ho, ?_, rfl, rfl, a, swapPerm m p r.message a r.message, ?_, ?_, ?_⟩
        · simpa [Run.valid, Run.swap, map_swapAt] using hv
        · simp [Run.swap, getElem?_swapAt, ht]
        · simp only [swapPerm, hs, ↓reduceDIte, Equiv.swap_apply_left]
          exact hs.choose_spec.1
        · exact (eval_swapPerm m p r.message a r.message).symm
    _ = Pr{let r ← experiment C m adv p}[n ∉ r.opened ∧ E r] :=
        prEvent_experiment_swap adv C (fun a x => eval_swapPerm m p v a x) E
    _ ≤ Pr{let r ← experiment C m adv p}[r.Other m p ∧ (r.index, r.message) = (n, v)] := by
        refine prEvent_mono_of_support _ _ _ fun r _ h => ?_
        obtain ⟨ho, hv, rfl, rfl, a, x, ht, hne, he⟩ := h
        exact ⟨⟨hv, ho, a, x, ht, fun h => hne h.symm, he⟩, rfl⟩

end Star

/-! ## The bound -/

section Bound

variable [SampleableType P] [SampleableType X] [DecidableEq T] [DecidableEq X]
  (C : Collection P T Q Y) (m : Member P T A X Y) (adv : OpenPreAdversary P Q A X Y)

/-- (★) in the common experiment with its public parameter. -/
theorem prEvent_game_same_le_other :
    Pr{let z ← game C m adv}[z.2.Same m z.1] ≤ Pr{let z ← game C m adv}[z.2.Other m z.1] := by
  simp only [game, ← map_eq_pure_bind]
  rw [prEvent_bind_eq_tsum, prEvent_bind_eq_tsum]
  refine tsum_le_tsum fun p => mul_le_mul_right ?_ _
  rw [prEvent_map, prEvent_map]
  exact prEvent_same_le_other m p C adv

end Bound

/-- **L7.** T-openPRE from SM-DSPR and SM-TCR ([BHK+19], Claim 23). -/
theorem openPreAdvantage_le [SampleableType P] [SampleableType X] [DecidableEq T] [DecidableEq X]
    [DecidableEq Y] (C : Collection P T Q Y) (m : Member P T A X Y)
    (adv : OpenPreAdversary P Q A X Y) :
    openPreAdvantage C m adv ≤
      dsprAdvantage C m (toDspr m adv) + 3 * tcrAdvantage C m (toTcr m adv) := by
  classical
  have hO : openPreAdvantage C m adv = Pr{let z ← game C m adv}[z.2.winsOpen m z.1 = true] := by
    rw [openPreAdvantage, (openPre_evalDistEq C m adv).prEvent_eq, prEvent_map]
  have hC : tcrAdvantage C m (toTcr m adv) =
      Pr{let z ← game C m adv}[z.2.winsTcr m z.1 = true] := by
    rw [tcrAdvantage, smTcr_toTcr, prEvent_map]
  have hD : ∀ trivial, Pr{let win ← smDspr C m trivial (toDspr m adv)}[win = true] =
      Pr{let z ← game C m adv}[z.2.winsDspr m z.1 trivial = true] := fun trivial => by
    rw [smDspr_toDspr, prEvent_map]
  have main := prEvent_account (game C m adv) (fun z => z.2.winsOpen m z.1 = true)
    (fun z => z.2.winsDspr m z.1 true = true) (fun z => z.2.Other m z.1)
    (fun z => z.2.winsDspr m z.1 false = true) (fun z => z.2.winsTcr m z.1 = true)
    (fun z => z.2.Same m z.1) fun z => z.2.account m z.1
  have star := prEvent_game_same_le_other C m adv
  rw [dsprAdvantage, hO, hC, hD, hD]
  have h := (ENNReal.add_le_add_iff_right
    (ENNReal.mul_ne_top ENNReal.ofNat_ne_top (prEvent_ne_top _))).1
    (main.trans (add_le_add_right (mul_le_mul_right star 2) _))
  exact (ENNReal.le_sub_of_add_le_right (prEvent_ne_top _) h).trans add_tsub_le_tsub_add

end BonsaiProof.Generic.OpenPreFromDspr
