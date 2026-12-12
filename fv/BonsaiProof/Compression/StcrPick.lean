import BonsaiProof.Compression.HopUdWots
import BonsaiProof.Compression.TcrGame

/-!
# The first stage of the S-TCR(Prop) adversary of T8

The first stage of `stcrRed (redWots H mode A)` does not depend on the hash family nor on the
adversary, as for the other adversaries of T8 (`udRed_pick`, `tcrRed_choose`).

- `stcrStage`: the oracles of a first stage of S-TCR(Prop) at Bonsai.
- `chainColl_congr₅₃`, `chainColl_congr`: a chain of uniform secrets through the collection oracle does not depend on
  the hash family.
- `stcrRed_choose_congr`, `stcrPick₀`, `stcrRed_choose`: **the first stage of `stcrRed (redWots …)` is the same for every
  hash family and every adversary.**
- `searchFrom_select`, `smallestCounter_select`, `searchFrom_pure`: the counter search of the
  specification over pure attempts is `smallest` with the payload of the found counter.
- `StcrRec`, `gSearchX`, `stageG`, `simulateQ_evalAt_stageG`: **the oracles of the first stage
  with honest hash queries**: a challenge is the counter search of the signer through honest
  evaluations of G; under a table they are the oracles of S-TCR(Prop) for G at the hash family of
  the table.
-/

open OracleSpec OracleComp ENNReal

namespace BonsaiProof.Compression

open BonsaiSpec BonsaiSpec.Scheme BonsaiSpec.Security BonsaiSpec.Security.Notions
  BonsaiProof.Scheme BonsaiProof.Generic BonsaiProof.Generic.Wots BonsaiProof.StandardModel
  BonsaiProof.StandardModel.Collection BonsaiProof.StandardModel.Wots

/-- The oracles of a first stage of S-TCR(Prop) at Bonsai: uniform sampling, the challenge
oracle on a position and a node, and the collection oracle. -/
abbrev stcrStage :=
  unifSpec + ((Position × Node →ₒ Option (Node × UInt32)) + (Notions.Query →ₒ Node))

section Generic

variable {ι : Type} {chal : OracleSpec ι} (H H' : Hashes Id)

/-- A chain from a uniform secret through the collection oracle does not depend on the hash
family. -/
theorem chainColl_congr₅₃ (i : Position) (c : Fin 53) (b : ℕ) :
    chainColl (chal := chal) (wots H') i c b = chainColl (chal := chal) (wots H) i c b := by
  unfold chainColl
  simp only [walk_congr H H']
  rfl

/-- `chainColl_congr₅₃` at the chains of `wots H'`, the form in which they occur in `stcrRed`. -/
theorem chainColl_congr (i : Position) (c : Fin (wots H').len) (b : ℕ) :
    chainColl (chal := chal) (wots H') i c b = chainColl (chal := chal) (wots H) i c b :=
  chainColl_congr₅₃ H H' i c b

end Generic

/-- The first stage of the S-TCR(Prop) adversary of T8, for a fixed hash family. -/
noncomputable def stcrPick₀ (mode : Mode) :
    OracleComp stcrStage (Wots.State × (wotsC hash₀).RedState) :=
  ((wotsC hash₀).stcrRed (redWots hash₀ mode ⟨fun _ => pure (#[], #[])⟩)).choose

/-- The first stage of `stcrRed` reads the first stage of the adversary and not the hash
family. -/
theorem stcrRed_choose_congr (H : Hashes Id) (ch : OracleComp (unifSpec + SigSpec) Wots.State)
    (f : List (wotsC H).Entry → Wots.State → Node → ProbComp (ℕ × Node × UInt32 × Vector Node 53))
    (f₀ : List (wotsC hash₀).Entry → Wots.State → Node →
      ProbComp (ℕ × Node × UInt32 × Vector Node 53)) :
    ((wotsC H).stcrRed ⟨Wots.State, ch, f⟩).choose =
      ((wotsC hash₀).stcrRed ⟨Wots.State, ch, f₀⟩).choose := by
  unfold WotsC.stcrRed WotsC.redChoose
  simp only [chainColl_congr hash₀ H]
  refine congrArg (fun impl : QueryImpl (wotsC hash₀).spec
      (StateT (wotsC hash₀).RedState (OracleComp (stageSpec
        (Position × Node →ₒ Option (Node × UInt32)) Notions.Query Node))) =>
    (simulateQ impl ch).run ([], [])) ?_
  ext t : 1
  rcases t with n | q | q <;> rfl

/-- **The first stage of the S-TCR(Prop) adversary of T8 is the same for every hash family and
every adversary.** -/
theorem stcrRed_choose (H : Hashes Id) (mode : Mode) (A : StandardModel.Adversary) :
    ((wotsC H).stcrRed (redWots H mode A)).choose = stcrPick₀ mode := by
  refine (stcrRed_choose_congr H (Wots.choose H mode) (Wots.forge H mode A)
    (Wots.forge hash₀ mode ⟨fun _ => pure (#[], #[])⟩)).trans ?_
  have e2 : ∀ ch ch' : OracleComp (unifSpec + SigSpec) Wots.State, ch = ch' →
      ((wotsC hash₀).stcrRed ⟨Wots.State, ch,
        Wots.forge hash₀ mode ⟨fun _ => pure (#[], #[])⟩⟩).choose =
      ((wotsC hash₀).stcrRed ⟨Wots.State, ch',
        Wots.forge hash₀ mode ⟨fun _ => pure (#[], #[])⟩⟩).choose := by
    rintro ch _ rfl
    rfl
  exact e2 _ _ (wotsChoose_congr hash₀ H mode)

/- The first stage is not unfolded outside its lemmas. -/
attribute [irreducible] stcrPick₀

/-! ## The counter search over pure attempts -/

section Search

variable {β : Type}

/-- The search from a counter over attempts that accept by a predicate and return a payload of
the counter is the search with the unit payload, with the payload of the found counter. -/
theorem searchFrom_select (accept : UInt32 → Bool) (f : UInt32 → β) (fuel : ℕ) (c : UInt32) :
    (searchFrom (m := Id) (fun c => pure (if accept c then some (f c) else none)) fuel c).run =
      (searchFrom (m := Id) (fun c => pure (if accept c then some () else none)) fuel c).run.map
        fun z => (z.1, f z.1) := by
  induction fuel generalizing c with
  | zero => rfl
  | succ fuel ih =>
    rw [searchFrom, searchFrom]
    by_cases hc : accept c = true
    · simp [hc]
    · simp only [hc, Bool.false_eq_true, ↓reduceIte]
      exact ih (c + 1)

/-- **The counter search of the specification with a payload is `smallest`.** -/
theorem smallestCounter_select (accept : UInt32 → Bool) (f : UInt32 → β) :
    (smallestCounter (m := Id) fun c => pure (if accept c then some (f c) else none)).run =
      (smallest accept).map fun c => (c, f c) := by
  rw [smallestCounter, searchFrom_select, smallest, smallestCounter, Option.map_map]
  rfl

/-- The search over pure attempts in `ProbComp` is the pure search in `Id`. -/
theorem searchFrom_pure (attempt : UInt32 → Option β) (fuel : ℕ) (c : UInt32) :
    (searchFrom (m := ProbComp) (fun c => pure (attempt c)) fuel c) =
      pure (searchFrom (m := Id) (fun c => pure (attempt c)) fuel c).run := by
  induction fuel generalizing c with
  | zero => rfl
  | succ fuel ih =>
    rw [searchFrom, searchFrom, pure_bind]
    cases attempt c with
    | some r => rfl
    | none => exact ih (c + 1)

end Search

/-! ## The oracles of the first stage with honest hash queries -/

/-- The record of a first stage of S-TCR(Prop): the targets with their counters and the tweaks
of the collection queries. -/
abbrev StcrRec := List (Position × Node × Option UInt32) × List Tweak

/-- The counter search of the signer at the position `p` and the node `V`, through honest
evaluations of G: the smallest counter whose digest qualifies, with the digest. -/
def gSearchX (S : Node) (p : Position) (V : Node) : OracleComp xSpec (Option (UInt32 × Node)) :=
  smallestCounter fun c => do
    let y ← hashesX.G S p.digitHash V c
    pure (if qualifies y then some y else none)

/-- **The oracles of the first stage of S-TCR(Prop) for G**, with honest hash queries. -/
def stageG (S : Node) : QueryImpl stcrStage (StateT StcrRec (OracleComp xSpec)) :=
  ⟨fun t => match t with
    | .inl n => StateT.mk fun r => (fun u => (u, r)) <$> liftM (xSpec.query (.inl n))
    | .inr (.inl q) => StateT.mk fun r =>
        (fun f : Option (UInt32 × Node) =>
          (f.map (fun z => (z.2, z.1)), (r.1 ++ [(q.1, q.2, f.map Prod.fst)], r.2))) <$>
          gSearchX S q.1 q.2
    | .inr (.inr q) => StateT.mk fun r =>
        (fun y : Node => (y, (r.1, r.2 ++ [q.tweak]))) <$> evalX S q⟩

/-- Under a table, the counter search of the signer is the search of S-TCR(Prop). -/
theorem simulateQ_evalAt_gSearchX (g : Table) (S : Node) (p : Position) (V : Node) :
    simulateQ (evalAt g) (gSearchX S p V) =
      pure ((smallest fun c => qualifies ((memberG (hashesAt g)).eval S p (V, c))).map
        fun c => (c, (memberG (hashesAt g)).eval S p (V, c))) := by
  have hG : ∀ c, simulateQ (evalAt g) (hashesX.G S p.digitHash V c) =
      pure ((memberG (hashesAt g)).eval S p (V, c)) := fun c =>
    (map_G (simulateQ' (evalAt g)) hashesX S p.digitHash V c).trans (by rw [map_hashesX]; rfl)
  have e := map_smallestCounter (simulateQ' (evalAt g)) fun c => do
    let y ← hashesX.G S p.digitHash V c
    pure (if qualifies y then some y else none)
  change simulateQ (evalAt g) (gSearchX S p V) = _ at e
  rw [e]
  have ha : (fun c => simulateQ' (evalAt g) (do
      let y ← hashesX.G S p.digitHash V c
      pure (if qualifies y then some y else none) : OracleComp xSpec (Option Node))) =
      fun c => pure (if qualifies ((memberG (hashesAt g)).eval S p (V, c)) then
        some ((memberG (hashesAt g)).eval S p (V, c)) else none) := by
    funext c
    change simulateQ (evalAt g) (hashesX.G S p.digitHash V c >>= _) = _
    rw [simulateQ_bind, hG, pure_bind, simulateQ_pure]
  rw [ha, smallestCounter, searchFrom_pure, ← smallestCounter, smallestCounter_select]

/-- **Under a table, the oracles of the first stage are those of S-TCR(Prop)** for G at the hash
family of the table. -/
theorem simulateQ_evalAt_stageG (g : Table) (S : Node) {α : Type} (oa : OracleComp stcrStage α)
    (r : StcrRec) :
    simulateQ (evalAt g) ((simulateQ (stageG S) oa).run r) =
      (simulateQ (stageOracles (sTcrChallenge (memberG (hashesAt g)) qualifies smallest S)
        (collection (hashesAt g)) S) oa).run r := by
  have h := simulateQ_natural (stageG S) (evalS g StcrRec) oa
  have e : (⟨fun t => evalS g StcrRec (stageG S t)⟩ :
      QueryImpl stcrStage (StateT StcrRec ProbComp)) =
      stageOracles (sTcrChallenge (memberG (hashesAt g)) qualifies smallest S)
        (collection (hashesAt g)) S := by
    ext t : 1
    apply StateT.ext
    intro r
    change simulateQ (evalAt g) ((stageG S t).run r) = _
    rcases t with n | q | q
    · change simulateQ (evalAt g) ((fun u => (u, r)) <$> liftM (xSpec.query (.inl n))) = _
      simp [stageOracles, evalAt_eq, unifFwdAnswerImpl]
    · change simulateQ (evalAt g) ((fun f : Option (UInt32 × Node) =>
          (f.map (fun z => (z.2, z.1)), (r.1 ++ [(q.1, q.2, f.map Prod.fst)], r.2))) <$>
          gSearchX S q.1 q.2) = _
      rw [simulateQ_map, simulateQ_evalAt_gSearchX]
      simp only [map_pure, Option.map_map]
      simp [stageOracles, sTcrChallenge, record, Function.comp_def]
    · change simulateQ (evalAt g) ((fun y : Node => (y, (r.1, r.2 ++ [q.tweak]))) <$>
        evalX S q) = _
      rw [simulateQ_map, simulateQ_evalAt_evalX]
      simp [stageOracles, collectionOracle, collection]
  rw [e] at h
  exact congrArg (fun x : StateT StcrRec ProbComp α => x.run r) h

end BonsaiProof.Compression
