import BonsaiProof.Compression.StcrInv
import BonsaiProof.StandardModel.WotsTargetCounts

/-!
# The first stage of the S-TCR(Prop) adversary of T8 asks G nowhere

The first stage of `stcrRed (redWots …)` asks the collection oracle at F, H and T only: the
first stage of `redWots` hashes with the family `Wots.hq` (H and T as collection queries) and
the cells `Wots.peekCells` (F at the FORS leaves), and the chains of `stcrRed` walk through F.
So the table after the first stage of the twin of S-TCR(Prop) holds first blocks of G only at
the targets (`StcrInv.lean`). It also makes at most `q_G` challenges.

- `NotGQ`, `SigNoG`, `NQ`, `hqN`, `peekN`, `noG_body`: the passes of the first stage of
  `redWots` ask no collection query of G (in the monad `NQ` of such computations, as `KQ` of
  `WotsTargetCounts.lean`).
- `NoCollG`, `noCollG_choose`, `noCollG_stcrPick₀`: **the first stage of the S-TCR(Prop)
  adversary asks no collection query of G.**
- `isQueryBoundP_stcrPick₀`: **it makes at most `q_G` challenges.**
-/

open OracleSpec OracleComp ENNReal

namespace BonsaiProof.Compression

open BonsaiSpec BonsaiSpec.Scheme BonsaiSpec.Security BonsaiSpec.Security.Notions
  BonsaiProof.Scheme BonsaiProof.Generic BonsaiProof.Generic.Wots BonsaiProof.StandardModel
  BonsaiProof.StandardModel.Collection BonsaiProof.StandardModel.Wots

/-! ## The passes ask no collection query of G -/

/-- A collection query that is not one of G. -/
def NotGQ : Notions.Query → Prop
  | .G _ _ _ => False
  | _ => True

/-- A query of the first stage of `redWots` that is a signing query or a collection query that is
not one of G. -/
def SigNoG : (Position × Node) ⊕ Notions.Query → Prop
  | .inl _ => True
  | .inr q => NotGQ q

/-- The computations of the first stage of `redWots` that ask no collection query of G. -/
def NQ (α : Type) : Type := {x : OracleComp SigSpec α // AllQueriesSatisfy x SigNoG}

instance : Monad NQ where
  pure a := ⟨pure a, allQueriesSatisfy_pure _ _⟩
  bind x f := ⟨x.1 >>= fun a => (f a).1, allQueriesSatisfy_bind x.2 fun a => (f a).2⟩

instance : LawfulMonad NQ := LawfulMonad.mk' _
  (id_map := fun x => Subtype.ext (bind_pure x.1))
  (pure_bind := fun a f => Subtype.ext (pure_bind a fun a => (f a).1))
  (bind_assoc := fun x f g => Subtype.ext (bind_assoc x.1 (fun a => (f a).1) fun b => (g b).1))

/-- The computation. -/
def NQ.val : NQ →ᵐ OracleComp SigSpec where
  toFun _ x := x.1
  toFun_pure' _ := rfl
  toFun_bind' _ _ := rfl

/-- A collection query that is not one of G. -/
def collN (q : Notions.Query) (hq : NotGQ q) : NQ Node :=
  ⟨collQ q, (allQueriesSatisfy_query_iff (spec := SigSpec) (Sum.inr q) SigNoG).2 hq⟩

/-- A signing query. -/
def signN (p : Position) (V : Node) : NQ Ans :=
  ⟨signQ p V, (allQueriesSatisfy_query_iff (spec := SigSpec) (Sum.inl (p, V)) SigNoG).2 trivial⟩

/-- The hash family of the first stage, in `NQ`. -/
def hqN (H : Hashes Id) (sib : Address → Vector UInt8 64) : Hashes NQ where
  query
    | .blake2s person input =>
      match readH person input with
      | some x => collN (.H x.1 x.2.1 x.2.2) trivial
      | none => pure zeroNode
    | .blake2b person input =>
      match readT person input with
      | some x => Plant.extend <$> collN (.T x.1 x.2) trivial
      | none => pure (Plant.extend zeroNode)
    | .blake2bKey40 _ _ _ => pure (Plant.extend zeroNode)
    | .blake2bKey20 key person input => pure (Plant.localK20 H sib key person input)

/-- The cells of pass `n`, in `NQ`. -/
def peekN (sec : Address → Node) (n : ℕ) : Cells NQ where
  chainValue p i _ :=
    if p.layer.val + 1 = n ∧ Counts.InHypertree p then (fun a => endOf a i) <$> signN p zeroNode
    else pure zeroNode
  forsSecret p x := pure (sec (p.forsSecret x))
  forsLeaf p x := collN (.F (p.forsNode 0 x) (sec (p.forsSecret x))) trivial

theorem hqN_val (H : Hashes Id) (sib : Address → Vector UInt8 64) :
    (hqN H sib).map NQ.val = hq H sib := by
  simp only [Hashes.map, hqN, hq]
  refine congrArg Hashes.mk (funext fun point => ?_)
  cases point with
  | blake2s person input => dsimp only; cases readH person input <;> rfl
  | blake2b person input => dsimp only; cases readT person input <;> rfl
  | _ => rfl

theorem peekN_val (sec : Address → Node) (n : ℕ) : (peekN sec n).map NQ.val = peekCells sec n := by
  simp only [Cells.map, peekN, peekCells]
  congr 1
  funext p i t
  by_cases h : p.layer.val + 1 = n ∧ Counts.InHypertree p
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h), ite_eq_left_of_eq_true _ _ (eq_true h)]
    rfl
  · rw [ite_eq_right_of_eq_false _ _ (eq_false h), ite_eq_right_of_eq_false _ _ (eq_false h)]
    rfl

theorem noG_signedNode (H : Hashes Id) (sec : Address → Node) (sib : Address → Vector UInt8 64)
    (n : ℕ) (k : Seeds) (p : Position) :
    AllQueriesSatisfy (Cells.signedNode (hq H sib) (peekCells sec n) k p) SigNoG := by
  rw [← hqN_val, ← peekN_val, ← map_cells_signedNode]
  exact (Cells.signedNode (hqN H sib) (peekN sec n) k p).2

theorem noG_passStep (H : Hashes Id) (mode : Mode) (sec : Address → Node)
    (sib : Address → Vector UInt8 64) (n : ℕ) (p : Position) :
    AllQueriesSatisfy (passStep H mode sec sib n p) SigNoG := by
  unfold passStep
  split
  · refine allQueriesSatisfy_bind (noG_signedNode H sec sib n _ p) fun V => ?_
    exact allQueriesSatisfy_bind (signN p V).2 fun _ => allQueriesSatisfy_pure _ _
  · exact allQueriesSatisfy_pure _ _

theorem noG_forM (H : Hashes Id) (mode : Mode) (sec : Address → Node)
    (sib : Address → Vector UInt8 64) (n : ℕ) :
    ∀ l : List Position, AllQueriesSatisfy (l.forM (passStep H mode sec sib n)) SigNoG
  | [] => allQueriesSatisfy_pure _ _
  | p :: l => by
    change AllQueriesSatisfy (passStep H mode sec sib n p >>= fun _ =>
      l.forM (passStep H mode sec sib n)) SigNoG
    exact allQueriesSatisfy_bind (noG_passStep H mode sec sib n p)
      fun _ => noG_forM H mode sec sib n l

/-- **The passes of the first stage of `redWots` ask no collection query of G.** -/
theorem noG_body (H : Hashes Id) (mode : Mode) (sec : Address → Node)
    (sib : Address → Vector UInt8 64) : AllQueriesSatisfy (body H mode sec sib) SigNoG := by
  unfold body
  exact allQueriesSatisfy_bind (noG_forM H mode sec sib 0 keys) fun _ =>
    allQueriesSatisfy_bind (noG_forM H mode sec sib 1 keys) fun _ => noG_forM H mode sec sib 2 keys


/-! ## The first stage of `redWots` and of the S-TCR(Prop) adversary -/

section AllQ

variable {ι ι' : Type} {spec : OracleSpec ι} {spec' : OracleSpec ι'}

/-- A handler under a state that answers each query with `P` by queries with `P'`. -/
theorem allQ_run_of_step' {σ α : Type} (impl : QueryImpl spec (StateT σ (OracleComp spec')))
    (P : ι → Prop) (P' : ι' → Prop) (h : ∀ t s, P t → AllQueriesSatisfy ((impl t).run s) P')
    (oa : OracleComp spec α) (ho : AllQueriesSatisfy oa P) :
    ∀ s, AllQueriesSatisfy ((simulateQ impl oa).run s) P' := by
  induction oa using OracleComp.inductionOn with
  | pure x => exact fun _ => allQueriesSatisfy_pure _ _
  | query_bind t k ih =>
    intro s
    rw [allQueriesSatisfy_query_bind_iff] at ho
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
    exact allQueriesSatisfy_bind (h t s ho.1) fun z => ih z.1 (ho.2 z.1) z.2

/-- A computation lifted into the right summand keeps a predicate of its queries. -/
theorem allQ_liftM_right {α : Type} (P : ι' → Prop) (oa : OracleComp spec' α)
    (h : AllQueriesSatisfy oa P) :
    AllQueriesSatisfy (liftM oa : OracleComp (spec + spec') α) fun t =>
      match t with
      | .inl _ => True
      | .inr t => P t := by
  induction oa using OracleComp.inductionOn with
  | pure a => exact allQueriesSatisfy_pure _ _
  | query_bind t k ih =>
    rw [allQueriesSatisfy_query_bind_iff] at h
    rw [liftM_bind]
    refine allQueriesSatisfy_bind ?_ fun u => ih u (h.2 u)
    change AllQueriesSatisfy (liftM ((spec + spec').query (.inr t))) _
    exact (allQueriesSatisfy_query_iff _ _).2 h.1

/-- A computation lifted into the right summand asks no query of the left summand but those of
its uniform samples. -/
theorem allQ_liftM_left {α : Type} (oa : OracleComp spec α) :
    AllQueriesSatisfy (liftM oa : OracleComp (spec + spec') α) fun t =>
      match t with
      | .inl _ => True
      | .inr _ => False := by
  induction oa using OracleComp.inductionOn with
  | pure a => exact allQueriesSatisfy_pure _ _
  | query_bind t k ih =>
    rw [liftM_bind]
    refine allQueriesSatisfy_bind ?_ ih
    change AllQueriesSatisfy (liftM ((spec + spec').query (.inl t))) _
    exact (allQueriesSatisfy_query_iff _ _).2 trivial

end AllQ

/-- A query of the first stage of `redWots` that is no collection query of G. -/
def ChooseNoG : (unifSpec + SigSpec).Domain → Prop
  | .inl _ => True
  | .inr t => SigNoG t

/-- The memo of the first stage of `redWots` keeps the property. -/
theorem noG_memoImpl {α : Type} (oa : OracleComp SigSpec α) (ho : AllQueriesSatisfy oa SigNoG) :
    ∀ m, AllQueriesSatisfy ((simulateQ memoImpl oa).run m) SigNoG := by
  refine allQ_run_of_step' memoImpl SigNoG SigNoG (fun t m ht => ?_) oa ho
  rcases t with q | q
  · change AllQueriesSatisfy (match m q.1 with
      | some a => pure (a, m)
      | none => (fun a => (a, Function.update m q.1 (some a))) <$> signQ q.1 q.2) SigNoG
    split
    · exact allQueriesSatisfy_pure _ _
    · exact (allQueriesSatisfy_map_iff _ _ _).2 ((allQueriesSatisfy_query_iff _ _).2 trivial)
  · change AllQueriesSatisfy ((fun y => (y, m)) <$> collQ q) SigNoG
    exact (allQueriesSatisfy_map_iff _ _ _).2 ((allQueriesSatisfy_query_iff _ _).2 ht)

/-- A computation of the shape of the first stage of `redWots`: two uniform tables, then a
computation of the signing oracle that asks no collection query of G. -/
theorem noG_of_eq {T₁ T₂ : Type} [SampleableType T₁] [SampleableType T₂]
    (oa : OracleComp (unifSpec + SigSpec) (T₁ × T₂ × Memo))
    (g : T₁ → T₂ → OracleComp SigSpec (PUnit × Memo))
    (e : oa = ((liftM ($ᵗ T₁ : ProbComp _) : OracleComp (unifSpec + SigSpec) _) >>= fun a =>
      (liftM ($ᵗ T₂ : ProbComp _) : OracleComp (unifSpec + SigSpec) _) >>= fun b =>
        (liftM (g a b) : OracleComp (unifSpec + SigSpec) (PUnit × Memo)) >>= fun r =>
          pure (a, b, r.2)))
    (hg : ∀ a b, AllQueriesSatisfy (g a b) SigNoG) : AllQueriesSatisfy oa ChooseNoG := by
  subst e
  have hu : ∀ {T : Type} [SampleableType T],
      AllQueriesSatisfy (liftM ($ᵗ T : ProbComp T) : OracleComp (unifSpec + SigSpec) T)
        ChooseNoG := fun {T} _ =>
    (allQ_liftM_left (spec' := SigSpec) _).mono fun t ht => by
      rcases t with t | t
      · trivial
      · exact ht.elim
  refine allQueriesSatisfy_bind hu fun a => allQueriesSatisfy_bind hu fun b =>
    allQueriesSatisfy_bind ?_ fun _ => allQueriesSatisfy_pure _ _
  exact (allQ_liftM_right (spec := unifSpec) SigNoG _ (hg a b)).mono fun t ht => by
    rcases t with t | t
    · trivial
    · exact ht

attribute [local irreducible] Wots.choose

/-- **The first stage of `redWots` asks no collection query of G.** -/
theorem noG_choose (H : Hashes Id) (mode : Mode) :
    AllQueriesSatisfy (Wots.choose H mode) ChooseNoG :=
  noG_of_eq (Wots.choose H mode) _ (Counts.choose_eq H mode) fun sec sib =>
    noG_memoImpl _ (noG_body H mode sec sib) _

/-- A query of the first stage of S-TCR(Prop) that is no collection query of G. -/
def NoCollG : stcrStage.Domain → Prop
  | .inr (.inr q) => NotGQ q
  | _ => True

/-- A walk through the collection oracle asks F only. -/
theorem noCollG_walk (i : Position) (c : Fin (wots hash₀).len) (x : Node) (a n : ℕ) :
    AllQueriesSatisfy ((wots hash₀).walk (chal := Position × Node →ₒ Option (Node × UInt32))
      i c x a n) NoCollG := by
  induction n generalizing x a with
  | zero => exact allQueriesSatisfy_pure _ _
  | succ n ih =>
    change AllQueriesSatisfy (collQuery (Notions.Query.F (i.chainStep c a) x) >>= fun y =>
      (wots hash₀).walk (chal := Position × Node →ₒ Option (Node × UInt32)) i c y (a + 1) n) _
    exact allQueriesSatisfy_bind ((allQueriesSatisfy_query_iff _ _).2 trivial)
      fun y => ih y (a + 1)

/-- A uniform sample of a first stage asks no collection query. -/
theorem noCollG_unif {α : Type} (oa : ProbComp α) :
    AllQueriesSatisfy (liftM oa : OracleComp stcrStage α) NoCollG := by
  induction oa using OracleComp.inductionOn with
  | pure a => exact allQueriesSatisfy_pure _ _
  | query_bind n k ih =>
    rw [liftM_bind]
    refine allQueriesSatisfy_bind ?_ ih
    change AllQueriesSatisfy (liftM (stcrStage.query (.inl n))) _
    exact (allQueriesSatisfy_query_iff _ _).2 trivial

/-- A chain of `stcrRed` asks F only. -/
theorem noCollG_chainColl (i : Position) (c : Fin (wots hash₀).len) (b : ℕ) :
    AllQueriesSatisfy (chainColl (chal := Position × Node →ₒ Option (Node × UInt32)) (wots hash₀)
      i c b) NoCollG := by
  unfold chainColl
  exact allQueriesSatisfy_bind (noCollG_unif _) fun u =>
    allQueriesSatisfy_bind (noCollG_walk i c _ _ _) fun σ =>
      allQueriesSatisfy_bind (noCollG_walk i c _ _ _) fun e => allQueriesSatisfy_pure _ _

/-- The answer of `stcrRed` to a signing query asks no collection query of G. -/
theorem noCollG_stcrSign (i : Position) (V : Node) :
    AllQueriesSatisfy ((wotsC hash₀).stcrSign i V) NoCollG := by
  unfold WotsC.stcrSign
  refine allQueriesSatisfy_bind ((allQueriesSatisfy_query_iff _ _).2 trivial) fun r => ?_
  split
  · exact allQueriesSatisfy_pure _ _
  · exact allQueriesSatisfy_bind (allQ_ofFnM _ _ fun c => noCollG_chainColl i c _) fun _ =>
      allQueriesSatisfy_pure _ _

/-- The first stage of the S-TCR(Prop) adversary as the run of its handler. -/
theorem stcrPick₀_eq (mode : Mode) :
    stcrPick₀ mode = (simulateQ ((wotsC hash₀).redImpl (wotsC hash₀).stcrSign)
      (Wots.choose hash₀ mode)).run ([], []) := by
  unfold stcrPick₀
  rfl

/-- **The first stage of the S-TCR(Prop) adversary asks no collection query of G.** -/
theorem noCollG_stcrPick₀ (mode : Mode) : AllQueriesSatisfy (stcrPick₀ mode) NoCollG := by
  rw [stcrPick₀_eq]
  refine allQ_run_of_step' _ ChooseNoG NoCollG (fun t s ht => ?_) _ (noG_choose hash₀ mode) _
  rcases t with n | q | q
  · simpa [WotsC.redImpl] using
      ((allQueriesSatisfy_query_iff (spec := stcrStage) (.inl n) NoCollG).2 trivial)
  · change AllQueriesSatisfy ((liftM ((wotsC hash₀).stcrSign q.1 q.2) >>= fun answer =>
      (modify fun s : (wotsC hash₀).RedState => (s.1 ++ [(q.1, q.2, answer)], s.2)) >>= fun _ =>
        (pure answer : StateT (wotsC hash₀).RedState (OracleComp stcrStage) _)).run s) NoCollG
    simp only [StateT.run_bind, StateT.run_monadLift, bind_assoc, pure_bind, StateT.run_modify,
      StateT.run_pure]
    exact allQueriesSatisfy_bind (noCollG_stcrSign q.1 q.2) fun _ => allQueriesSatisfy_pure _ _
  · change AllQueriesSatisfy (((modify fun s : (wotsC hash₀).RedState =>
      (s.1, s.2 ++ [(wots hash₀).coll.tweak q])) >>= fun _ =>
        (liftM (collQuery (chal := Position × Node →ₒ Option (Node × UInt32)) (X := Node) q) :
          StateT (wotsC hash₀).RedState (OracleComp stcrStage) _)).run s) NoCollG
    simp only [StateT.run_bind, StateT.run_monadLift, StateT.run_modify, pure_bind]
    exact allQueriesSatisfy_bind ((allQueriesSatisfy_query_iff (spec := stcrStage) (.inr (.inr q))
      NoCollG).2 ht) fun _ => allQueriesSatisfy_pure _ _

/-- **The first stage of the S-TCR(Prop) adversary makes at most `q_G` challenges.** -/
theorem isQueryBoundP_stcrPick₀ (mode : Mode) :
    IsQueryBoundP (stcrPick₀ mode)
      (IsChal (α := ℕ) (ι := Position × Node) (κ := Notions.Query))
      (TargetCounts.qG TargetCounts.bonsai) := by
  rw [stcrPick₀_eq]
  have h := (wotsC hash₀).isQueryBoundP_redChoose (wotsC hash₀).stcrSign 1
    (wotsC hash₀).isQueryBoundP_stcrSign (redWots hash₀ mode ⟨fun _ => pure (#[], #[])⟩) _
    (Counts.isQueryBoundP_redWots hash₀ mode ⟨fun _ => pure (#[], #[])⟩)
  rw [Nat.mul_one] at h
  exact h

end BonsaiProof.Compression
