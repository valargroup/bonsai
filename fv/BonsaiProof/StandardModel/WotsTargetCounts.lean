import BonsaiProof.StandardModel.WotsReduction
import BonsaiProof.StandardModel.WotsCTerm
import BonsaiProof.Generic.TargetCounts
import BonsaiProof.Generic.WotsQueryBounds

/-!
# T6: the numbers of targets of the WOTS+C term

The first stage of `redWots` makes at most `q_G = 2^32 + 2^24 + 2^16` signing queries on every path
(`isQueryBoundP_redWots`), one per one-time key of the hypertree, in both key modes. Through the
reductions of L8 and T2 (`BonsaiProof/Generic/WotsQueryBounds.lean`) the targets of the adversaries
of the WOTS+C term of T6 are at most the counts of Table 2 at Bonsai's parameters:

| adversary | notion | targets | count |
| --- | --- | --- | --- |
| `redWots` | the game of WOTS+C | `length_signed_wots_run` | `q_G` |
| `(wotsC H).stcrRed` | S-TCR(Prop) of the digit hash | `length_targets_stcr_run` | `q_G` |
| `(wotsC H).wotsRed` | the game of WOTS-TW | `length_signed_wotsTw_run` | `q_G` |
| `(wots H).udRed k` | SM-UD of F | `length_targets_ud_run` | `q_2 = 53 · q_G` |
| `(wots H).tcrRed` | SM-TCR of F | `length_targets_tcr_run` | `q_3 = 53 · 7 · q_G` |
| `(wots H).preRed` | SM-PRE of F | `length_targets_pre_run` | `q_2 = 53 · q_G` |

Source: Table 2 of `fv/sphincs-roadmap.typ` (the target counts `q_2` and `q_3`), and lemma L8 and
Theorem T2.

- `isQueryBoundP_memo`: under the memo, a computation whose signing queries are at keys of the
  hypertree asks each key at most once, so it makes at most as many signing queries as there are
  keys without a stored answer.
- `keyQ_body`: the passes of the first stage ask the signing oracle at keys of the hypertree only.
  The proof runs the passes in the monad `KQ` of the computations with that property, through the
  naturality of `Cells.signedNode`.
- `card_keySet`: there are at most `q_G` keys.

The first stage samples two tables over all addresses. An elaborator that unfolds it to check an
expected type evaluates that sampling, so this file makes `Wots.choose` irreducible and works with
its equation `choose_eq`.
-/

open OracleSpec OracleComp ENNReal

namespace BonsaiProof.StandardModel.Counts

open BonsaiSpec BonsaiSpec.Security BonsaiSpec.Scheme BonsaiSpec.Security.Notions
  BonsaiProof.Generic.Wots BonsaiProof.StandardModel.Collection Wots BonsaiProof.Scheme

/-! ## Lifted computations -/

section Generic

/-- A predicate on the right summand of a specification, false on the left. -/
def RightP {α ι : Type} (p : ι → Prop) : α ⊕ ι → Prop
  | .inr t => p t
  | .inl _ => False

instance {α ι : Type} (p : ι → Prop) [DecidablePred p] : DecidablePred (RightP (α := α) p) :=
  fun t => match t with
  | .inl _ => isFalse id
  | .inr t => (inferInstance : Decidable (p t))

variable {ι κ : Type} {spec : OracleSpec ι} {spec₀ : OracleSpec κ}

/-- A lifted computation of the right summand makes the queries it makes, at the right. -/
theorem isQueryBoundP_liftM_right {α : Type} {p : ι → Prop} [DecidablePred p]
    (oa : OracleComp spec α) (n : ℕ) (h : IsQueryBoundP oa p n) :
    IsQueryBoundP (liftM oa : OracleComp (spec₀ + spec) α) (RightP p) n := by
  induction oa using OracleComp.inductionOn generalizing n with
  | pure a => exact isQueryBoundP_pure _ _ _
  | query_bind t k ih =>
    rw [isQueryBoundP_query_bind_iff] at h
    simp only [liftM_bind]
    change IsQueryBoundP (liftM ((spec₀ + spec).query (.inr t)) >>= fun a => liftM (k a)) _ n
    rw [isQueryBoundP_query_bind_iff]
    exact ⟨h.1, fun u => ih u _ (h.2 u)⟩

end Generic

/-! ## The signing queries of the first stage of `redWots` -/

section Memo

/-- A query of the first stage of `redWots` that is a signing query at a key of the hypertree, or
a collection query. -/
def KeyQ : (Position × Node) ⊕ BonsaiSpec.Security.Notions.Query → Prop
  | .inl q => InHypertree q.1
  | .inr _ => True

/-- A signing query. -/
def IsLeft {α ι : Type} : α ⊕ ι → Prop
  | .inl _ => True
  | .inr _ => False

instance {α ι : Type} : DecidablePred (IsLeft (α := α) (ι := ι)) := fun t =>
  match t with
  | .inl _ => isTrue trivial
  | .inr _ => isFalse id

/-- The keys of the hypertree without a stored answer in the memo `m`. -/
noncomputable def missing (m : Memo) : ℕ := by
  classical
  exact (keySet.filter fun p => m p = none).card

theorem missing_update (m : Memo) (p : Position) (hp : InHypertree p) (hm : m p = none)
    (a : Ans) : missing (Function.update m p (some a)) = missing m - 1 := by
  classical
  unfold missing
  have e : (keySet.filter fun q => Function.update m p (some a) q = none) =
      (keySet.filter fun q => m q = none).erase p := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_erase]
    by_cases hq : q = p
    · subst hq
      simp
    · simp [hq]
  rw [e, Finset.card_erase_of_mem]
  rw [Finset.mem_filter]
  exact ⟨(mem_keySet_iff p).mpr hp, hm⟩

theorem missing_pos (m : Memo) (p : Position) (hp : InHypertree p) (hm : m p = none) :
    0 < missing m := by
  classical
  unfold missing
  refine Finset.card_pos.mpr ⟨p, ?_⟩
  rw [Finset.mem_filter]
  exact ⟨(mem_keySet_iff p).mpr hp, hm⟩

/-- **The memo asks each key at most once.** A computation whose signing queries are at keys of
the hypertree, run under the memo from `m`, makes at most as many signing queries as there are
keys without a stored answer in `m`. -/
theorem isQueryBoundP_memo {β : Type} (oa : OracleComp SigSpec β)
    (h : AllQueriesSatisfy oa KeyQ) (m : Memo) :
    IsQueryBoundP ((simulateQ memoImpl oa).run m) IsLeft (missing m) := by
  induction oa using OracleComp.inductionOn generalizing m with
  | pure a => exact isQueryBoundP_pure _ _ _
  | query_bind t k ih =>
    rw [allQueriesSatisfy_query_bind_iff] at h
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
    rcases t with q | q
    · obtain ⟨p, V⟩ := q
      cases hm : m p with
      | some a =>
        have e : (memoImpl (Sum.inl (p, V))).run m = pure (a, m) := by
          simp only [memoImpl, StateT.run, hm]
        rw [e, pure_bind]
        exact ih a (h.2 a) m
      | none =>
        have e : (memoImpl (Sum.inl (p, V))).run m =
            (fun a => (a, Function.update m p (some a))) <$> signQ p V := by
          simp only [memoImpl, StateT.run, hm]
          rfl
        rw [e, bind_map_left]
        change IsQueryBoundP (liftM (SigSpec.query (Sum.inl (p, V))) >>= _) _ _
        rw [isQueryBoundP_query_bind_iff]
        refine ⟨Or.inr (missing_pos m p h.1 hm), fun u => ?_⟩
        rw [ite_eq_left_of_eq_true _ _ (eq_true (show IsLeft (Sum.inl (p, V)) from trivial)),
          ← missing_update m p h.1 hm u]
        exact ih u (h.2 u) _
    · have e : (memoImpl (Sum.inr q)).run m = (fun y => (y, m)) <$> collQ q := by
        simp only [memoImpl, StateT.run]
        rfl
      rw [e, bind_map_left]
      change IsQueryBoundP (liftM (SigSpec.query (Sum.inr q)) >>= _) _ _
      rw [isQueryBoundP_query_bind_iff]
      refine ⟨Or.inl id, fun u => ?_⟩
      rw [ite_eq_right_of_eq_false _ _ (eq_false (show ¬ IsLeft (Sum.inr q : (Position × Node) ⊕
        BonsaiSpec.Security.Notions.Query) from id))]
      exact ih u (h.2 u) m

end Memo

/-! ## The first stage asks the keys of the hypertree only -/

section Keys

/-- The computations of the first stage whose signing queries are at keys of the hypertree. -/
def KQ (α : Type) : Type := {x : OracleComp SigSpec α // AllQueriesSatisfy x KeyQ}

instance : Monad KQ where
  pure a := ⟨pure a, allQueriesSatisfy_pure _ _⟩
  bind x f := ⟨x.1 >>= fun a => (f a).1, allQueriesSatisfy_bind x.2 fun a => (f a).2⟩

instance : LawfulMonad KQ := LawfulMonad.mk' _
  (id_map := fun x => Subtype.ext (bind_pure x.1))
  (pure_bind := fun a f => Subtype.ext (pure_bind a fun a => (f a).1))
  (bind_assoc := fun x f g => Subtype.ext (bind_assoc x.1 (fun a => (f a).1) fun b => (g b).1))

/-- The computation. -/
def KQ.val : KQ →ᵐ OracleComp SigSpec where
  toFun _ x := x.1
  toFun_pure' _ := rfl
  toFun_bind' _ _ := rfl

/-- A collection query. -/
def collK (q : BonsaiSpec.Security.Notions.Query) : KQ Node :=
  ⟨collQ q, (allQueriesSatisfy_query_iff (spec := SigSpec) (Sum.inr q) KeyQ).2 trivial⟩

/-- A signing query at a key of the hypertree. -/
def signK (p : Position) (hp : InHypertree p) (V : Node) : KQ Ans :=
  ⟨signQ p V, (allQueriesSatisfy_query_iff (spec := SigSpec) (Sum.inl (p, V)) KeyQ).2 hp⟩

/-- The hash family of the first stage, in `KQ`. -/
def hqK (H : Hashes Id) (sib : Address → Vector UInt8 64) : Hashes KQ where
  query
    | .blake2s person input =>
      match readH person input with
      | some x => collK (.H x.1 x.2.1 x.2.2)
      | none => pure zeroNode
    | .blake2b person input =>
      match readT person input with
      | some x => Plant.extend <$> collK (.T x.1 x.2)
      | none => pure (Plant.extend zeroNode)
    | .blake2bKey40 _ _ _ => pure (Plant.extend zeroNode)
    | .blake2bKey20 key person input => pure (Plant.localK20 H sib key person input)

/-- The cells of pass `n`, in `KQ`. -/
def peekK (sec : Address → Node) (n : ℕ) : Cells KQ where
  chainValue p i _ :=
    if h : p.layer.val + 1 = n ∧ InHypertree p then (fun a => endOf a i) <$> signK p h.2 zeroNode
    else pure zeroNode
  forsSecret p x := pure (sec (p.forsSecret x))
  forsLeaf p x := collK (.F (p.forsNode 0 x) (sec (p.forsSecret x)))

theorem hqK_val (H : Hashes Id) (sib : Address → Vector UInt8 64) :
    (hqK H sib).map KQ.val = hq H sib := by
  simp only [Hashes.map, hqK, hq]
  refine congrArg Hashes.mk (funext fun point => ?_)
  cases point with
  | blake2s person input => dsimp only; cases readH person input <;> rfl
  | blake2b person input => dsimp only; cases readT person input <;> rfl
  | _ => rfl

theorem peekK_val (sec : Address → Node) (n : ℕ) : (peekK sec n).map KQ.val = peekCells sec n := by
  simp only [Cells.map, peekK, peekCells]
  congr 1
  funext p i t
  by_cases h : p.layer.val + 1 = n ∧ InHypertree p
  · rw [dite_eq_left_of_eq_true (eq_true h), ite_eq_left_of_eq_true _ _ (eq_true h)]
    rfl
  · rw [dite_eq_right_of_eq_false (eq_false h), ite_eq_right_of_eq_false _ _ (eq_false h)]
    rfl

/-- The node that a pass computes asks the signing oracle at keys of the hypertree only. -/
theorem keyQ_signedNode (H : Hashes Id) (sec : Address → Node) (sib : Address → Vector UInt8 64)
    (n : ℕ) (k : Seeds) (p : Position) :
    AllQueriesSatisfy (Cells.signedNode (hq H sib) (peekCells sec n) k p) KeyQ := by
  rw [← hqK_val, ← peekK_val, ← map_cells_signedNode]
  exact (Cells.signedNode (hqK H sib) (peekK sec n) k p).2

theorem keyQ_passStep (H : Hashes Id) (mode : Mode) (sec : Address → Node)
    (sib : Address → Vector UInt8 64) (n : ℕ) (p : Position) (hp : InHypertree p) :
    AllQueriesSatisfy (passStep H mode sec sib n p) KeyQ := by
  unfold passStep
  split
  · refine allQueriesSatisfy_bind (keyQ_signedNode H sec sib n _ p) fun V => ?_
    exact allQueriesSatisfy_bind (signK p hp V).2 fun _ => allQueriesSatisfy_pure _ _
  · exact allQueriesSatisfy_pure _ _

theorem keyQ_forM (H : Hashes Id) (mode : Mode) (sec : Address → Node)
    (sib : Address → Vector UInt8 64) (n : ℕ) :
    ∀ l : List Position, (∀ p ∈ l, InHypertree p) →
      AllQueriesSatisfy (l.forM (passStep H mode sec sib n)) KeyQ
  | [], _ => allQueriesSatisfy_pure _ _
  | p :: l, h => by
    change AllQueriesSatisfy (passStep H mode sec sib n p >>= fun _ =>
      l.forM (passStep H mode sec sib n)) KeyQ
    exact allQueriesSatisfy_bind (keyQ_passStep H mode sec sib n p (h p List.mem_cons_self))
      fun _ => keyQ_forM H mode sec sib n l fun q hq => h q (List.mem_cons_of_mem _ hq)

/-- **The first stage asks the signing oracle at keys of the hypertree only.** -/
theorem keyQ_body (H : Hashes Id) (mode : Mode) (sec : Address → Node)
    (sib : Address → Vector UInt8 64) : AllQueriesSatisfy (body H mode sec sib) KeyQ := by
  have hp : ∀ n, AllQueriesSatisfy (pass H mode sec sib n) KeyQ := fun n =>
    keyQ_forM H mode sec sib n keys fun _ hq => inHypertree_of_mem_keys hq
  unfold body
  exact allQueriesSatisfy_bind (hp 0) fun _ =>
    allQueriesSatisfy_bind (hp 1) fun _ => hp 2

end Keys

/-! ## The number of signing queries -/

section Count

/-- There are at most `q_G = 2^32 + 2^24 + 2^16` keys of the hypertree. -/
theorem card_keySet :
    keySet.card ≤ BonsaiProof.Generic.TargetCounts.qG BonsaiProof.Generic.TargetCounts.bonsai := by
  rw [BonsaiProof.Generic.TargetCounts.bonsai_qG]
  unfold keySet
  refine Finset.card_biUnion_le.trans ?_
  have h : ∀ ℓ : Fin 3,
      ((Finset.range (2 ^ treeBits ℓ) ×ˢ Finset.range (2 ^ height ℓ)).image
        fun x => (⟨ℓ, x.1.toUInt32, x.2.toUInt32⟩ : Position)).card ≤
      2 ^ treeBits ℓ * 2 ^ height ℓ := by
    intro ℓ
    refine Finset.card_image_le.trans ?_
    rw [Finset.card_product, Finset.card_range, Finset.card_range]
  refine (Finset.sum_le_sum fun ℓ _ => h ℓ).trans ?_
  rw [Fin.sum_univ_three]
  decide

theorem missing_empty : missing (fun _ => none) = keySet.card := by
  classical
  unfold missing
  rw [Finset.filter_true_of_mem fun _ _ => rfl]

/-- A signing query of the first stage of `redWots`. -/
abbrev IsSign : (unifSpec + SigSpec).Domain → Prop := RightP IsLeft

/-- A uniform draw makes no signing query. -/
theorem isQueryBoundP_unif_bind {T β : Type} [SampleableType T]
    (f : T → OracleComp (unifSpec + SigSpec) β) (n : ℕ) (hf : ∀ x, IsQueryBoundP (f x) IsSign n) :
    IsQueryBoundP ((liftM ($ᵗ T : ProbComp T) : OracleComp (unifSpec + SigSpec) T) >>= f)
      IsSign n := by
  have hu : IsQueryBoundP (liftM ($ᵗ T : ProbComp T) : OracleComp (unifSpec + SigSpec) T)
      IsSign 0 :=
    IsQueryBoundP.of_imp (fun t ht => by
      rcases t with t | t
      · exact absurd ht id
      · rfl) (isQueryBoundP_liftM_isRight _)
  exact (isQueryBoundP_bind hu fun x _ => hf x).mono (le_of_eq (Nat.zero_add _))

/- The first stage samples tables over all addresses: an elaborator that unfolds it to check an
expected type evaluates the uniform sampling of those tables. -/
attribute [local irreducible] Wots.choose

/-- The first stage of `redWots`, as written. -/
theorem choose_eq (H : Hashes Id) (mode : Mode) :
    Wots.choose H mode =
      ((liftM ($ᵗ (Address → Node) : ProbComp _) : OracleComp (unifSpec + SigSpec) _) >>=
        fun sec => (liftM ($ᵗ (Address → Vector UInt8 64) : ProbComp _) :
          OracleComp (unifSpec + SigSpec) _) >>= fun sib =>
        (liftM ((simulateQ memoImpl (body H mode sec sib)).run fun _ => none) :
          OracleComp (unifSpec + SigSpec) (PUnit × Memo)) >>= fun r =>
        pure (sec, sib, r.2)) := by
  unfold Wots.choose
  rfl

/-- A computation of the shape of the first stage: two uniform tables, then a computation of the
signing oracle with at most `n` signing queries. -/
theorem isQueryBoundP_of_eq {T₁ T₂ : Type} [SampleableType T₁] [SampleableType T₂]
    (oa : OracleComp (unifSpec + SigSpec) (T₁ × T₂ × Memo))
    (g : T₁ → T₂ → OracleComp SigSpec (PUnit × Memo)) (n : ℕ)
    (e : oa = ((liftM ($ᵗ T₁ : ProbComp _) : OracleComp (unifSpec + SigSpec) _) >>= fun a =>
      (liftM ($ᵗ T₂ : ProbComp _) : OracleComp (unifSpec + SigSpec) _) >>= fun b =>
        (liftM (g a b) : OracleComp (unifSpec + SigSpec) (PUnit × Memo)) >>= fun r =>
          pure (a, b, r.2)))
    (hg : ∀ a b, IsQueryBoundP (g a b) IsLeft n) : IsQueryBoundP oa IsSign n := by
  subst e
  refine isQueryBoundP_unif_bind _ _ fun a => isQueryBoundP_unif_bind _ _ fun b => ?_
  exact (isQueryBoundP_bind (isQueryBoundP_liftM_right (spec₀ := unifSpec) _ _ (hg a b))
    fun _ _ => isQueryBoundP_pure _ _ 0).mono (le_of_eq (Nat.add_zero _))

/-- **The first stage of `redWots` makes at most `q_G` signing queries**, on every path: one per
key of the hypertree. -/
theorem isQueryBoundP_redWots (H : Hashes Id) (mode : Mode) (A : Adversary) :
    IsQueryBoundP (redWots H mode A).choose IsChal
      (BonsaiProof.Generic.TargetCounts.qG BonsaiProof.Generic.TargetCounts.bonsai) :=
  IsQueryBoundP.of_imp (fun t ht => by
      rcases t with t | t | t
      · exact absurd ht id
      · trivial
      · exact absurd ht id)
    ((isQueryBoundP_of_eq (Wots.choose H mode) _ _ (choose_eq H mode) fun sec sib => by
      have h := isQueryBoundP_memo _ (keyQ_body H mode sec sib) (fun _ => none)
      rwa [missing_empty] at h).mono card_keySet)

/-- **The game of WOTS+C: at most `q_G` instances.** In every outcome of the first stage of
`redWots` under the oracles of the game of WOTS+C at the public seed `S`, the signing record has
at most `q_G` entries. -/
theorem length_signed_wots_run (H : Hashes Id) (mode : Mode) (A : Adversary) (S : Node) :
    ∀ z ∈ support ((simulateQ (stageOracles ((wotsC H).signOracle S) (wots H).coll S)
      (redWots H mode A).choose).run ([], [])),
      z.2.1.length ≤ BonsaiProof.Generic.TargetCounts.qG BonsaiProof.Generic.TargetCounts.bonsai :=
  length_le_of_isQueryBoundP _ (recordsOne_wotsCSign (wotsC H) S) _ S _ _
    (isQueryBoundP_redWots H mode A)

/-- **S-TCR(Prop) of the digit hash: at most `q_G` targets**, one per instance. -/
theorem length_targets_stcr_run (H : Hashes Id) (mode : Mode) (A : Adversary) (S : Node) :
    ∀ z ∈ support ((simulateQ (stageOracles (sTcrChallenge (memberG H) qualifies smallest S)
      (collection H) S) ((wotsC H).stcrRed (redWots H mode A)).choose).run ([], [])),
      z.2.1.length ≤ BonsaiProof.Generic.TargetCounts.qG BonsaiProof.Generic.TargetCounts.bonsai :=
  length_le_of_isQueryBoundP _ (recordsOne_sTcr _ _ _ S) _ S _ _
    ((wotsC H).isQueryBoundP_stcrRed _ _ (isQueryBoundP_redWots H mode A))

/-- The adversary against `d` instances of WOTS-TW makes at most `q_G` signing queries. -/
theorem isQueryBoundP_wotsRed (H : Hashes Id) (mode : Mode) (A : Adversary) :
    IsQueryBoundP ((wotsC H).wotsRed (redWots H mode A)).choose IsChal
      (BonsaiProof.Generic.TargetCounts.qG BonsaiProof.Generic.TargetCounts.bonsai) :=
  (wotsC H).isQueryBoundP_wotsRed _ _ (isQueryBoundP_redWots H mode A)

/-- **The game of WOTS-TW: at most `q_G` instances**, for every planting step. -/
theorem length_signed_wotsTw_run (H : Hashes Id) (mode : Mode) (A : Adversary)
    (start : ℕ → ℕ) (S : Node) :
    ∀ z ∈ support ((simulateQ (stageOracles ((wots H).signOracle start S) (wots H).coll S)
      ((wotsC H).wotsRed (redWots H mode A)).choose).run ([], [])),
      z.2.1.length ≤ BonsaiProof.Generic.TargetCounts.qG BonsaiProof.Generic.TargetCounts.bonsai :=
  length_le_of_isQueryBoundP _ (recordsOne_wotsTwSign (wots H) start S) _ S _ _
    (isQueryBoundP_wotsRed H mode A)

theorem q2_bonsai (H : Hashes Id) :
    BonsaiProof.Generic.TargetCounts.qG BonsaiProof.Generic.TargetCounts.bonsai * (wots H).len =
      BonsaiProof.Generic.TargetCounts.q2 BonsaiProof.Generic.TargetCounts.bonsai := rfl

theorem q3_bonsai (H : Hashes Id) :
    BonsaiProof.Generic.TargetCounts.qG BonsaiProof.Generic.TargetCounts.bonsai *
        ((wots H).len * (wots H).steps) =
      BonsaiProof.Generic.TargetCounts.q3 BonsaiProof.Generic.TargetCounts.bonsai := by
  rw [← Nat.mul_assoc]
  rfl

/-- **SM-UD of F in the chains: at most `q_2` targets**, one per chain of each instance, in both
worlds and for every hybrid `k`. -/
theorem length_targets_ud_run (H : Hashes Id) (mode : Mode) (A : Adversary) (k : ℕ) (real : Bool)
    (S : Node) :
    ∀ z ∈ support ((simulateQ (stageOracles (udChallenge (memberF H) S real) (collection H) S)
      ((wots H).udRed k ((wotsC H).wotsRed (redWots H mode A))).pick).run ([], [])),
      z.2.1.length ≤
        BonsaiProof.Generic.TargetCounts.q2 BonsaiProof.Generic.TargetCounts.bonsai := by
  rw [← q2_bonsai H]
  exact length_le_of_isQueryBoundP _ (recordsOne_ud _ S real) _ S _ _
    ((wots H).isQueryBoundP_udRed k _ _ (isQueryBoundP_wotsRed H mode A))

/-- **SM-TCR of F in the chains: at most `q_3` targets**, one per chain step of each instance. -/
theorem length_targets_tcr_run (H : Hashes Id) (mode : Mode) (A : Adversary) (S : Node) :
    ∀ z ∈ support ((simulateQ (stageOracles (tcrChallenge (memberF H) S) (collection H) S)
      ((wots H).tcrRed ((wotsC H).wotsRed (redWots H mode A))).choose).run ([], [])),
      z.2.1.length ≤
        BonsaiProof.Generic.TargetCounts.q3 BonsaiProof.Generic.TargetCounts.bonsai := by
  rw [← q3_bonsai H]
  exact length_le_of_isQueryBoundP _ (recordsOne_tcr _ S) _ S _ _
    ((wots H).isQueryBoundP_tcrRed _ _ (isQueryBoundP_wotsRed H mode A))

/-- **SM-PRE of F in the chains: at most `q_2` targets**, one per chain of each instance. -/
theorem length_targets_pre_run (H : Hashes Id) (mode : Mode) (A : Adversary) (S : Node) :
    ∀ z ∈ support ((simulateQ (stageOracles (preChallenge (memberF H) S) (collection H) S)
      ((wots H).preRed ((wotsC H).wotsRed (redWots H mode A))).choose).run ([], [])),
      z.2.1.length ≤
        BonsaiProof.Generic.TargetCounts.q2 BonsaiProof.Generic.TargetCounts.bonsai := by
  rw [← q2_bonsai H]
  exact length_le_of_isQueryBoundP _ (recordsOne_pre _ S) _ S _ _
    ((wots H).isQueryBoundP_preRed _ _ (isQueryBoundP_wotsRed H mode A))

end Count

end BonsaiProof.StandardModel.Counts
