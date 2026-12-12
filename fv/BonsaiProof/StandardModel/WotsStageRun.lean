import BonsaiProof.StandardModel.WotsLazySecrets

/-!
# T6-B: the deterministic run of the first stage of `redWots`

The run of the signing queries of the first stage (`Wots.body`) under the deterministic handler
`Wots.eagerH` with a table `T` of one-time secrets: the final memo and the records of the game.
Compositional finish. There is no probability here.

Source: Theorem T6 of `fv/sphincs-roadmap.typ` (the hop G3.4 → G4) and Theorem T8.

- `Wots.hval` and `Wots.claim n` are the values of the hash family `Wots.hq` and of the cells
  `Wots.peekCells sec n` of pass `n` under the handler: a collection query has the digest of the
  collection at the public seed, and a chain value at a key of the hypertree of layer `n − 1` is the
  chain end of the answer of the signing oracle at that position. `Wots.vred p` is the node that the
  first stage asks the signing oracle to sign at `p`.
- `Wots.Inv` is the invariant of the state: every stored answer is the answer `ansOf` for the
  node `vred`, with its entry in the signing record; the signed positions are pairwise distinct
  and are in the memo; and every collection tweak is a tweak of H, of T or of F at a FORS leaf
  (`Wots.OkTweak`). `Wots.Full n` says that the memo has every key of the hypertree of a layer
  below `n`.
- `Wots.Det I` is the monad of the computations over the state that, from a state with `I`,
  return a known value, keep `I` and keep the positions of the memo. The hash family and the
  cells of a pass are in it (`Wots.hD`, `Wots.cD`), so the node of each signing query of the pass
  is `vred` (`Wots.signedNode_run`), by naturality of `Cells.signedNode`.
- `Wots.body_run`: after the three passes from the empty state, the invariant holds and the memo
  has every key of the hypertree.
-/

open OracleSpec OracleComp ENNReal

namespace BonsaiProof.StandardModel.Wots

open BonsaiSpec BonsaiSpec.Security BonsaiSpec.Scheme BonsaiSpec.Security.Notions
  BonsaiProof.Generic.Wots BonsaiProof.StandardModel.Collection BonsaiProof.Scheme

/-- The state of the deterministic handler: the memo and the records of the game. -/
abbrev St := Memo × Rec

/-! ## Computations with a known value -/

/-- **The computations with a known value.** A computation over the state with a value such that,
from every state with `I`, the computation returns the value, keeps `I` and keeps the positions of
the memo. -/
def Det (I : St → Prop) (α : Type) : Type :=
  { x : StateT St Id α × α // ∀ s, I s → (x.1.run s).run.1 = x.2 ∧ I (x.1.run s).run.2 ∧
      ∀ q, s.1 q ≠ none → (x.1.run s).run.2.1 q ≠ none }

namespace Det

variable {I : St → Prop}

instance : Monad (Det I) where
  pure a := ⟨(pure a, a), fun _ hs => ⟨rfl, hs, fun _ h => h⟩⟩
  bind x f := ⟨(x.1.1 >>= fun a => (f a).1.1, (f x.1.2).1.2), by
    intro s hs
    obtain ⟨h1, h2, h3⟩ := x.2 s hs
    have e : (x.1.1 >>= fun a => (f a).1.1).run s =
        (f (x.1.1.run s).run.1).1.1.run (x.1.1.run s).run.2 := rfl
    rw [e, h1]
    obtain ⟨g1, g2, g3⟩ := (f x.1.2).2 _ h2
    exact ⟨g1, g2, fun q hq => g3 q (h3 q hq)⟩⟩

instance : LawfulMonad (Det I) := LawfulMonad.mk' _
  (id_map := fun x => Subtype.ext (Prod.ext (bind_pure x.1.1) rfl))
  (pure_bind := fun a f => Subtype.ext (Prod.ext (pure_bind a fun a => (f a).1.1) rfl))
  (bind_assoc := fun x f g => Subtype.ext (Prod.ext
    (bind_assoc x.1.1 (fun a => (f a).1.1) fun b => (g b).1.1) rfl))

/-- The computation. -/
def comp : Det I →ᵐ StateT St Id where
  toFun _ x := x.1.1
  toFun_pure' _ := rfl
  toFun_bind' _ _ := rfl

/-- The value. -/
def val : Det I →ᵐ Id where
  toFun _ x := pure x.1.2
  toFun_pure' _ := rfl
  toFun_bind' _ _ := rfl

/-- The run of the computation from a state with `I`. -/
theorem run {α : Type} (x : Det I α) (s : St) (hs : I s) :
    ((comp x).run s).run.1 = (val x).run ∧ I ((comp x).run s).run.2 ∧
      ∀ q, s.1 q ≠ none → ((comp x).run s).run.2.1 q ≠ none :=
  x.2 s hs

end Det

/-! ## The values of the first stage -/

section Values

variable (H : Hashes Id) (mode : Mode) (S : Node) (T sec : Address → Node)
  (sib : Address → Vector UInt8 64)

/-- The values of the hash family `hq` under the handler: a call of H or T under the zero node
has the digest of the collection at the public seed `S`. -/
def hval : Hashes Id where
  query
    | .blake2s person input =>
      match readH person input with
      | some x => pure ((BonsaiSpec.Security.Notions.Query.H x.1 x.2.1 x.2.2).eval H S)
      | none => pure zeroNode
    | .blake2b person input =>
      match readT person input with
      | some x => pure (Plant.extend ((BonsaiSpec.Security.Notions.Query.T x.1 x.2).eval H S))
      | none => pure (Plant.extend zeroNode)
    | .blake2bKey40 _ _ _ => pure (Plant.extend zeroNode)
    | .blake2bKey20 key person input => pure (Plant.localK20 H sib key person input)

/-- The values of the cells of pass `n` under the handler: a chain value at a key of the hypertree
of layer `n − 1` is the chain end of the answer of the signing oracle for the node that the first
stage asks it to sign there. -/
noncomputable def claim : ℕ → Cells Id
  | 0 =>
    { chainValue := fun _ _ _ => pure zeroNode
      forsSecret := fun p x => pure (sec (p.forsSecret x))
      forsLeaf := fun p x =>
        pure ((BonsaiSpec.Security.Notions.Query.F (p.forsNode 0 x)
          (sec (p.forsSecret x))).eval H S) }
  | n + 1 =>
    { chainValue := fun p i _ =>
        if p.layer.val = n ∧ Counts.InHypertree p then
          pure (endOf (ansOf H S T p
            (Cells.signedNode (hval H S sib) (claim n) (seeds0 mode zeroNode) p).run) i)
        else pure zeroNode
      forsSecret := fun p x => pure (sec (p.forsSecret x))
      forsLeaf := fun p x =>
        pure ((BonsaiSpec.Security.Notions.Query.F (p.forsNode 0 x)
          (sec (p.forsSecret x))).eval H S) }

/-- The node that the first stage asks the signing oracle to sign at `p`. -/
noncomputable def vred (p : Position) : Node :=
  (Cells.signedNode (hval H S sib) (claim H mode S T sec sib p.layer.val)
    (seeds0 mode zeroNode) p).run

/-- The tweak of a collection query of the first stage: H, T, or F at a FORS leaf. -/
def OkTweak (t : Tweak) : Prop := t.1 = .H ∨ t.1 = .T ∨ (t.1 = .F ∧ t.2.type = .fors)

/-- **The invariant of the first stage.** -/
structure Inv (s : St) : Prop where
  /-- A stored answer is the answer for the node `vred`, and its entry is in the record. -/
  memo : ∀ p a, s.1 p = some a →
    a = ansOf H S T p (vred H mode S T sec sib p) ∧ (p, vred H mode S T sec sib p, a) ∈ s.2.1
  /-- A signed position is in the memo. -/
  signed : ∀ e ∈ s.2.1, s.1 e.1 ≠ none
  /-- The signed positions are pairwise distinct. -/
  nodup : (s.2.1.map (·.1)).Nodup
  /-- The collection tweaks are tweaks of H, of T or of F at a FORS leaf. -/
  coll : ∀ t ∈ s.2.2, OkTweak t

/-- The memo has every key of the hypertree of a layer below `n`. -/
def Full (n : ℕ) (s : St) : Prop :=
  ∀ q : Position, Counts.InHypertree q → q.layer.val < n → s.1 q ≠ none

/-- The invariant of pass `n`. -/
def PassInv (n : ℕ) (s : St) : Prop := Inv H mode S T sec sib s ∧ Full n s

end Values

/-! ## The steps of the handler -/

section Steps

variable (H : Hashes Id) (S : Node) (T : Address → Node)

theorem eagerH_hit (p : Position) (V : Node) (s : St) (a : Ans) (h : s.1 p = some a) :
    (eagerH H S T (Sum.inl (p, V))).run s = pure (a, s) := by
  simp only [eagerH, StateT.run, h]

theorem eagerH_miss (p : Position) (V : Node) (s : St) (h : s.1 p = none) :
    (eagerH H S T (Sum.inl (p, V))).run s =
      pure (ansOf H S T p V, (Function.update s.1 p (some (ansOf H S T p V)),
        (s.2.1 ++ [(p, V, ansOf H S T p V)], s.2.2))) := by
  simp only [eagerH, StateT.run, h]

end Steps

/-! ## The first stage as computations with a known value -/

section Elements

variable (H : Hashes Id) (mode : Mode) (S : Node) (T sec : Address → Node)
  (sib : Address → Vector UInt8 64) (n : ℕ)

/-- A collection query with a tweak of the first stage. -/
noncomputable def collD (q : BonsaiSpec.Security.Notions.Query) (hq : OkTweak q.tweak) :
    Det (PassInv H mode S T sec sib n) Node :=
  ⟨(eagerH H S T (Sum.inr q), q.eval H S), fun s hs =>
    ⟨rfl, ⟨⟨hs.1.memo, hs.1.signed, hs.1.nodup, fun t ht => by
      rcases List.mem_append.mp ht with ht | ht
      · exact hs.1.coll t ht
      · rw [List.mem_singleton.mp ht]
        exact hq⟩, hs.2⟩, fun _ h => h⟩⟩

/-- The chain end of the stored answer at a key of the hypertree of a layer below `n`, read by a
signing query with the zero node. -/
noncomputable def peekD (q : Position) (hk : Counts.InHypertree q) (hq : q.layer.val < n)
    (i : ℕ) :
    Det (PassInv H mode S T sec sib n) Node :=
  ⟨((fun a => endOf a i) <$> eagerH H S T (Sum.inl (q, zeroNode)),
    endOf (ansOf H S T q (vred H mode S T sec sib q)) i), fun s hs => by
    obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.mp (hs.2 q hk hq)
    have e : ((fun a => endOf a i) <$> eagerH H S T (Sum.inl (q, zeroNode))).run s =
        pure (endOf a i, s) := by
      rw [StateT.run_map, eagerH_hit H S T q zeroNode s a ha]
      rfl
    rw [e]
    exact ⟨congrArg (endOf · i) (hs.1.memo q a ha).1, hs, fun _ h => h⟩⟩

/-- The hash family `hq` with its values. -/
noncomputable def hD : Hashes (Det (PassInv H mode S T sec sib n)) where
  query
    | .blake2s person input =>
      match readH person input with
      | some x => collD H mode S T sec sib n (.H x.1 x.2.1 x.2.2) (Or.inl rfl)
      | none => pure zeroNode
    | .blake2b person input =>
      match readT person input with
      | some x => Plant.extend <$> collD H mode S T sec sib n (.T x.1 x.2) (Or.inr (Or.inl rfl))
      | none => pure (Plant.extend zeroNode)
    | .blake2bKey40 _ _ _ => pure (Plant.extend zeroNode)
    | .blake2bKey20 key person input => pure (Plant.localK20 H sib key person input)

/-- The cells of pass `n` with their values. -/
noncomputable def cD : Cells (Det (PassInv H mode S T sec sib n)) where
  chainValue p i _ :=
    if h : p.layer.val + 1 = n ∧ Counts.InHypertree p then
      peekD H mode S T sec sib n p h.2 (by omega) i
    else pure zeroNode
  forsSecret p x := pure (sec (p.forsSecret x))
  forsLeaf p x := collD H mode S T sec sib n (.F (p.forsNode 0 x) (sec (p.forsSecret x)))
    (Or.inr (Or.inr ⟨rfl, rfl⟩))

theorem hD_comp :
    (hD H mode S T sec sib n).map Det.comp = (hq H sib).map (simulateQ' (eagerH H S T)) := by
  simp only [Hashes.map, hD, hq]
  refine congrArg Hashes.mk (funext fun point => ?_)
  cases point with
  | blake2s person input =>
    dsimp only
    cases readH person input with
    | none => simp
    | some x => simp [collQ]; rfl
  | blake2b person input =>
    dsimp only
    cases readT person input with
    | none => simp
    | some x => simp [collQ]; rfl
  | _ => simp

theorem hD_val : (hD H mode S T sec sib n).map Det.val = hval H S sib := by
  simp only [Hashes.map, hD, hval]
  refine congrArg Hashes.mk (funext fun point => ?_)
  cases point with
  | blake2s person input => dsimp only; cases readH person input <;> rfl
  | blake2b person input => dsimp only; cases readT person input <;> rfl
  | _ => rfl

theorem cD_comp :
    (cD H mode S T sec sib n).map Det.comp =
      (peekCells sec n).map (simulateQ' (eagerH H S T)) := by
  simp only [Cells.map, cD, peekCells]
  congr 1
  · funext p i t
    by_cases h : p.layer.val + 1 = n ∧ Counts.InHypertree p
    · rw [dite_eq_left_of_eq_true (eq_true h), ite_eq_left_of_eq_true _ _ (eq_true h)]
      simp [signQ]
      rfl
    · rw [dite_eq_right_of_eq_false (eq_false h), ite_eq_right_of_eq_false _ _ (eq_false h)]
      rfl

theorem cD_val : (cD H mode S T sec sib n).map Det.val = claim H mode S T sec sib n := by
  cases n with
  | zero =>
    simp only [Cells.map, cD, claim]
    congr 1
  | succ m =>
    simp only [Cells.map, cD, claim]
    congr 1
    funext p i t
    by_cases h : p.layer.val = m ∧ Counts.InHypertree p
    · have h' : p.layer.val + 1 = m + 1 ∧ Counts.InHypertree p := ⟨by omega, h.2⟩
      rw [dite_eq_left_of_eq_true (eq_true h'), ite_eq_left_of_eq_true _ _ (eq_true h)]
      obtain ⟨hm, -⟩ := h
      subst hm
      rfl
    · have h' : ¬ (p.layer.val + 1 = m + 1 ∧ Counts.InHypertree p) := fun e => h ⟨by omega, e.2⟩
      rw [dite_eq_right_of_eq_false (eq_false h'), ite_eq_right_of_eq_false _ _ (eq_false h)]
      rfl

/-- **The node of a signing query of pass `n`.** From a state with the invariant of the pass, the
node that the first stage computes for a position of layer `n` is `vred`, and the run keeps the
invariant and the positions of the memo. -/
theorem signedNode_run (p : Position) (hp : p.layer.val = n) (s : St)
    (hs : PassInv H mode S T sec sib n s) :
    ((simulateQ (eagerH H S T) (Cells.signedNode (hq H sib) (peekCells sec n)
        (seeds0 mode zeroNode) p)).run s).run.1 = vred H mode S T sec sib p ∧
      PassInv H mode S T sec sib n ((simulateQ (eagerH H S T) (Cells.signedNode (hq H sib)
        (peekCells sec n) (seeds0 mode zeroNode) p)).run s).run.2 ∧
      ∀ q, s.1 q ≠ none → ((simulateQ (eagerH H S T) (Cells.signedNode (hq H sib)
        (peekCells sec n) (seeds0 mode zeroNode) p)).run s).run.2.1 q ≠ none := by
  have e : simulateQ (eagerH H S T) (Cells.signedNode (hq H sib) (peekCells sec n)
      (seeds0 mode zeroNode) p) =
      Det.comp (Cells.signedNode (hD H mode S T sec sib n) (cD H mode S T sec sib n)
        (seeds0 mode zeroNode) p) := by
    rw [map_cells_signedNode, hD_comp, cD_comp, ← map_cells_signedNode]
  have v : (Det.val (Cells.signedNode (hD H mode S T sec sib n) (cD H mode S T sec sib n)
      (seeds0 mode zeroNode) p)).run = vred H mode S T sec sib p := by
    rw [map_cells_signedNode, hD_val, cD_val, vred, hp]
  rw [e, ← v]
  exact Det.run _ s hs

end Elements

/-! ## The passes -/

section Passes

variable (H : Hashes Id) (mode : Mode) (S : Node) (T sec : Address → Node)
  (sib : Address → Vector UInt8 64) (n : ℕ)

/-- **The signing query of a position** with the node `vred`, from a state with the invariant of
pass `n`: the invariant is kept, the position is in the memo, and the positions of the memo are
kept. -/
theorem sign_run (p : Position) (s : St) (hs : PassInv H mode S T sec sib n s) :
    PassInv H mode S T sec sib n
        ((eagerH H S T (Sum.inl (p, vred H mode S T sec sib p))).run s).run.2 ∧
      ((eagerH H S T (Sum.inl (p, vred H mode S T sec sib p))).run s).run.2.1 p ≠ none ∧
      ∀ q, s.1 q ≠ none →
        ((eagerH H S T (Sum.inl (p, vred H mode S T sec sib p))).run s).run.2.1 q ≠ none := by
  cases hm : s.1 p with
  | some a =>
    rw [eagerH_hit H S T p _ s a hm]
    exact ⟨hs, by simp [hm], fun _ h => h⟩
  | none =>
    rw [eagerH_miss H S T p _ s hm]
    have hup : ∀ q, s.1 q ≠ none → Function.update s.1 p
        (some (ansOf H S T p (vred H mode S T sec sib p))) q ≠ none := by
      intro q hq
      by_cases e : q = p
      · subst e
        simp
      · rwa [Function.update_of_ne e]
    refine ⟨⟨⟨?_, ?_, ?_, hs.1.coll⟩, fun q hk hq => hup q (hs.2 q hk hq)⟩, by simp, hup⟩
    · intro q b hb
      by_cases e : q = p
      · subst e
        simp only [Id.run_pure, Function.update_self, Option.some.injEq] at hb
        subst hb
        exact ⟨rfl, List.mem_append_right _ (List.mem_singleton.mpr rfl)⟩
      · simp only [Id.run_pure, Function.update_of_ne e] at hb
        obtain ⟨h1, h2⟩ := hs.1.memo q b hb
        exact ⟨h1, List.mem_append_left _ h2⟩
    · intro e he
      rcases List.mem_append.mp he with he | he
      · exact hup e.1 (hs.1.signed e he)
      · rw [List.mem_singleton.mp he]
        simp
    · simp only [Id.run_pure, List.map_append, List.map_cons, List.map_nil]
      refine List.Nodup.append hs.1.nodup (List.nodup_singleton _) ?_
      intro x hx hx'
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
      have h := hs.1.signed _ he
      rw [List.mem_singleton.mp hx'] at h
      exact h hm

/-- The state after one step of pass `n`. -/
theorem passStep_run (p : Position) (s : St) (hs : PassInv H mode S T sec sib n s) :
    PassInv H mode S T sec sib n
        ((simulateQ (eagerH H S T) (passStep H mode sec sib n p)).run s).run.2 ∧
      (p.layer.val = n →
        ((simulateQ (eagerH H S T) (passStep H mode sec sib n p)).run s).run.2.1 p ≠ none) ∧
      ∀ q, s.1 q ≠ none →
        ((simulateQ (eagerH H S T) (passStep H mode sec sib n p)).run s).run.2.1 q ≠ none := by
  by_cases hp : p.layer.val = n
  · obtain ⟨hv, hI, hmono⟩ := signedNode_run H mode S T sec sib n p hp s hs
    have e : ((simulateQ (eagerH H S T) (passStep H mode sec sib n p)).run s).run.2 =
        ((eagerH H S T (Sum.inl (p, ((simulateQ (eagerH H S T) (Cells.signedNode (hq H sib)
          (peekCells sec n) (seeds0 mode zeroNode) p)).run s).run.1))).run
          ((simulateQ (eagerH H S T) (Cells.signedNode (hq H sib) (peekCells sec n)
            (seeds0 mode zeroNode) p)).run s).run.2).run.2 := by
      simp only [passStep, hp, ↓reduceIte, simulateQ_bind, simulateQ_pure, signQ,
        simulateQ_spec_query, StateT.run_bind]
      rfl
    rw [e, hv]
    obtain ⟨g1, g2, g3⟩ := sign_run H mode S T sec sib n p _ hI
    exact ⟨g1, fun _ => g2, fun q hq => g3 q (hmono q hq)⟩
  · have e : ((simulateQ (eagerH H S T) (passStep H mode sec sib n p)).run s).run.2 = s := by
      simp only [passStep, hp, ↓reduceIte, simulateQ_pure]
      rfl
    rw [e]
    exact ⟨hs, fun h => absurd h hp, fun _ h => h⟩

/-- A loop over a list keeps an invariant `J` of its steps and establishes a condition `Q i`
that step `i` establishes and every step keeps. -/
theorem forM_inv {ι : Type} (f : ι → StateT St Id PUnit) (J : St → Prop) (Q : ι → St → Prop)
    (hstep : ∀ i s, J s → J ((f i).run s).run.2 ∧ Q i ((f i).run s).run.2 ∧
      ∀ j, Q j s → Q j ((f i).run s).run.2) :
    ∀ (l : List ι) (s : St), J s → J ((l.forM f).run s).run.2 ∧
      (∀ i ∈ l, Q i ((l.forM f).run s).run.2) ∧ ∀ j, Q j s → Q j ((l.forM f).run s).run.2
  | [], s, hs => ⟨hs, fun _ h => absurd h List.not_mem_nil, fun _ h => h⟩
  | a :: l, s, hs => by
    obtain ⟨h1, h2, h3⟩ := hstep a s hs
    obtain ⟨g1, g2, g3⟩ := forM_inv f J Q hstep l _ h1
    have e : (((a :: l).forM f).run s).run.2 = ((l.forM f).run ((f a).run s).run.2).run.2 := rfl
    rw [e]
    refine ⟨g1, fun i hi => ?_, fun j hj => g3 j (h3 j hj)⟩
    rcases List.mem_cons.mp hi with rfl | hi
    · exact g3 _ h2
    · exact g2 i hi

/-- **A pass.** From a state with the invariant of pass `n`, the pass keeps the invariant of the
first stage and puts every key of the hypertree of layer `n` in the memo. -/
theorem pass_run (s : St) (hs : PassInv H mode S T sec sib n s) :
    PassInv H mode S T sec sib (n + 1)
      ((simulateQ (eagerH H S T) (pass H mode sec sib n)).run s).run.2 := by
  have e : simulateQ (eagerH H S T) (pass H mode sec sib n) =
      keys.forM fun p => simulateQ (eagerH H S T) (passStep H mode sec sib n p) :=
    map_forM (simulateQ' (eagerH H S T)) _ _
  rw [e]
  obtain ⟨h1, h2, -⟩ := forM_inv (fun p => simulateQ (eagerH H S T) (passStep H mode sec sib n p))
    (PassInv H mode S T sec sib n) (fun p s => p.layer.val = n → s.1 p ≠ none)
    (fun p s hs => by
      obtain ⟨g1, g2, g3⟩ := passStep_run H mode S T sec sib n p s hs
      exact ⟨g1, g2, fun j hj hn => g3 j (hj hn)⟩) keys s hs
  refine ⟨h1.1, fun q hk hq => ?_⟩
  by_cases hn : q.layer.val = n
  · exact h2 q (mem_keys hk) hn
  · exact h1.2 q hk (by omega)

/-- **The first stage.** After the three passes from the empty state, the invariant holds and the
memo has every key of the hypertree. -/
theorem body_run :
    Inv H mode S T sec sib
        ((simulateQ (eagerH H S T) (body H mode sec sib)).run (fun _ => none, ([], []))).run.2 ∧
      ∀ q, Counts.InHypertree q → ((simulateQ (eagerH H S T) (body H mode sec sib)).run
        (fun _ => none, ([], []))).run.2.1 q ≠ none := by
  have h0 : PassInv H mode S T sec sib 0 (fun _ => none, ([], [])) :=
    ⟨⟨fun p a h => by simp at h, fun e he => by simp at he, List.nodup_nil,
      fun t ht => by simp at ht⟩, fun q _ hq => absurd hq (Nat.not_lt_zero _)⟩
  have h1 := pass_run H mode S T sec sib 0 _ h0
  have h2 := pass_run H mode S T sec sib 1 _ h1
  have h3 := pass_run H mode S T sec sib 2 _ h2
  have e : ((simulateQ (eagerH H S T) (body H mode sec sib)).run (fun _ => none, ([], []))).run.2 =
      ((simulateQ (eagerH H S T) (pass H mode sec sib 2)).run
        ((simulateQ (eagerH H S T) (pass H mode sec sib 1)).run
          ((simulateQ (eagerH H S T) (pass H mode sec sib 0)).run
            (fun _ => none, ([], []))).run.2).run.2).run.2 := by
    simp only [body, simulateQ_bind, StateT.run_bind]
    rfl
  rw [e]
  exact ⟨h3.1, fun q hk => h3.2 q hk (by have := q.layer.isLt; omega)⟩

end Passes

end BonsaiProof.StandardModel.Wots
