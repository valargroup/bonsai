import BonsaiProof.StandardModel.HonestCallScope
import BonsaiProof.StandardModel.SiblingReduction

/-!
# T6-B: the cost of the honest signer

A graded judgement on the computations of a monad, and its rules for the functions of the
specification: key generation and signing call F at a secret only at a key of the hypertree or a
FORS instance of layer 0, derive a sibling only at an address of `IsSibAddr`, and make at most
one randomizer call per candidate of the search. There is no oracle and no probability.
Compositional finish.

Source: Theorem T6 of `fv/sphincs-roadmap.typ` (the hop G1 → G2, with `q_s`); spec section 5.

- `Cost m`: a judgement `J n x post` on the computations `x` of `m`, read "`x` costs at most `n` and
  returns a value that satisfies `post`", closed under `pure`, `bind` and weakening. `Cost.stateT`
  and `Cost.writerT` lift a judgement through a state and a writer transformer;
  `BonsaiProof/StandardModel/PrfQueries.lean` instantiates it with VCVio's `IsQueryBoundP` and the
  support.
- `Calls C Hs k r`: the hash family `Hs` with the seeds `k` costs 0 at the calls of the honest
  signer (F at a chain step, at a FORS leaf, at the secret of a key of the hypertree and at a
  FORS secret of a position of layer 0; G, H, T, I and D anywhere; for a regular key, a derived
  sibling at an address of `IsSibAddr`), and at most `r` at a randomizer.
- `cost_xmssRoot_top`: the root of the top tree costs 0.
- `cost_signMsg`: the signer `signMsg` on a message with its context costs at most
  `randomizerQueries mode · r`: one candidate for a custody key, which accepts every position, and
  at most `2^32` for a regular key, the fuel of the search.
- `Cost.simulateQ`: a handler that answers each counted query at cost at most `c` runs a
  computation with at most `k` counted queries at cost at most `k · c`.
-/

open OracleSpec OracleComp

namespace BonsaiProof.StandardModel.Queries

open BonsaiSpec.Scheme Counts BonsaiProof.Scheme

/-! ## The judgement -/

/-- **A graded judgement** on the computations of `m`: `J n x post` says that `x` costs at most
`n` and returns values that satisfy `post`. It holds of `pure`, adds along `bind`, and weakens. -/
structure Cost (m : Type → Type) [Monad m] where
  /-- The judgement. -/
  J : {α : Type} → ℕ → m α → (α → Prop) → Prop
  /-- `pure` costs 0. -/
  pure : ∀ {α : Type} {a : α} {post : α → Prop}, post a → J 0 (Pure.pure a) post
  /-- The costs add along `bind`. -/
  bind : ∀ {α β : Type} {x : m α} {f : α → m β} {n k : ℕ} {Q : α → Prop} {R : β → Prop},
    J n x Q → (∀ a, Q a → J k (f a) R) → J (n + k) (x >>= f) R
  /-- Weakening of the cost and of the postcondition. -/
  mono : ∀ {α : Type} {x : m α} {n n' : ℕ} {Q Q' : α → Prop},
    J n x Q → n ≤ n' → (∀ a, Q a → Q' a) → J n' x Q'

namespace Cost

variable {m : Type → Type} [Monad m] (C : Cost m)

/-- `bind` with a continuation of cost 0. -/
theorem bind0 {α β : Type} {x : m α} {f : α → m β} {n : ℕ} {Q : α → Prop} {R : β → Prop}
    (hx : C.J n x Q) (hf : ∀ a, Q a → C.J 0 (f a) R) : C.J n (x >>= f) R :=
  C.bind hx hf

/-- The postcondition `True`. -/
theorem triv {α : Type} {x : m α} {n : ℕ} {Q : α → Prop} (h : C.J n x Q) :
    C.J n x fun _ => True :=
  C.mono h le_rfl fun _ _ => trivial

/-- `map` keeps the cost. -/
theorem map [LawfulMonad m] {α β : Type} {x : m α} {f : α → β} {n : ℕ} {Q : α → Prop} {R : β → Prop}
    (hx : C.J n x Q) (hf : ∀ a, Q a → R (f a)) : C.J n (f <$> x) R := by
  rw [map_eq_bind_pure_comp]
  exact C.bind0 hx fun a ha => C.pure (hf a ha)

/-- A vector of computations of cost 0. -/
theorem ofFnM [LawfulMonad m] {α : Type} : ∀ {n : ℕ} (f : Fin n → m α),
    (∀ i, C.J 0 (f i) fun _ => True) →
    C.J 0 (Vector.ofFnM f) fun _ => True
  | 0, f, _ => by
    rw [Vector.ofFnM_zero]
    exact C.pure trivial
  | n + 1, f, h => by
    rw [Vector.ofFnM_succ]
    exact C.bind0 (ofFnM (fun i => f i.castSucc) fun i => h _) fun _ _ =>
      C.bind0 (h (Fin.last n)) fun _ _ => C.pure trivial

/-- A fold with steps of cost 0. -/
theorem foldlM {α β : Type} {f : β → α → m β} (h : ∀ b a, C.J 0 (f b a) fun _ => True)
    (l : List α) (b : β) : C.J 0 (l.foldlM f b) fun _ => True := by
  induction l generalizing b with
  | nil => exact C.pure trivial
  | cons a l ih =>
    rw [List.foldlM_cons]
    exact C.bind0 (h b a) fun b' _ => ih b'

/-- The counter search with attempts of cost at most `r` costs at most `fuel · r`, and the value
it returns is a value of an attempt. -/
theorem searchFrom {α : Type} {attempt : UInt32 → m (Option α)} {r : ℕ} {P : α → Prop}
    (h : ∀ c, C.J r (attempt c) fun o => ∀ a, o = some a → P a) (fuel : ℕ) (c : UInt32) :
    C.J (fuel * r) (BonsaiSpec.Scheme.searchFrom attempt fuel c)
      fun o => ∀ ca, o = some ca → P ca.2 := by
  induction fuel generalizing c with
  | zero => exact C.mono (C.pure (by simp)) (Nat.zero_le _) fun _ h => h
  | succ fuel ih =>
    unfold BonsaiSpec.Scheme.searchFrom
    refine C.mono (C.bind (h c) ?_) (le_of_eq (by rw [Nat.succ_mul, Nat.add_comm])) fun _ h => h
    rintro (_ | a) ha
    · exact ih _
    · dsimp only
      refine C.mono (C.pure ?_) (Nat.zero_le _) fun _ h => h
      rintro _ ⟨⟩
      exact ha a rfl

/-- The counter search with attempts that always give a value of cost at most `r` costs at most
`r`: it stops at the first attempt. -/
theorem searchFrom_some {α : Type} {attempt : UInt32 → m (Option α)} {r : ℕ} {P : α → Prop}
    (h : ∀ c, C.J r (attempt c) fun o => o.isSome ∧ ∀ a, o = some a → P a) (fuel : ℕ)
    (c : UInt32) :
    C.J r (BonsaiSpec.Scheme.searchFrom attempt fuel c) fun o => ∀ ca, o = some ca → P ca.2 := by
  cases fuel with
  | zero => exact C.mono (C.pure (by simp)) (Nat.zero_le _) fun _ h => h
  | succ fuel =>
    unfold BonsaiSpec.Scheme.searchFrom
    refine C.mono (C.bind (k := 0) (h c) ?_) le_rfl fun _ h => h
    rintro (_ | a) ⟨hs, ha⟩
    · cases hs
    · dsimp only
      refine C.pure ?_
      rintro _ ⟨⟩
      exact ha a rfl

/-- `subtree` over `n` adjacent trees of height `top`, with leaves and parents of cost 0 at the
indices of the trees. -/
theorem subtree {leaf : ℕ → m Node} {parent : ℕ → ℕ → Node → Node → m Node} (n top x : ℕ)
    (hleaf : ∀ i, i < n * 2 ^ top → C.J 0 (leaf i) fun _ => True)
    (hparent : ∀ h i L R, h < top → i < n * 2 ^ (top - (h + 1)) →
      C.J 0 (parent (h + 1) i L R) fun _ => True) :
    ∀ h i, h ≤ top → i < n * 2 ^ (top - h) →
      C.J 0 (BonsaiSpec.Scheme.subtree leaf parent x h i) fun _ => True := by
  intro h
  induction h with
  | zero =>
    intro i _ hi
    unfold BonsaiSpec.Scheme.subtree
    exact C.bind0 (hleaf i hi) fun _ _ => C.pure trivial
  | succ h ih =>
    intro i hh hi
    have hpow : 2 ^ (top - h) = 2 * 2 ^ (top - (h + 1)) := by
      rw [← Nat.pow_succ']
      congr 1
      omega
    have hlt : 2 * i + 1 < n * 2 ^ (top - h) := by
      rw [hpow, Nat.mul_left_comm]
      omega
    unfold BonsaiSpec.Scheme.subtree
    refine C.bind0 (ih (2 * i) (by omega) (by omega)) ?_
    rintro ⟨left, pathLeft⟩ -
    refine C.bind0 (ih (2 * i + 1) (by omega) hlt) ?_
    rintro ⟨right, pathRight⟩ -
    exact C.bind0 (hparent h i left right (by omega) hi) fun _ _ => C.pure trivial

/-- `prunedSubtree`: the built slice as `subtree`, and above it the derived siblings and the
parents of the leftmost nodes. A sibling is derived only at the heights from `built` to the
top. -/
theorem prunedSubtree {leaf : ℕ → m Node} {parent : ℕ → ℕ → Node → Node → m Node}
    {sibling : ℕ → m Node} (built x top : ℕ)
    (hleaf : ∀ i, i < 2 ^ built → C.J 0 (leaf i) fun _ => True)
    (hparent : ∀ h i L R, h < built → i < 2 ^ (built - (h + 1)) →
      C.J 0 (parent (h + 1) i L R) fun _ => True)
    (hsibling : ∀ h, built ≤ h → h < top → C.J 0 (sibling h) fun _ => True)
    (hspine : ∀ h L R, built ≤ h → h < top → C.J 0 (parent (h + 1) 0 L R) fun _ => True) :
    ∀ h, h ≤ top →
      C.J 0 (BonsaiSpec.Scheme.prunedSubtree leaf parent sibling built x h) fun _ => True := by
  have hslice : ∀ h, h ≤ built →
      C.J 0 (BonsaiSpec.Scheme.subtree leaf parent x h 0) fun _ => True := by
    intro h hh
    exact C.subtree 1 built x (fun i hi => hleaf i (by omega))
      (fun h i L R hh hi => hparent h i L R hh (by omega)) h 0 hh
      (by have := Nat.two_pow_pos (built - h); omega)
  intro h
  induction h with
  | zero =>
    intro _
    unfold BonsaiSpec.Scheme.prunedSubtree
    exact hslice 0 (Nat.zero_le _)
  | succ h ih =>
    intro hh
    unfold BonsaiSpec.Scheme.prunedSubtree
    split
    · rename_i hle
      exact hslice (h + 1) hle
    · rename_i hgt
      refine C.bind0 (ih (by omega)) ?_
      rintro ⟨left, path⟩ -
      refine C.bind0 (hsibling h (by omega) (by omega)) fun right _ => ?_
      exact C.bind0 (hspine h left right (by omega) (by omega)) fun _ _ => C.pure trivial

end Cost

/-! ## Transformers -/

section Transformers

variable {m : Type → Type} [Monad m] [LawfulMonad m]

/-- The judgement on a state transformer: from every state. -/
def Cost.stateT {σ : Type} (C : Cost m) : Cost (StateT σ m) where
  J n x post := ∀ s, C.J n (x.run s) fun p => post p.1
  pure h s := by
    rw [StateT.run_pure]
    exact C.pure h
  bind hx hf s := by
    rw [StateT.run_bind]
    exact C.bind (hx s) fun p hp => hf p.1 hp p.2
  mono h hn hQ s := C.mono (h s) hn fun p hp => hQ p.1 hp

/-- The judgement on a writer transformer: on its run. -/
def Cost.writerT {ω : Type} [EmptyCollection ω] [Append ω] (C : Cost m) : Cost (WriterT ω m) where
  J n x post := C.J n x.run fun p => post p.1
  pure h := C.pure h
  bind {_ _ x f n k Q R} hx hf := by
    show C.J (n + k) (x.run >>= fun p => Prod.map id (p.2 ++ ·) <$> (f p.1).run) _
    exact C.bind hx fun p hp => C.map (hf p.1 hp) fun _ h => h
  mono h hn hQ := C.mono h hn fun p hp => hQ p.1 hp

omit [LawfulMonad m] in
/-- The judgement of a computation of `m` lifted to the state transformer. -/
theorem Cost.stateT_liftM {σ α : Type} (C : Cost m) {x : m α} {n : ℕ} {Q : α → Prop}
    (h : C.J n x Q) : (C.stateT (σ := σ)).J n (liftM x : StateT σ m α) Q := fun s => by
  show C.J n ((liftM x : StateT σ m α).run s) _
  rw [show (liftM x : StateT σ m α).run s = (x >>= fun a => Pure.pure (a, s)) from rfl]
  exact C.bind0 h fun a ha => C.pure (a := (a, s)) ha

end Transformers

/-! ## Simulation of an adversary -/

section Simulate

variable {m : Type → Type} [Monad m] [LawfulMonad m] {ι : Type} {spec : OracleSpec ι}

/-- **A handler that answers each counted query at cost at most `c`**, and every other query at
cost 0, runs a computation with at most `k` counted queries at cost at most `k · c`. -/
theorem Cost.simulateQ (C : Cost m) (impl : QueryImpl spec m) (p : ι → Prop) [DecidablePred p]
    (c : ℕ) (hp : ∀ t, p t → C.J c (impl t) fun _ => True)
    (hnp : ∀ t, ¬ p t → C.J 0 (impl t) fun _ => True) {α : Type} (oa : OracleComp spec α) :
    ∀ k, IsQueryBoundP oa p k → C.J (k * c) (_root_.simulateQ impl oa) fun _ => True := by
  induction oa using OracleComp.inductionOn with
  | pure x =>
    intro k _
    rw [simulateQ_pure]
    exact C.mono (C.pure trivial) (Nat.zero_le _) fun _ h => h
  | query_bind t f ih =>
    intro k h
    rw [isQueryBoundP_query_bind_iff] at h
    rw [simulateQ_bind, simulateQ_spec_query]
    by_cases ht : p t
    · obtain ⟨k', rfl⟩ := Nat.exists_eq_add_one_of_ne_zero
        (Nat.pos_iff_ne_zero.1 (h.1.resolve_left (not_not.2 ht)))
      have hk : ∀ u, IsQueryBoundP (f u) p k' := fun u => by
        have := h.2 u
        rwa [ite_eq_left_of_eq_true _ _ (eq_true ht), Nat.add_sub_cancel] at this
      refine C.mono (C.bind (hp t ht) fun u _ => ih u k' (hk u)) ?_ fun _ h => h
      rw [Nat.add_mul, one_mul, Nat.add_comm]
    · have hk : ∀ u, IsQueryBoundP (f u) p k := fun u => by
        have := h.2 u
        rwa [ite_eq_right_of_eq_false _ _ (eq_false ht)] at this
      exact C.mono (C.bind (hnp t ht) fun u _ => ih u k (hk u)) (le_of_eq (Nat.zero_add _))
        fun _ h => h

/-- Every computation has no query that satisfies `False`. -/
theorem isQueryBoundP_false {α : Type} (oa : OracleComp spec α) :
    IsQueryBoundP oa (fun _ => False) 0 := by
  induction oa using OracleComp.inductionOn with
  | pure a => exact isQueryBoundP_pure _ _ _
  | query_bind t k ih =>
    rw [isQueryBoundP_query_bind_iff]
    refine ⟨Or.inl id, fun u => ?_⟩
    rw [ite_eq_right_of_eq_false _ _ (eq_false id)]
    exact ih u

end Simulate

/-! ## The calls of the honest signer -/

/-- The secrets of the hypertree: the 53 secrets of a key of the hypertree, and the FORS secrets
of a position of layer 0. -/
def IsHtSecret (A : Address) : Prop :=
  (∃ (p : Position) (i : ℕ), InHypertree p ∧ i < 53 ∧ A = p.otsSecret i) ∨
    ∃ (J : UInt32) (x : ℕ), x < 18 * 2 ^ forsHeight ∧ A = (position 0 J).forsSecret x

/-- The number of randomizer candidates that the search of a key tries at most: the first for a
custody key, which accepts every position, and the fuel `2^32` of the search for a regular
key. -/
def randomizerQueries : Mode → ℕ
  | .custody => 1
  | .regular => 2 ^ 32

section Signer

variable {m : Type → Type} [Monad m] [LawfulMonad m]

/-- **The calls of the honest signer and their costs**: 0 at every call that the signer makes
with the seeds `k`, and at most `r` at a randomizer. -/
structure Calls (C : Cost m) (Hs : Hashes m) (k : Seeds) (r : ℕ) : Prop where
  /-- F at a chain step. -/
  chainStep : ∀ (p : Position) (i s : ℕ) (X : Node),
    C.J 0 (Hs.F k.S (p.chainStep i s) X) fun _ => True
  /-- F at a FORS leaf. -/
  forsLeaf : ∀ (p : Position) (x : ℕ) (X : Node),
    C.J 0 (Hs.F k.S (p.forsNode 0 x) X) fun _ => True
  /-- F at a secret of the hypertree. -/
  secret : ∀ A, IsHtSecret A → C.J 0 (Hs.F k.S A k.skSeed) fun _ => True
  /-- The digit hash. -/
  roleG : ∀ (A : Address) (V : Node) (c : UInt32), C.J 0 (Hs.G k.S A V c) fun _ => True
  /-- H. -/
  roleH : ∀ (A : Address) (L R : Node), C.J 0 (Hs.H k.S A L R) fun _ => True
  /-- T. -/
  roleT : ∀ (A : Address) (X : Array Node), C.J 0 (Hs.T k.S A X) fun _ => True
  /-- The first digest stage. -/
  roleI : ∀ (R : Node) (pk : PublicKey) (M : Bytes), C.J 0 (Hs.I R pk M) fun _ => True
  /-- The digest. -/
  roleD : ∀ (R : Node) (digestI : Vector UInt8 64), C.J 0 (Hs.D R k.S digestI) fun _ => True
  /-- A derived sibling of a built tree of a regular key. -/
  sibling : ∀ A, k.mode = .regular → IsSibAddr A → C.J 0 (Hs.sibling k.skPrf k.S A) fun _ => True
  /-- A randomizer. -/
  randomizer : ∀ (M : Bytes) (c : UInt32), C.J r (Hs.randomizer k.skPrf k.S M c) fun _ => True

variable {C : Cost m} {Hs : Hashes m} {k : Seeds} {r : ℕ} (hc : Calls C Hs k r)
include hc

omit [LawfulMonad m] in
theorem cost_otsChainValue (p : Position) (hp : InHypertree p) (i s : ℕ) (hi : i < 53) :
    C.J 0 (otsChainValue Hs k p i s) fun _ => True := by
  unfold otsChainValue BonsaiSpec.Scheme.otsSecret
  refine C.bind0 (hc.secret _ (.inl ⟨p, i, hp, hi, rfl⟩)) fun X _ => ?_
  unfold chain
  exact C.foldlM (fun _ s => hc.chainStep p i s _) _ _

theorem cost_otsLeaf (p : Position) (hp : InHypertree p) :
    C.J 0 (otsLeaf Hs k p) fun _ => True := by
  unfold BonsaiSpec.Scheme.otsLeaf
  refine C.bind0 (C.ofFnM _ fun i : Fin 53 => cost_otsChainValue hc p hp i _ i.isLt) fun _ _ => ?_
  unfold otsPublicKey
  exact hc.roleT _ _

/-- The tree of `p`, a tree of the hypertree, with its siblings of cost 0. -/
theorem cost_xmssTree (p : Position) (hp : InTree p)
    (hsib : ∀ h, builtHeight k.mode p.layer ≤ h → h < height p.layer →
      C.J 0 (Hs.sibling k.skPrf k.S (p.treeNode h 1)) fun _ => True) :
    C.J 0 (xmssTree Hs k p) fun _ => True := by
  refine C.prunedSubtree _ _ (height p.layer) (fun i hi => ?_) (fun h i L R _ _ => ?_)
    (fun h hb ht => hsib h hb ht) (fun h L R _ _ => ?_) (height p.layer) le_rfl
  · exact cost_otsLeaf hc _ (inHypertree_leaf k.mode p hp i hi)
  · exact hc.roleH _ _ _
  · exact hc.roleH _ _ _

omit [LawfulMonad m] in
/-- The siblings of the tree of the position at layer `ℓ` on the path of an accepted position
are derived siblings of built trees. -/
theorem sib_pathPos (J : UInt32) (hJ : acceptsPosition k.mode J = true) (ℓ : Fin 3) (h : ℕ)
    (hb : builtHeight k.mode (pathPos J ℓ).layer ≤ h) (ht : h < height (pathPos J ℓ).layer) :
    C.J 0 (Hs.sibling k.skPrf k.S ((pathPos J ℓ).treeNode h 1)) fun _ => True := by
  rw [pathPos_layer] at hb ht
  cases hm : k.mode with
  | custody =>
    rw [hm] at hb
    exact absurd ht (not_lt.mpr hb)
  | regular =>
    rw [hm] at hb hJ
    refine hc.sibling _ hm ⟨J, ℓ, h, fun ℓ' _ => ?_, hb, ht, rfl⟩
    have := acceptsPosition_leaf_lt .regular J hJ ℓ'
    simpa [builtHeight] using this

/-- **The root of the top tree costs 0**: key generation. -/
theorem cost_xmssRoot_top : C.J 0 (xmssRoot Hs k 2 0) fun _ => True := by
  unfold xmssRoot
  refine C.map (cost_xmssTree hc _ (by show (0 : UInt32).toNat < 2 ^ 0; decide)
    fun h hb ht => ?_) fun _ _ => trivial
  have e : ({ layer := 2, tree := 0, leaf := 0 } : Position).treeNode h 1 =
      (pathPos 0 2).treeNode h 1 :=
    treeNode_congr (by simp) (pathPos_two_tree 0).symm h 1
  rw [e]
  cases hm : k.mode with
  | custody =>
    rw [hm] at hb
    exact absurd ht (not_lt.mpr hb)
  | regular =>
    rw [hm] at hb
    exact hc.sibling _ hm ⟨0, 2, h, fun ℓ' h2 => absurd h2 (by revert ℓ'; decide), hb, ht, rfl⟩

omit [LawfulMonad m] in
theorem cost_forsTree (J : UInt32) {t : ℕ} (ht : t < 18) (index : ℕ) :
    C.J 0 (forsTree Hs k (position 0 J) t index) fun _ => True := by
  refine C.subtree 18 forsHeight index ?_ ?_ forsHeight t le_rfl (by omega)
  · intro x hx
    unfold BonsaiSpec.Scheme.forsSecret
    refine C.bind0 (hc.secret _ (.inr ⟨J, x, hx, rfl⟩)) fun _ _ => ?_
    unfold forsLeaf
    exact hc.forsLeaf _ _ _
  · intro h i L R _ _
    exact hc.roleH _ _ _

theorem cost_forsSign (J : UInt32) (indices : Vector ℕ 18)
    (hi : ∀ t : Fin 18, indices[t] < 2 ^ forsHeight) :
    C.J 0 (forsSign Hs k (position 0 J) indices) fun _ => True := by
  unfold forsSign
  refine C.bind0 (C.ofFnM _ fun t => ?_) fun trees _ => ?_
  · refine C.bind0 (cost_forsTree hc J t.isLt _) ?_
    rintro ⟨root, path⟩ -
    unfold BonsaiSpec.Scheme.forsSecret
    have hx : 2 ^ forsHeight * t + indices[t] < 18 * 2 ^ forsHeight := by
      have := hi t
      have := t.isLt
      have h18 : 2 ^ forsHeight * (t : ℕ) + 2 ^ forsHeight ≤ 18 * 2 ^ forsHeight := by
        rw [Nat.mul_comm, ← Nat.succ_mul]
        exact Nat.mul_le_mul_right _ this
      omega
    exact C.bind0 (hc.secret _ (.inr ⟨J, _, hx, rfl⟩)) fun _ _ => C.pure trivial
  · unfold forsPublicKey
    exact C.bind0 (hc.roleT _ _) fun _ _ => C.pure trivial

omit [LawfulMonad m] in
theorem cost_otsCounter (p : Position) (V : Node) :
    C.J 0 (otsCounter Hs k.S p V) fun _ => True := by
  have h := C.searchFrom (r := 0) (P := fun _ => True) (attempt := otsAttempt Hs k.S p V)
    (fun c => by
      unfold otsAttempt digitHash
      exact C.bind0 (hc.roleG _ _ _) fun _ _ => C.pure fun _ _ => trivial) (2 ^ 32) 0
  exact C.triv h

theorem cost_otsSign (p : Position) (hp : InHypertree p) (V : Node) :
    C.J 0 (otsSign Hs k p V) fun _ => True := by
  unfold otsSign
  refine C.bind0 (cost_otsCounter hc p V) ?_
  rintro (_ | ⟨counter, d⟩) -
  · exact C.pure trivial
  · exact C.bind0 (C.ofFnM _ fun i : Fin 53 => cost_otsChainValue hc p hp i _ i.isLt)
      fun _ _ => C.pure trivial

theorem cost_xmssSign (J : UInt32) (hJ : acceptsPosition k.mode J = true) (ℓ : Fin 3) (V : Node) :
    C.J 0 (xmssSign Hs k (pathPos J ℓ) V) fun _ => True := by
  unfold xmssSign
  refine C.bind0 (cost_otsSign hc _ (inHypertree_pathPos J ℓ) V) ?_
  rintro (_ | ⟨counter, chains⟩) -
  · exact C.pure trivial
  · refine C.bind0 (cost_xmssTree hc _ (inHypertree_pathPos J ℓ).1
      (sib_pathPos hc J hJ ℓ)) ?_
    rintro ⟨root, path⟩ -
    exact C.pure trivial

omit [LawfulMonad m] in
/-- A randomizer candidate costs at most `r`, and the digest of a candidate that it returns has
an accepted position. -/
theorem cost_randomizerCandidate (sk : SecretKey) (hk : sk.toSeeds = k) (M : Bytes) (c : UInt32) :
    C.J r (randomizerCandidate Hs sk M c) fun o =>
      (sk.mode = .custody → o.isSome) ∧
        ∀ a, o = some a → acceptsPosition sk.mode (positionJ a.2) = true := by
  subst hk
  unfold randomizerCandidate messageDigest
  refine C.mono (C.bind (hc.randomizer M c) fun R _ => ?_) (le_of_eq (Nat.add_zero _))
    fun _ h => h
  refine C.bind0 (C.bind0 (hc.roleI _ _ _) fun _ _ => hc.roleD _ _) fun D _ => C.pure ?_
  refine ⟨fun hm => ?_, fun a ha => ?_⟩
  · simp [hm, acceptsPosition]
  · split at ha
    · cases ha
      assumption
    · cases ha

omit [LawfulMonad m] in
/-- **The randomizer search costs at most `randomizerQueries mode · r`**, and the digest that it
returns has an accepted position. -/
theorem cost_findRandomizer (sk : SecretKey) (hk : sk.toSeeds = k) (M : Bytes) :
    C.J (randomizerQueries sk.mode * r) (findRandomizer Hs sk M) fun o =>
      ∀ a, o = some a → acceptsPosition sk.mode (positionJ a.2.2) = true := by
  unfold findRandomizer smallestCounter
  cases hm : sk.mode with
  | custody =>
    refine C.mono (C.searchFrom_some (fun c => C.mono (cost_randomizerCandidate hc sk hk M c)
      le_rfl fun o h => ⟨h.1 hm, h.2⟩) _ _) (le_of_eq (Nat.one_mul _).symm) fun o h a ha => ?_
    rw [← hm]
    exact h a ha
  | regular =>
    refine C.mono (C.searchFrom (fun c => C.mono (cost_randomizerCandidate hc sk hk M c)
      le_rfl fun o h => h.2) _ _) le_rfl fun o h a ha => ?_
    rw [← hm]
    exact h a ha

/-- **Signing costs at most `randomizerQueries mode · r`.** -/
theorem cost_signMessageWithContext (sk : SecretKey) (hk : sk.toSeeds = k) (M : Bytes) :
    C.J (randomizerQueries sk.mode * r) (signMessageWithContext Hs sk M) fun _ => True := by
  have hmode : sk.mode = k.mode := by rw [← hk]
  unfold signMessageWithContext
  refine C.bind0 (cost_findRandomizer hc sk hk M) ?_
  rintro (_ | ⟨rc, R, D⟩) hacc
  · exact C.pure trivial
  have hJ : acceptsPosition k.mode (positionJ D) = true := by
    rw [← hmode]
    exact hacc (rc, R, D) rfl
  rw [hk]
  refine C.bind0 (cost_forsSign hc _ _ (forsIndices_lt D)) ?_
  rintro ⟨V0, fors⟩ -
  refine C.bind0 (cost_xmssSign hc _ hJ 0 _) ?_
  rintro (_ | ⟨layer0, V1⟩) -
  · exact C.pure trivial
  refine C.bind0 (cost_xmssSign hc _ hJ 1 _) ?_
  rintro (_ | ⟨layer1, V2⟩) -
  · exact C.pure trivial
  refine C.bind0 (cost_xmssSign hc _ hJ 2 _) ?_
  rintro (_ | ⟨layer2, V3⟩) -
  · exact C.pure trivial
  exact C.pure trivial

/-- **The signer on a message with its context costs at most `randomizerQueries mode · r`.** -/
theorem cost_signMsg (sk : SecretKey) (hk : sk.toSeeds = k) (M : Bytes) :
    C.J (randomizerQueries sk.mode * r) (signMsg Hs sk M) fun _ => True := by
  unfold signMsg
  exact C.bind0 (cost_signMessageWithContext hc sk hk M) fun _ _ => C.pure trivial

end Signer

end BonsaiProof.StandardModel.Queries
