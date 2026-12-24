import BonsaiProof.Scheme.Calls

/-!
# Honest calls are evaluated by the honest structure

For an arbitrary hash family `H : Hashes Id`, every honest call that the collision events name on
the path of a position `J` is among the evaluations of `structureAt` with the logging hashes.
There is no oracle and no probability.

The auxiliary definitions and lemmas are in the namespace `HonestTrace`.

- The statements use `Runs x a P` of `BonsaiProof/Scheme/Logged.lean`: from every log, the
  computation `x` over the logging hashes returns `a` and appends evaluations, among them the point
  of every call of `P`. The lemmas `runs_subtree`, `runs_prunedSubtree`, `runs_searchFrom`,
  `runs_otsLeaf`, `runs_xmssTree`, `runs_forsSign`, `runs_signedNode` and `runs_otsCounter` state it
  for the functions of the specification, with the value in the monad `Id` as `a`.
- `OtsCalls`, `TreeCalls`, `ForsCalls`: the calls of one one-time key, of one tree as `xmssTree`
  builds it, and of one FORS instance. `StructureCalls` is their union on the path of `J`, with
  the digit hash at the counter that each search returns, and `runs_structureAt` says that
  `structureAt` evaluates them.
- `path_evaluated`: the calls of `PathCall` are evaluated, in either mode.
- `digit_evaluated`: the search of each one-time key on the path evaluates the digit hash at the
  counter it returns.
-/

namespace BonsaiProof.Scheme

open BonsaiSpec.Scheme BonsaiProof.Generic

namespace HonestTrace

/-! ## Merkle trees -/

section Trees

variable {leafL : ℕ → StateT (Array Query) Id Node} {leaf : ℕ → Id Node}
  {parentL : ℕ → ℕ → Node → Node → StateT (Array Query) Id Node}
  {parent : ℕ → ℕ → Node → Node → Id Node}
  {siblingL : ℕ → StateT (Array Query) Id Node} {sibling : ℕ → Id Node}
  {PL : ℕ → Call → Prop} {PP : ℕ → ℕ → Node → Node → Call → Prop}

/-- `subtree` at height `h` and index `i` evaluates the calls of every leaf below that node, and
the call of every parent at or below it on the two nodes of the full tree that are its
children. A node at height `h'` and index `j` is below the node if `j / 2^(h − h') = i`. -/
theorem runs_subtree (hleaf : ∀ i, Runs (leafL i) (leaf i).run (PL i))
    (hparent : ∀ h i L R, Runs (parentL h i L R) (parent h i L R).run (PP h i L R))
    (x h i : ℕ) :
    Runs (subtree leafL parentL x h i) (subtree leaf parent x h i).run
      (fun c => (∃ j, j / 2 ^ h = i ∧ PL j c) ∨
        ∃ h' j, h' < h ∧ j / 2 ^ (h - (h' + 1)) = i ∧
          PP (h' + 1) j
            (MerkleExtraction.node (fun i => (leaf i).run) (fun h i L R => (parent h i L R).run) h'
              (2 * j))
            (MerkleExtraction.node (fun i => (leaf i).run) (fun h i L R => (parent h i L R).run) h'
              (2 * j + 1)) c) := by
  induction h generalizing i with
  | zero =>
    refine (hleaf i).bind_pure.mono ?_
    rintro c (⟨j, hj, hc⟩ | ⟨h', j, hlt, -⟩)
    · rw [Nat.pow_zero, Nat.div_one] at hj
      exact hj ▸ hc
    · omega
  | succ h ih =>
    rw [SpecLemmas.subtree_succ, SpecLemmas.subtree_succ]
    refine ((ih (2 * i)).bind ((ih (2 * i + 1)).bind (hparent (h + 1) i _ _).bind_pure)).mono ?_
    rintro c (⟨j, hj, hc⟩ | ⟨h', j, hlt, hj, hc⟩)
    · rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul] at hj
      have : j / 2 ^ h = 2 * i ∨ j / 2 ^ h = 2 * i + 1 := by omega
      rcases this with e | e
      · exact Or.inl (Or.inl ⟨j, e, hc⟩)
      · exact Or.inr (Or.inl (Or.inl ⟨j, e, hc⟩))
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with hlt' | rfl
      · rw [show h + 1 - (h' + 1) = (h - (h' + 1)) + 1 by omega, Nat.pow_succ,
          ← Nat.div_div_eq_div_mul] at hj
        have : j / 2 ^ (h - (h' + 1)) = 2 * i ∨ j / 2 ^ (h - (h' + 1)) = 2 * i + 1 := by omega
        rcases this with e | e
        · exact Or.inl (Or.inr ⟨h', j, hlt', e, hc⟩)
        · exact Or.inr (Or.inl (Or.inr ⟨h', j, hlt', e, hc⟩))
      · rw [Nat.sub_self, Nat.pow_zero, Nat.div_one] at hj
        subst hj
        refine Or.inr (Or.inr ?_)
        rw [SpecLemmas.subtree_fst, SpecLemmas.subtree_fst]
        exact hc

/-- `prunedSubtree` evaluates the calls of the built leaves, the call of every parent of the
built slice, and above the slice the call of each leftmost parent on the leftmost node below it
and the sibling. -/
theorem runs_prunedSubtree (hleaf : ∀ i, Runs (leafL i) (leaf i).run (PL i))
    (hparent : ∀ h i L R, Runs (parentL h i L R) (parent h i L R).run (PP h i L R))
    (hsibling : ∀ h, Runs (siblingL h) (sibling h).run (fun _ => False)) (built x h : ℕ) :
    Runs (prunedSubtree leafL parentL siblingL built x h)
      (prunedSubtree leaf parent sibling built x h).run
      (fun c => (∃ j, j < 2 ^ min h built ∧ PL j c) ∨
        (∃ h' j, h' < min h built ∧ j < 2 ^ (min h built - (h' + 1)) ∧
          PP (h' + 1) j
            (MerkleExtraction.node (fun i => (leaf i).run) (fun h i L R => (parent h i L R).run) h'
              (2 * j))
            (MerkleExtraction.node (fun i => (leaf i).run) (fun h i L R => (parent h i L R).run) h'
              (2 * j + 1)) c) ∨
        ∃ h', built ≤ h' ∧ h' < h ∧
          PP (h' + 1) 0
            (PrunedExtraction.spine (fun i => (leaf i).run) (fun h i L R => (parent h i L R).run)
              (fun h => (sibling h).run) built h')
            (sibling h').run c) := by
  have low : ∀ h, h ≤ built → Runs (prunedSubtree leafL parentL siblingL built x h)
      (prunedSubtree leaf parent sibling built x h).run
      (fun c => (∃ j, j < 2 ^ min h built ∧ PL j c) ∨
        (∃ h' j, h' < min h built ∧ j < 2 ^ (min h built - (h' + 1)) ∧
          PP (h' + 1) j
            (MerkleExtraction.node (fun i => (leaf i).run) (fun h i L R => (parent h i L R).run) h'
              (2 * j))
            (MerkleExtraction.node (fun i => (leaf i).run) (fun h i L R => (parent h i L R).run) h'
              (2 * j + 1)) c) ∨
        ∃ h', built ≤ h' ∧ h' < h ∧
          PP (h' + 1) 0
            (PrunedExtraction.spine (fun i => (leaf i).run) (fun h i L R => (parent h i L R).run)
              (fun h => (sibling h).run) built h')
            (sibling h').run c) := by
    intro h hle
    rw [SpecLemmas.prunedSubtree_of_le _ _ _ _ _ hle, SpecLemmas.prunedSubtree_of_le _ _ _ _ _ hle,
      Nat.min_eq_left hle]
    refine (runs_subtree hleaf hparent x h 0).mono ?_
    rintro c (⟨j, hj, hc⟩ | ⟨h', j, hlt, hj, hc⟩ | ⟨h', h₁, h₂, -⟩)
    · exact Or.inl ⟨j, Nat.div_eq_of_lt hj, hc⟩
    · exact Or.inr ⟨h', j, hlt, Nat.div_eq_of_lt hj, hc⟩
    · omega
  induction h with
  | zero => exact low 0 (Nat.zero_le _)
  | succ h ih =>
    rcases Nat.lt_or_ge h built with hlt | hge
    · exact low (h + 1) hlt
    · rw [SpecLemmas.prunedSubtree_succ _ _ _ _ _ hge, SpecLemmas.prunedSubtree_succ _ _ _ _ _ hge,
        Nat.min_eq_right (Nat.le_succ_of_le hge)]
      rw [Nat.min_eq_right hge] at ih
      refine (ih.bind ((hsibling h).bind (hparent (h + 1) 0 _ _).bind_pure)).mono ?_
      rintro c (hc | hc | ⟨h', h₁, h₂, hc⟩)
      · exact Or.inl (Or.inl hc)
      · exact Or.inl (Or.inr (Or.inl hc))
      · rcases Nat.lt_succ_iff_lt_or_eq.mp h₂ with hlt' | rfl
        · exact Or.inl (Or.inr (Or.inr ⟨h', h₁, hlt', hc⟩))
        · refine Or.inr (Or.inr ?_)
          rw [SpecLemmas.prunedSubtree_fst]
          exact hc

end Trees

/-! ## Counter searches -/

/-- A search that returns a counter evaluates the calls of the attempt at that counter. -/
theorem runs_searchFrom {α : Type} {attemptL : UInt32 → StateT (Array Query) Id (Option α)}
    {attempt : UInt32 → Id (Option α)} {P : UInt32 → Call → Prop}
    (h : ∀ c, Runs (attemptL c) (attempt c).run (P c)) (fuel : ℕ) (start : UInt32) :
    Runs (searchFrom attemptL fuel start) (searchFrom attempt fuel start).run
      (fun q => ∃ c r, (searchFrom attempt fuel start).run = some (c, r) ∧ P c q) := by
  induction fuel generalizing start with
  | zero =>
    refine (Runs.pure none).mono ?_
    rintro q ⟨c, r, hc, -⟩
    cases hc
  | succ fuel ih =>
    cases hstart : (attempt start).run with
    | none =>
      have hv : (searchFrom attempt (fuel + 1) start).run =
          (searchFrom attempt fuel (start + 1)).run := by
        simp only [searchFrom, Id.run_bind]
        rw [hstart]
      rw [hv]
      exact (((h start).val hstart).bind (ih (start + 1))).mono (fun _ hq => Or.inr hq)
    | some r =>
      have hv : (searchFrom attempt (fuel + 1) start).run = some (start, r) := by
        simp only [searchFrom, Id.run_bind]
        rw [hstart]
        rfl
      rw [hv]
      refine Runs.mono (Runs.bind (Q := fun _ => False) ((h start).val hstart) ?_) ?_
      · exact Runs.pure _
      rintro q ⟨c, r', hc, hq⟩
      cases hc
      exact Or.inl hq

/-! ## One-time keys -/

section Structure

variable (H : Hashes Id) (k : Seeds)

/-- The calls of T and of the chain steps of the one-time key at `p`: its public key from the
honest chain ends, and every step of every chain on the honest value at that step. -/
def OtsCalls (p : Position) (c : Call) : Prop :=
  c = .T k.S p.otsPublicKey (Honest.chainEnds H k p).toArray ∨
    ∃ i : Fin 53, ∃ s, s < chainSteps ∧
      c = .F k.S (p.chainStep i s) (Honest.chainValue H k p i s)

/-- `otsChainValue` under logging evaluates the steps below the step it returns. -/
theorem runs_otsChainValue (p : Position) (i n : ℕ) :
    Runs (otsChainValue H.logging k p i n) (otsChainValue H k p i n).run
      (fun c => ∃ s, s < n ∧ c = .F k.S (p.chainStep i s) (Honest.chainValue H k p i s)) :=
  ((runs_F H k.S (p.otsSecret i) k.skSeed).bind (runs_chain H k.S p i _ 0 n)).mono
    (fun _ ⟨s, hs, hc⟩ => Or.inr ⟨s, Nat.zero_le s, hs, hc⟩)

/-- `otsLeaf` under logging evaluates the calls of the one-time key. -/
theorem runs_otsLeaf (p : Position) :
    Runs (BonsaiSpec.Scheme.otsLeaf H.logging k p) (BonsaiSpec.Scheme.otsLeaf H k p).run
      (OtsCalls H k p) := by
  refine ((Runs.ofFnM_run fun i : Fin 53 => runs_otsChainValue H k p i chainSteps).bind
    (runs_T H k.S p.otsPublicKey _)).mono ?_
  rintro c (rfl | ⟨i, s, hs, rfl⟩)
  · right
    show Call.T _ _ _ = Call.T _ _ _
    rw [Vector.idRun_ofFnM]
    rfl
  · exact Or.inl ⟨i, s, hs, rfl⟩

/-! ## Trees -/

/-- Below the built height, an honest tree value is the node of the full tree over the one-time
public keys. -/
theorem treeNode_of_lt (p : Position) {h : ℕ} (hh : h < builtHeight k.mode p.layer) (i : ℕ) :
    Honest.treeNode H k p h i =
      MerkleExtraction.node
        (fun i => (BonsaiSpec.Scheme.otsLeaf H k { p with leaf := i.toUInt32 }).run)
        (fun h i L R => (treeParent H k.S p h i L R).run) h i :=
  PrunedExtraction.prunedNode_of_le _ _ _ _ (Nat.le_of_lt hh) (Or.inr hh)

/-- The calls of the tree of `p` as `xmssTree` builds it: the calls of the one-time keys of the
built slice, H at every node of the built slice above the leaves, and above the slice H at the
leftmost node of each height, on the leftmost node below and the derived sibling. The payloads
are the honest values. For a custody key the built slice is the tree. -/
def TreeCalls (p : Position) (c : Call) : Prop :=
  (∃ j, j < 2 ^ builtHeight k.mode p.layer ∧ OtsCalls H k { p with leaf := j.toUInt32 } c) ∨
  (∃ h j, h < builtHeight k.mode p.layer ∧ j < 2 ^ (builtHeight k.mode p.layer - (h + 1)) ∧
    c = .H k.S (p.treeNode (h + 1) j) (Honest.treeNode H k p h (2 * j))
      (Honest.treeNode H k p h (2 * j + 1))) ∨
  ∃ h, builtHeight k.mode p.layer ≤ h ∧ h < height p.layer ∧
    c = .H k.S (p.treeNode (h + 1) 0) (Honest.treeNode H k p h 0) (Honest.treeNode H k p h 1)

/-- `xmssTree` under logging evaluates the calls of the tree, in either mode. -/
theorem runs_xmssTree (p : Position) :
    Runs (xmssTree H.logging k p) (xmssTree H k p).run (TreeCalls H k p) := by
  have h := runs_prunedSubtree
    (PL := fun j => OtsCalls H k { p with leaf := j.toUInt32 })
    (PP := fun h i L R c => c = .H k.S (p.treeNode h i) L R)
    (fun j => runs_otsLeaf H k { p with leaf := j.toUInt32 })
    (fun h i L R => runs_H H k.S (p.treeNode h i) L R)
    (fun h => runs_sibling H k.skPrf k.S (p.treeNode h 1))
    (builtHeight k.mode p.layer) p.leaf.toNat (height p.layer)
  rw [Nat.min_eq_right (builtHeight_le k.mode p.layer)] at h
  refine h.mono ?_
  rintro c (hc | ⟨h, j, hh, hj, rfl⟩ | ⟨h, h₁, h₂, rfl⟩)
  · exact Or.inl hc
  · exact Or.inr (Or.inl ⟨h, j, hh, hj, congrArg₂ (Call.H k.S (p.treeNode (h + 1) j))
      (treeNode_of_lt H k p hh _) (treeNode_of_lt H k p hh _)⟩)
  · exact Or.inr (Or.inr ⟨h, h₁, h₂, congrArg₂ (Call.H k.S (p.treeNode (h + 1) 0))
      (PrunedExtraction.prunedNode_zero _ _ _ _ _) (Honest.treeNode_one_of_le H k p h₁)⟩)

/-- `xmssRoot` under logging returns the root of the tree. -/
theorem runs_xmssRoot (layer : Fin 3) (tree : UInt32) :
    Runs (xmssRoot H.logging k layer tree) (xmssRoot H k layer tree).run (fun _ => False) :=
  ((runs_xmssTree H k { layer, tree, leaf := 0 }).map Prod.fst).mono (fun _ hc => False.elim hc)

/-! ## FORS -/

/-- The calls of the FORS instance at `p`: F at every leaf on the honest secret, H at every node
above the leaves on the honest children, and T on the eighteen honest roots. -/
def ForsCalls (p : Position) (c : Call) : Prop :=
  (∃ x, x < 18 * 2 ^ forsHeight ∧
    c = .F k.S (p.forsNode 0 x) (Honest.forsSecret H k p x)) ∨
  (∃ h i, h < forsHeight ∧ i < 18 * 2 ^ (forsHeight - (h + 1)) ∧
    c = .H k.S (p.forsNode (h + 1) i) (Honest.forsNode H k p h (2 * i))
      (Honest.forsNode H k p h (2 * i + 1))) ∨
  c = .T k.S p.forsRoots (Honest.forsRoots H k p).toArray

/-- A FORS leaf under logging evaluates F on the honest secret. -/
theorem runs_forsLeaf (p : Position) (x : ℕ) :
    Runs (forsSecret H.logging k p x >>= fun secret => forsLeaf H.logging k.S p x secret)
      (forsSecret H k p x >>= fun secret => forsLeaf H k.S p x secret).run
      (fun c => c = .F k.S (p.forsNode 0 x) (Honest.forsSecret H k p x)) :=
  ((runs_F H k.S (p.forsSecret x) k.skSeed).bind (runs_F H k.S (p.forsNode 0 x) _)).mono
    (fun _ hc => Or.inr hc)

/-- `forsTree` under logging evaluates F at the leaves and H at the nodes of tree `t`. -/
theorem runs_forsTree (p : Position) (t index : ℕ) :
    Runs (forsTree H.logging k p t index) (forsTree H k p t index).run
      (fun c =>
        (∃ x, x / 2 ^ forsHeight = t ∧
          c = .F k.S (p.forsNode 0 x) (Honest.forsSecret H k p x)) ∨
        ∃ h i, h < forsHeight ∧ i / 2 ^ (forsHeight - (h + 1)) = t ∧
          c = .H k.S (p.forsNode (h + 1) i) (Honest.forsNode H k p h (2 * i))
            (Honest.forsNode H k p h (2 * i + 1))) :=
  runs_subtree
    (PL := fun x c => c = .F k.S (p.forsNode 0 x) (Honest.forsSecret H k p x))
    (PP := fun h i L R c => c = .H k.S (p.forsNode h i) L R)
    (fun x => runs_forsLeaf H k p x) (fun h i L R => runs_H H k.S (p.forsNode h i) L R)
    index forsHeight t

/-- `forsSign` as a sequence of binds. -/
theorem forsSign_eq {m : Type → Type} [Monad m] (H : Hashes m) (k : Seeds) (p : Position)
    (indices : Vector ℕ 18) :
    forsSign H k p indices =
      Vector.ofFnM (fun t : Fin 18 =>
        forsTree H k p t indices[t] >>= fun tree =>
        forsSecret H k p (2 ^ forsHeight * t + indices[t]) >>= fun secret =>
        pure (tree.1, ({ secret, path := tree.2 } : ForsProof))) >>= fun trees =>
      forsPublicKey H k.S p (trees.map (·.1)) >>= fun publicKey =>
      pure (publicKey, trees.map (·.2)) := rfl

/-- `forsSign` under logging evaluates the calls of the FORS instance, whatever the indices. -/
theorem runs_forsSign (p : Position) (indices : Vector ℕ 18) :
    Runs (forsSign H.logging k p indices) (forsSign H k p indices).run (ForsCalls H k p) := by
  have htree : ∀ t : Fin 18, Runs
      (forsTree H.logging k p t indices[t] >>= fun tree =>
        forsSecret H.logging k p (2 ^ forsHeight * t + indices[t]) >>= fun secret =>
        pure (tree.1, ({ secret, path := tree.2 } : ForsProof)))
      (forsTree H k p t indices[t] >>= fun tree =>
        forsSecret H k p (2 ^ forsHeight * t + indices[t]) >>= fun secret =>
        pure (tree.1, ({ secret, path := tree.2 } : ForsProof)) :
          Id (Node × ForsProof)).run
      (fun c =>
        (∃ x, x / 2 ^ forsHeight = t.val ∧
          c = .F k.S (p.forsNode 0 x) (Honest.forsSecret H k p x)) ∨
        ∃ h i, h < forsHeight ∧ i / 2 ^ (forsHeight - (h + 1)) = t.val ∧
          c = .H k.S (p.forsNode (h + 1) i) (Honest.forsNode H k p h (2 * i))
            (Honest.forsNode H k p h (2 * i + 1))) := fun t =>
    ((runs_forsTree H k p t indices[t]).bind
      (runs_F H k.S (p.forsSecret (2 ^ forsHeight * t + indices[t])) k.skSeed).bind_pure).mono
      (fun _ hc => Or.inl hc)
  rw [forsSign_eq, forsSign_eq]
  refine ((Runs.ofFnM_run htree).bind (runs_T H k.S p.forsRoots _).bind_pure).mono ?_
  rintro c (⟨x, hx, rfl⟩ | ⟨h, i, hh, hi, rfl⟩ | rfl)
  · exact Or.inl ⟨⟨x / 2 ^ forsHeight, Nat.div_lt_of_lt_mul (Nat.mul_comm _ _ ▸ hx)⟩,
      Or.inl ⟨x, rfl, rfl⟩⟩
  · exact Or.inl ⟨⟨i / 2 ^ (forsHeight - (h + 1)),
      Nat.div_lt_of_lt_mul (Nat.mul_comm _ _ ▸ hi)⟩, Or.inr ⟨h, i, hh, rfl, rfl⟩⟩
  · right
    show Call.T _ _ _ = Call.T _ _ _
    simp only [Vector.idRun_ofFnM, Vector.map_ofFn, Function.comp_def, Id.run_bind, Id.run_pure,
      Honest.forsTree_run_fst]
    rfl

/-! ## Signed nodes and counter searches -/

/-- `signedNode` under logging returns the node that the honest one-time key signs. -/
theorem runs_signedNode (p : Position) :
    Runs (signedNode H.logging k p) (Honest.signedNode H k p) (fun _ => False) := by
  obtain ⟨layer, tree, leaf⟩ := p
  match layer with
  | 0 => exact ((runs_forsSign H k _ _).map Prod.fst).mono (fun _ hc => False.elim hc)
  | 1 => exact runs_xmssRoot H k 0 _
  | 2 => exact runs_xmssRoot H k 1 _

/-- The search of a one-time key under logging evaluates the digit hash at the counter it
returns. -/
theorem runs_otsCounter (S : Node) (p : Position) (V : Node) :
    Runs (otsCounter H.logging S p V) (otsCounter H S p V).run
      (fun q => ∃ c d, (otsCounter H S p V).run = some (c, d) ∧ q = .G S p.digitHash V c) :=
  runs_searchFrom (P := fun c q => q = .G S p.digitHash V c)
    (fun c => (runs_G H S p.digitHash V c).bind_pure) (2 ^ 32) 0

/-! ## The honest structure -/

/-- The calls of the honest structure on the path of `J`: the calls of the FORS instance at `J`
and, at each layer, the calls of the tree and the digit hash at the counter that the search of
the one-time key on the path returns. -/
def StructureCalls (J : UInt32) (c : Call) : Prop :=
  ForsCalls H k (pathPos J 0) c ∨
  ∃ ℓ : Fin 3, TreeCalls H k (pathPos J ℓ) c ∨
    ∃ counter d, Honest.counter H k (pathPos J ℓ) = some (counter, d) ∧
      c = .G k.S (pathPos J ℓ).digitHash (Honest.signedNode H k (pathPos J ℓ)) counter

/-- `structureAt` under logging evaluates the calls of the honest structure, in either mode. -/
theorem runs_structureAt (J : UInt32) :
    Runs (structureAt H.logging k J) () (StructureCalls H k J) := by
  refine ((runs_forsSign H k (pathPos J 0) _).bind
    ((runs_xmssTree H k (pathPos J 0)).bind ((runs_signedNode H k (pathPos J 0)).bind
    ((runs_otsCounter H k.S (pathPos J 0) _).bind
    ((runs_xmssTree H k (pathPos J 1)).bind ((runs_signedNode H k (pathPos J 1)).bind
    ((runs_otsCounter H k.S (pathPos J 1) _).bind
    ((runs_xmssTree H k (pathPos J 2)).bind ((runs_signedNode H k (pathPos J 2)).bind
    (runs_otsCounter H k.S (pathPos J 2) _).bind_pure))))))))).mono ?_
  rintro c (hc | ⟨ℓ, hc | hc⟩)
  · exact Or.inl hc
  · match ℓ with
    | 0 => exact Or.inr (Or.inl hc)
    | 1 => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hc))))
    | 2 => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hc)))))))
  · match ℓ with
    | 0 => exact Or.inr (Or.inr (Or.inr (Or.inl hc)))
    | 1 => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hc))))))
    | 2 =>
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hc))))))))

end Structure

/-- Setting the leaf of a position to the leaf it has gives the position. -/
theorem position_with_leaf (p : Position) : { p with leaf := p.leaf.toNat.toUInt32 } = p := by
  cases p
  simp

end HonestTrace

/-! ## The calls on the path are evaluated -/

open HonestTrace

/-- **The honest calls on a path are evaluated**, in either mode. Every call of `PathCall` at the
position `J` is among the evaluations of the honest structure at `J`: the calls of `PathCall` are
calls that the key builds. -/
theorem path_evaluated (H : Hashes Id) (k : Seeds) (J : UInt32) {c : Call}
    (hc : PathCall H k J c) : Evaluated (trace (structureAt H.logging k J)) c := by
  apply (runs_structureAt H k J).evaluated
  have hl := pathPos_layer J
  cases hc with
  | tree ℓ j hj slice =>
    refine Or.inr ⟨ℓ, Or.inl ?_⟩
    rcases Nat.lt_or_ge j (builtHeight k.mode ℓ) with hlt | hge
    · exact Or.inr (Or.inl ⟨j, _, by rw [hl]; exact hlt, slice, rfl⟩)
    · have h0 : (pathPos J ℓ).leaf.toNat / 2 ^ (j + 1) = 0 := by
        rw [hl, show builtHeight k.mode ℓ - (j + 1) = 0 by omega, Nat.pow_zero] at slice
        exact Nat.lt_one_iff.mp slice
      rw [h0]
      exact Or.inr (Or.inr ⟨j, by rw [hl]; exact hge, by rw [hl]; exact hj, rfl⟩)
  | otsKey ℓ live =>
    refine Or.inr ⟨ℓ, Or.inl (Or.inl ⟨(pathPos J ℓ).leaf.toNat, live, ?_⟩)⟩
    rw [position_with_leaf]
    exact Or.inl rfl
  | chain ℓ i s hs live =>
    refine Or.inr ⟨ℓ, Or.inl (Or.inl ⟨(pathPos J ℓ).leaf.toNat, live, ?_⟩)⟩
    rw [position_with_leaf]
    exact Or.inr ⟨i, s, hs, rfl⟩
  | forsTree j i hj hi => exact Or.inl (Or.inr (Or.inl ⟨j, i, hj, hi, rfl⟩))
  | forsLeaf x hx => exact Or.inl (Or.inl ⟨x, hx, rfl⟩)
  | forsRoots => exact Or.inl (Or.inr (Or.inr rfl))

/-- The accepted honest digit-hash call of each one-time key on the path is evaluated: the
search of the one-time key at layer `ℓ` evaluates the digit hash of the node it signs at the
counter it returns. This holds in either mode. -/
theorem digit_evaluated (H : Hashes Id) (k : Seeds) (J : UInt32) (ℓ : Fin 3)
    {c : UInt32} {d : Vector ℕ 53} (h : Honest.counter H k (pathPos J ℓ) = some (c, d)) :
    Evaluated (trace (structureAt H.logging k J))
      (.G k.S (pathPos J ℓ).digitHash (Honest.signedNode H k (pathPos J ℓ)) c) :=
  (runs_structureAt H k J).evaluated (Or.inr ⟨ℓ, Or.inr ⟨c, d, h, rfl⟩⟩)

end BonsaiProof.Scheme
