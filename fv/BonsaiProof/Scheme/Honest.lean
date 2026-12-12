import BonsaiProof.Scheme.SpecLemmas
import BonsaiProof.Scheme.OneTimeUse

/-!
# The honest structure

The values that an honest signer computes from its seeds, as functions of a position, for an
arbitrary hash family `H : Hashes Id`.

Source: spec sections 4 and 5. The extraction events of `BonsaiProof/Scheme/Extraction.lean`
compare a forgery with these values.

The file has these parts.

1. The hashes of the specification as pure functions: `treeParentFn`, `forsParentFn` and
   `chainStepFn`, the parent and step functions of the parametric lemmas. That the building blocks
   of the specification compute the functions of those lemmas is in
   `BonsaiProof/Scheme/SpecLemmas.lean` (`chain_run`, `subtree_fst`, `rootFromPath_run`,
   `prunedSubtree_fst`).
2. The honest structure (`Honest`): chain values, one-time public keys, tree nodes, FORS secrets and
   nodes, the node that a one-time key signs. Each is defined from the functions of the
   specification that key generation and signing use, with the recursion lemmas: a chain value is F
   of the value one step earlier, a tree node is H of its two children, the root that `xmssTree`
   returns is the node at the height of the tree.
3. The node that each one-time key on the path of a position `J` signs (`pathPos` of
   `BonsaiProof/Scheme/Positions.lean`), which is the honest FORS public key or the honest root of
   the tree below (OTS1, from the statements of `BonsaiProof/Scheme/OneTimeUse.lean` on the
   functions of the specification).

Every definition here is deterministic. There is no probability and no oracle.
-/

namespace BonsaiProof.Scheme

open BonsaiSpec.Scheme BonsaiProof.Generic

/-! ## The hashes of the specification as pure functions -/

/-- The parent function of the tree of `p`: H at type 2, as a pure function. -/
def treeParentFn (H : Hashes Id) (S : Node) (p : Position) (h i : ℕ) (L R : Node) : Node :=
  (treeParent H S p h i L R).run

/-- The parent function of the FORS instance at `p`: H at type 3, as a pure function. -/
def forsParentFn (H : Hashes Id) (S : Node) (p : Position) (h i : ℕ) (L R : Node) : Node :=
  (forsParent H S p h i L R).run

/-- The step function of chain `i` of the one-time key at `p`: F at type 0, as a pure
function. -/
def chainStepFn (H : Hashes Id) (S : Node) (p : Position) (i s : ℕ) (X : Node) : Node :=
  (H.F S (p.chainStep i s) X).run

/-! ## The honest structure -/

namespace Honest

variable (H : Hashes Id) (k : Seeds)

/-- The honest value at step `s` of chain `i` of the one-time key at `p`. -/
def chainValue (p : Position) (i s : ℕ) : Node := (otsChainValue H k p i s).run

/-- The 53 honest chain ends of the one-time key at `p`. -/
def chainEnds (p : Position) : Vector Node 53 :=
  Vector.ofFn fun i : Fin 53 => chainValue H k p i chainSteps

/-- The honest public key of the one-time key at `p`, a leaf of the tree of `p`. -/
def otsLeaf (p : Position) : Node := (BonsaiSpec.Scheme.otsLeaf H k p).run

/-- The honest value at height `h` and index `i` of the tree of `p` (the layer and tree number of
`p`; the leaf of `p` is not used). The tree is the one `xmssTree` builds: for a custody key the
full tree over the one-time public keys, and for a regular key the built slice, the leftmost
nodes above it and the derived siblings (`BonsaiProof.Generic.PrunedExtraction.prunedNode`). -/
def treeNode (p : Position) (h i : ℕ) : Node :=
  PrunedExtraction.prunedNode (fun i => otsLeaf H k { p with leaf := i.toUInt32 })
    (treeParentFn H k.S p) (fun h => (derivedSibling H k.S k.skPrf p h).run)
    (builtHeight k.mode p.layer) h i

/-- The honest root of the tree of `p`. -/
def treeRoot (p : Position) : Node := treeNode H k p (height p.layer) 0

/-- The node that the honest one-time key at `p` signs (OTS1). -/
def signedNode (p : Position) : Node := (BonsaiSpec.Scheme.signedNode H k p).run

/-- The result of the honest counter search of the one-time key at `p` for the node it signs: the
smallest qualifying counter with its digits, or `none` if the search is exhausted (OTS2). -/
def counter (p : Position) : Option (UInt32 × Vector ℕ 53) :=
  (otsCounter H k.S p (signedNode H k p)).run

/-- The honest FORS secret at absolute index `x` of the FORS instance at `p`. -/
def forsSecret (p : Position) (x : ℕ) : Node := (BonsaiSpec.Scheme.forsSecret H k p x).run

/-- The honest FORS leaf at absolute index `x` of the FORS instance at `p`. -/
def forsLeaf (p : Position) (x : ℕ) : Node :=
  (BonsaiSpec.Scheme.forsLeaf H k.S p x (forsSecret H k p x)).run

/-- The honest FORS node at height `h` and absolute index `i` of the FORS instance at `p`. -/
def forsNode (p : Position) (h i : ℕ) : Node :=
  MerkleExtraction.node (forsLeaf H k p) (forsParentFn H k.S p) h i

/-- The eighteen honest FORS roots of the FORS instance at `p`. -/
def forsRoots (p : Position) : Vector Node 18 :=
  Vector.ofFn fun t : Fin 18 => forsNode H k p forsHeight t

/-- The honest public key of the FORS instance at `p`. -/
def forsPk (p : Position) : Node := (forsPublicKey H k.S p (forsRoots H k p)).run

/-! ### Chains and one-time public keys -/

/-- An honest chain value is the chain of L2 from the secret of the chain. -/
theorem chainValue_eq (p : Position) (i s : ℕ) :
    chainValue H k p i s =
      ChainComposition.chain (chainStepFn H k.S p i) (otsSecret H k p i).run 0 s :=
  SpecLemmas.chain_run H k.S p i _ 0 s

/-- The honest value at step 0 is the secret of the chain. -/
theorem chainValue_zero (p : Position) (i : ℕ) :
    chainValue H k p i 0 = (otsSecret H k p i).run := by
  rw [chainValue_eq, ChainComposition.chain_self]

/-- The honest value at step `s + 1` is F, at the address of step `s`, of the value at
step `s`. -/
theorem chainValue_succ (p : Position) (i s : ℕ) :
    chainValue H k p i (s + 1) = (H.F k.S (p.chainStep i s) (chainValue H k p i s)).run := by
  rw [chainValue_eq, chainValue_eq, ChainComposition.chain_succ _ _ (Nat.zero_le s)]
  rfl

/-- The honest one-time public key is T, at type 1, of the honest chain ends. -/
theorem otsLeaf_eq (p : Position) :
    otsLeaf H k p = (H.T k.S p.otsPublicKey (chainEnds H k p).toArray).run := by
  simp only [otsLeaf, BonsaiSpec.Scheme.otsLeaf, Id.run_bind, Vector.idRun_ofFnM]
  rfl

/-! ### Trees -/

/-- The honest values of a tree do not depend on the leaf of the position that names it. -/
theorem treeNode_leaf (p : Position) (leaf : UInt32) :
    treeNode H k { p with leaf } = treeNode H k p := rfl

/-- The root that `xmssTree` returns is the honest root. -/
theorem xmssTree_run_fst (p : Position) : (xmssTree H k p).run.1 = treeRoot H k p := by
  rw [treeRoot, treeNode, PrunedExtraction.prunedNode_zero]
  exact SpecLemmas.prunedSubtree_fst _ _ _ _ _ _

/-- `xmssRoot` is the honest root of the tree. -/
theorem xmssRoot_run (layer : Fin 3) (tree : UInt32) :
    (xmssRoot H k layer tree).run = treeRoot H k { layer, tree, leaf := 0 } :=
  xmssTree_run_fst H k { layer, tree, leaf := 0 }

/-- In the tree of a custody key, every node above the leaves is H, at type 2, of its two
children. -/
theorem treeNode_succ_of_custody (hmode : k.mode = .custody) (p : Position) {h i : ℕ}
    (hh : h < height p.layer) (hi : i < 2 ^ (height p.layer - (h + 1))) :
    treeNode H k p (h + 1) i =
      (H.H k.S (p.treeNode (h + 1) i) (treeNode H k p h (2 * i))
        (treeNode H k p h (2 * i + 1))).run := by
  have hb : builtHeight k.mode p.layer = height p.layer := by rw [hmode]; rfl
  exact PrunedExtraction.isParent_slice _ _ _ _ (by rw [hb]; omega) (by rw [hb]; exact hi)

/-- In the tree of a custody key, the leaf with index `i` is the honest one-time public key at
that leaf. -/
theorem treeNode_zero_of_custody (hmode : k.mode = .custody) (p : Position) (i : ℕ) :
    treeNode H k p 0 i = otsLeaf H k { p with leaf := i.toUInt32 } := by
  have hb : builtHeight k.mode p.layer = height p.layer := by rw [hmode]; rfl
  rw [treeNode, PrunedExtraction.prunedNode_of_le _ _ _ _ (Nat.zero_le _)]
  · rfl
  · right
    rw [hb]
    have : ∀ ℓ : Fin 3, 0 < height ℓ := by decide
    exact this p.layer

/-- On the path of a leaf in the built slice, in either mode, every node above the leaves is H,
at type 2, of its two children. Above the built slice the children are the leftmost node and the
derived sibling. -/
theorem treeNode_succ_of_live (p : Position) {idx : ℕ}
    (hidx : idx < 2 ^ builtHeight k.mode p.layer) (j : ℕ) :
    treeNode H k p (j + 1) (idx / 2 ^ (j + 1)) =
      (H.H k.S (p.treeNode (j + 1) (idx / 2 ^ (j + 1)))
        (treeNode H k p j (2 * (idx / 2 ^ (j + 1))))
        (treeNode H k p j (2 * (idx / 2 ^ (j + 1)) + 1))).run :=
  PrunedExtraction.isParent_of_lt _ _ _ _ hidx j

/-- From the built height of the tree, the honest value at index 1 is the derived sibling. -/
theorem treeNode_one_of_le (p : Position) {h : ℕ} (hh : builtHeight k.mode p.layer ≤ h) :
    treeNode H k p h 1 = (derivedSibling H k.S k.skPrf p h).run :=
  PrunedExtraction.prunedNode_sibling _ _ _ _ hh (by decide)

/-! ### FORS -/

/-- An honest FORS leaf is F, at type 3 and height 0, of the honest secret. -/
theorem forsNode_zero (p : Position) (x : ℕ) :
    forsNode H k p 0 x = (H.F k.S (p.forsNode 0 x) (forsSecret H k p x)).run := rfl

/-- An honest FORS node above the leaves is H, at type 3, of its two children. -/
theorem forsNode_succ (p : Position) (h i : ℕ) :
    forsNode H k p (h + 1) i =
      (H.H k.S (p.forsNode (h + 1) i) (forsNode H k p h (2 * i))
        (forsNode H k p h (2 * i + 1))).run := rfl

/-- The root that `forsTree` returns for tree `t` is the honest node at height 10 and
index `t`. -/
theorem forsTree_run_fst (p : Position) (t index : ℕ) :
    (forsTree H k p t index).run.1 = forsNode H k p forsHeight t :=
  SpecLemmas.subtree_fst _ _ _ _ _

/-- The public key that `forsSign` returns is the honest FORS public key, whatever the
indices. -/
theorem forsSign_run_fst (p : Position) (indices : Vector ℕ 18) :
    (forsSign H k p indices).run.1 = forsPk H k p := by
  simp only [forsSign, Id.run_bind, Vector.idRun_ofFnM, forsPk, forsRoots, Id.run_pure,
    Vector.map_ofFn, Function.comp_def, forsTree_run_fst]

end Honest

/-! ## The node that a one-time key signs -/

namespace Honest

variable (H : Hashes Id) (k : Seeds)

/-- At layer 0 the one-time key signs the honest public key of the FORS instance at its
position. -/
theorem signedNode_pathPos_zero (J : UInt32) :
    signedNode H k (pathPos J 0) = forsPk H k (pathPos J 0) :=
  (OneTimeUse.signedNode_pathPos_zero H k J).trans (forsSign_run_fst H k (pathPos J 0) _)

/-- At layer 1 the one-time key on the path of `J` signs the honest root of the layer-0 tree on
that path. -/
theorem signedNode_pathPos_one (J : UInt32) :
    signedNode H k (pathPos J 1) = treeRoot H k (pathPos J 0) :=
  (OneTimeUse.signedNode_pathPos_one H k J).trans (xmssRoot_run H k 0 (pathPos J 0).tree)

/-- At layer 2 the one-time key on the path of `J` signs the honest root of the layer-1 tree on
that path. -/
theorem signedNode_pathPos_two (J : UInt32) :
    signedNode H k (pathPos J 2) = treeRoot H k (pathPos J 1) :=
  (OneTimeUse.signedNode_pathPos_two H k J).trans (xmssRoot_run H k 1 (pathPos J 1).tree)

/-- The honest root of the layer-2 tree on every path is `PK.root` as key generation computes
it. -/
theorem treeRoot_pathPos_two (J : UInt32) :
    treeRoot H k (pathPos J 2) = (xmssRoot H k 2 0).run := by
  rw [xmssRoot_run]
  show treeNode H k (pathPos J 2) (height 2) 0 = treeNode H k { layer := 2, tree := 0, leaf := 0 }
    (height 2) 0
  have h : pathPos J 2 = { layer := 2, tree := 0, leaf := (pathPos J 2).leaf } := by
    rw [← pathPos_two_tree J]
    rfl
  rw [h]
  rfl

end Honest

end BonsaiProof.Scheme
