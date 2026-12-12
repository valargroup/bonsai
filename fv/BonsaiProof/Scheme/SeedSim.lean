import BonsaiProof.Scheme.Calls

/-!
# Congruence of the honest computations across public seeds

`Sim` relates two hash families under one public seed. A reduction that computes the
honest structure without knowing the public seed runs the computations of the specification under
a placeholder seed, with a hash family that answers each call under the placeholder by the same
call under the hidden seed. `SeedSim` relates two such hash families, each with its own seeds.
There is no oracle and no probability.

- `SeedSim H H' k k'`: the key modes are equal, the roles G, H and T of `H'` under `k'.S` agree
  with those of `H` under `k.S`, and so do F at chain-step and FORS-leaf addresses, the one-time
  and FORS secrets (each side with its SK.seed) and the derived siblings (each side with its
  SK.prf).
- The congruences `SeedSim.xmssTree_eq`, `SeedSim.xmssRoot_eq`, `SeedSim.forsSign_eq`,
  `SeedSim.signedNode_eq`, `SeedSim.otsCounter_eq`, `SeedSim.structureAt_eq` and
  `SeedSim.structureOn_eq` hold in every monad; they unfold as the lemmas of `Sim`.
- In `Id`, the values of `Honest` agree (`SeedSim.treeNode_eq`, `SeedSim.forsNode_eq`,
  `SeedSim.chainEnds_eq`, …), and a call of `PathCall` on one side is, with the public seed of
  the other side (`withSeed`), a call of `PathCall` there (`SeedSim.pathCall`).
-/

namespace BonsaiProof.Scheme

open BonsaiSpec.Scheme

/-- The call `c` with the public seed `S` in the place of its own, for the roles F, G, H and T.
Every other call is unchanged. -/
def withSeed (S : Node) : Call → Call
  | .F _ A X => .F S A X
  | .G _ A V c => .G S A V c
  | .H _ A L R => .H S A L R
  | .T _ A X => .T S A X
  | c => c

section SeedSim

variable {m : Type → Type} [Monad m]

/-- **`H'` with the seeds `k'` simulates `H` with the seeds `k`** on the honest structure, with
possibly different public seeds: each role call of `H'` under `k'.S` that the honest structure
makes agrees with the same call of `H` under `k.S`. -/
structure SeedSim (H H' : Hashes m) (k k' : Seeds) : Prop where
  /-- The key modes are equal. -/
  mode : k'.mode = k.mode
  /-- The digit hash. -/
  roleG : ∀ (A : Address) (V : Node) (c : UInt32), H'.G k'.S A V c = H.G k.S A V c
  /-- H. -/
  roleH : ∀ (A : Address) (L R : Node), H'.H k'.S A L R = H.H k.S A L R
  /-- T. -/
  roleT : ∀ (A : Address) (X : Array Node), H'.T k'.S A X = H.T k.S A X
  /-- F at chain-step addresses. -/
  chainStep : ∀ (p : Position) (i s : ℕ) (X : Node),
    H'.F k'.S (p.chainStep i s) X = H.F k.S (p.chainStep i s) X
  /-- F at FORS-leaf addresses. -/
  forsLeaf : ∀ (p : Position) (x : ℕ) (X : Node),
    H'.F k'.S (p.forsNode 0 x) X = H.F k.S (p.forsNode 0 x) X
  /-- The one-time secrets, each side with its SK.seed. -/
  otsSecret : ∀ (p : Position) (i : ℕ),
    H'.F k'.S (p.otsSecret i) k'.skSeed = H.F k.S (p.otsSecret i) k.skSeed
  /-- The FORS secrets, each side with its SK.seed. -/
  forsSecret : ∀ (p : Position) (x : ℕ),
    H'.F k'.S (p.forsSecret x) k'.skSeed = H.F k.S (p.forsSecret x) k.skSeed
  /-- The derived siblings, each side with its SK.prf. -/
  sibling : ∀ A : Address, H'.sibling k'.skPrf k'.S A = H.sibling k.skPrf k.S A

namespace SeedSim

variable {H H' : Hashes m} {k k' : Seeds}

/-! ### The public roles -/

theorem otsPublicKey_eq (h : SeedSim H H' k k') (p : Position) (ends : Vector Node 53) :
    otsPublicKey H' k'.S p ends = otsPublicKey H k.S p ends := by
  simp only [otsPublicKey, h.roleT]

theorem treeParent_eq (h : SeedSim H H' k k') (p : Position) :
    treeParent H' k'.S p = treeParent H k.S p := by
  funext j i L R
  simp only [treeParent, h.roleH]

theorem forsParent_eq (h : SeedSim H H' k k') (p : Position) :
    forsParent H' k'.S p = forsParent H k.S p := by
  funext j i L R
  simp only [forsParent, h.roleH]

theorem forsPublicKey_eq (h : SeedSim H H' k k') (p : Position) (roots : Vector Node 18) :
    forsPublicKey H' k'.S p roots = forsPublicKey H k.S p roots := by
  simp only [forsPublicKey, h.roleT]

theorem digitHash_eq (h : SeedSim H H' k k') (p : Position) (V : Node) (c : UInt32) :
    digitHash H' k'.S p V c = digitHash H k.S p V c := by
  simp only [digitHash, h.roleG]

theorem otsAttempt_eq (h : SeedSim H H' k k') (p : Position) (V : Node) :
    otsAttempt H' k'.S p V = otsAttempt H k.S p V := by
  funext c
  simp only [otsAttempt, h.digitHash_eq]

/-- The counter searches agree. -/
theorem otsCounter_eq (h : SeedSim H H' k k') (p : Position) (V : Node) :
    otsCounter H' k'.S p V = otsCounter H k.S p V := by
  simp only [otsCounter, h.otsAttempt_eq]

/-! ### One-time keys -/

theorem chain_eq (h : SeedSim H H' k k') (p : Position) (i : ℕ) (X : Node) (a b : ℕ) :
    chain H' k'.S p i X a b = chain H k.S p i X a b := by
  simp only [chain, h.chainStep]

theorem otsSecret_eq (h : SeedSim H H' k k') (p : Position) (i : ℕ) :
    BonsaiSpec.Scheme.otsSecret H' k' p i = BonsaiSpec.Scheme.otsSecret H k p i := by
  simp only [BonsaiSpec.Scheme.otsSecret, h.otsSecret]

theorem otsChainValue_eq (h : SeedSim H H' k k') (p : Position) (i s : ℕ) :
    otsChainValue H' k' p i s = otsChainValue H k p i s := by
  simp only [otsChainValue, h.otsSecret_eq, h.chain_eq]

theorem otsLeaf_eq (h : SeedSim H H' k k') (p : Position) :
    BonsaiSpec.Scheme.otsLeaf H' k' p = BonsaiSpec.Scheme.otsLeaf H k p := by
  simp only [BonsaiSpec.Scheme.otsLeaf, h.otsChainValue_eq, h.otsPublicKey_eq]

/-! ### Trees -/

theorem derivedSibling_eq (h : SeedSim H H' k k') (p : Position) :
    derivedSibling H' k'.S k'.skPrf p = derivedSibling H k.S k.skPrf p := by
  funext j
  simp only [derivedSibling, h.sibling]

/-- The trees agree. -/
theorem xmssTree_eq (h : SeedSim H H' k k') (p : Position) :
    xmssTree H' k' p = xmssTree H k p := by
  simp only [xmssTree, h.mode, h.otsLeaf_eq, h.treeParent_eq, h.derivedSibling_eq]

/-- The roots of the trees agree. -/
theorem xmssRoot_eq (h : SeedSim H H' k k') (layer : Fin 3) (tree : UInt32) :
    xmssRoot H' k' layer tree = xmssRoot H k layer tree := by
  simp only [xmssRoot, h.xmssTree_eq]

/-! ### FORS -/

theorem forsSecret_eq (h : SeedSim H H' k k') (p : Position) (x : ℕ) :
    BonsaiSpec.Scheme.forsSecret H' k' p x = BonsaiSpec.Scheme.forsSecret H k p x := by
  simp only [BonsaiSpec.Scheme.forsSecret, h.forsSecret]

theorem forsLeaf_eq (h : SeedSim H H' k k') (p : Position) (x : ℕ) (secret : Node) :
    BonsaiSpec.Scheme.forsLeaf H' k'.S p x secret =
      BonsaiSpec.Scheme.forsLeaf H k.S p x secret := by
  simp only [BonsaiSpec.Scheme.forsLeaf, h.forsLeaf]

theorem forsTree_eq (h : SeedSim H H' k k') (p : Position) (t index : ℕ) :
    forsTree H' k' p t index = forsTree H k p t index := by
  simp only [forsTree, h.forsSecret_eq, h.forsLeaf_eq, h.forsParent_eq]

/-- The FORS signatures agree. -/
theorem forsSign_eq (h : SeedSim H H' k k') (p : Position) (indices : Vector ℕ 18) :
    forsSign H' k' p indices = forsSign H k p indices := by
  simp only [forsSign, h.forsTree_eq, h.forsSecret_eq, h.forsPublicKey_eq]

/-- The nodes that the one-time keys sign agree. -/
theorem signedNode_eq (h : SeedSim H H' k k') (p : Position) :
    signedNode H' k' p = signedNode H k p := by
  unfold signedNode
  split <;> simp only [h.forsSign_eq, h.xmssRoot_eq]

/-! ### The honest structure -/

theorem structureAt_eq (h : SeedSim H H' k k') (J : UInt32) :
    structureAt H' k' J = structureAt H k J := by
  simp only [structureAt, h.forsSign_eq, h.xmssTree_eq, h.signedNode_eq, h.otsCounter_eq]

/-- **The honest structure agrees.** -/
theorem structureOn_eq (h : SeedSim H H' k k') (positions : List UInt32) :
    structureOn H' k' positions = structureOn H k positions := by
  have hf : structureAt H' k' = structureAt H k := funext h.structureAt_eq
  simp only [structureOn, hf]

end SeedSim

end SeedSim

/-! ## The honest values -/

namespace SeedSim

variable {H H' : Hashes Id} {k k' : Seeds}

theorem chainValue_eq (h : SeedSim H H' k k') (p : Position) (i s : ℕ) :
    Honest.chainValue H' k' p i s = Honest.chainValue H k p i s := by
  simp only [Honest.chainValue, h.otsChainValue_eq]

theorem chainEnds_eq (h : SeedSim H H' k k') (p : Position) :
    Honest.chainEnds H' k' p = Honest.chainEnds H k p := by
  simp only [Honest.chainEnds, h.chainValue_eq]

theorem honestOtsLeaf_eq (h : SeedSim H H' k k') (p : Position) :
    Honest.otsLeaf H' k' p = Honest.otsLeaf H k p := by
  simp only [Honest.otsLeaf, h.otsLeaf_eq]

theorem treeParentFn_eq (h : SeedSim H H' k k') (p : Position) :
    treeParentFn H' k'.S p = treeParentFn H k.S p := by
  funext j i L R
  simp only [treeParentFn, h.treeParent_eq]

theorem forsParentFn_eq (h : SeedSim H H' k k') (p : Position) :
    forsParentFn H' k'.S p = forsParentFn H k.S p := by
  funext j i L R
  simp only [forsParentFn, h.forsParent_eq]

/-- The honest tree nodes agree. -/
theorem treeNode_eq (h : SeedSim H H' k k') (p : Position) :
    Honest.treeNode H' k' p = Honest.treeNode H k p := by
  funext j i
  simp only [Honest.treeNode, h.honestOtsLeaf_eq, h.treeParentFn_eq, h.derivedSibling_eq, h.mode]

theorem honestForsSecret_eq (h : SeedSim H H' k k') (p : Position) (x : ℕ) :
    Honest.forsSecret H' k' p x = Honest.forsSecret H k p x := by
  simp only [Honest.forsSecret, h.forsSecret_eq]

theorem honestForsLeaf_eq (h : SeedSim H H' k k') (p : Position) :
    Honest.forsLeaf H' k' p = Honest.forsLeaf H k p := by
  funext x
  simp only [Honest.forsLeaf, h.honestForsSecret_eq, h.forsLeaf_eq]

/-- The honest FORS nodes agree. -/
theorem forsNode_eq (h : SeedSim H H' k k') (p : Position) :
    Honest.forsNode H' k' p = Honest.forsNode H k p := by
  funext j i
  simp only [Honest.forsNode, h.honestForsLeaf_eq, h.forsParentFn_eq]

theorem forsRoots_eq (h : SeedSim H H' k k') (p : Position) :
    Honest.forsRoots H' k' p = Honest.forsRoots H k p := by
  simp only [Honest.forsRoots, h.forsNode_eq]

/-- **The calls on a path, across the seeds.** A call of `PathCall` on one side is, with the
public seed of the other side, a call of `PathCall` there. -/
theorem pathCall (h : SeedSim H H' k k') {J : UInt32} {c : Call} (hc : PathCall H k J c) :
    PathCall H' k' J (withSeed k'.S c) := by
  cases hc with
  | tree ℓ j hj slice =>
    have e := PathCall.tree (H := H') (k := k') (J := J) ℓ j hj (by rwa [h.mode])
    rwa [h.treeNode_eq] at e
  | otsKey ℓ live =>
    have e := PathCall.otsKey (H := H') (k := k') (J := J) ℓ
      (by unfold Live at live ⊢; rwa [h.mode])
    rwa [h.chainEnds_eq] at e
  | chain ℓ i s hs live =>
    have e := PathCall.chain (H := H') (k := k') (J := J) ℓ i s hs
      (by unfold Live at live ⊢; rwa [h.mode])
    rwa [h.chainValue_eq] at e
  | forsTree j i hj hi =>
    have e := PathCall.forsTree (H := H') (k := k') (J := J) j i hj hi
    rwa [h.forsNode_eq] at e
  | forsLeaf x hx =>
    have e := PathCall.forsLeaf (H := H') (k := k') (J := J) x hx
    rwa [h.honestForsSecret_eq] at e
  | forsRoots =>
    have e := PathCall.forsRoots (H := H') (k := k') (J := J)
    rwa [h.forsRoots_eq] at e

end SeedSim

end BonsaiProof.Scheme
