import BonsaiProof.Scheme.Calls

/-!
# The honest computations over cells addressed by name

The honest computations of the specification, with the secret values of a key read through an
interface of *cells*: the chain values by position, chain and step, the FORS secrets and the FORS
leaves by position and leaf index.

- `Cells m` is the interface: `chainValue p i t`, `forsSecret p x` and `forsLeaf p x`, with
  results in the monad `m`.
- `Cells.ofHashes H k` are the cells of the specification: `otsChainValue`, `forsSecret`, and the
  FORS leaf computed from its secret. Here a chain value is computed forward from the one-time
  secret, so reading the cell at step `t` evaluates F at the cells below `t`.
- `Cells.otsLeaf` to `Cells.sign` and `Cells.structureOn` are the honest computations over a hash
  family `H` and cells `C`: the definitions of `BonsaiSpec.Scheme` and of `structureAt` with
  every use of SK.seed replaced by a read of a cell. They use `H` for the public roles only
  (G, H, T, I, D, the randomizer and the derived siblings).
- **Conformance.** With the cells of the specification they are the computations of the
  specification (`Cells.signMessageWithContext_ofHashes`, `Cells.sign_ofHashes`,
  `Cells.structureOn_ofHashes`, `Cells.xmssRoot_ofHashes` and the lemmas before them).

**Non-interference.** The computations over cells never see SK.seed, and they see a chain value
or a FORS secret only as the result of a read of its cell. So a value below a released digit, or
an unopened FORS secret, enters the specification's computations only inside
`Cells.ofHashes`, as the payload of the call of F that computes the next cell.

Everything here holds in every monad. There is no oracle and no probability.
-/

namespace BonsaiProof.Scheme

open BonsaiSpec.Scheme

variable {m : Type → Type} [Monad m]

/-- **The cells of a key.** The secret values that the honest computations read, addressed by
name. -/
structure Cells (m : Type → Type) where
  /-- The value at step `t` of chain `i` of the one-time key at `p`. -/
  chainValue (p : Position) (i t : ℕ) : m Node
  /-- The FORS secret at absolute index `x` of the FORS instance at `p`. -/
  forsSecret (p : Position) (x : ℕ) : m Node
  /-- The FORS leaf at absolute index `x` of the FORS instance at `p`. -/
  forsLeaf (p : Position) (x : ℕ) : m Node

/-- **The cells of the specification** for the hash family `H` and the seeds `k`: a chain value
is the one-time secret advanced through the chain steps below it, and a FORS leaf is F of its
secret. -/
def Cells.ofHashes (H : Hashes m) (k : Seeds) : Cells m where
  chainValue := otsChainValue H k
  forsSecret := BonsaiSpec.Scheme.forsSecret H k
  forsLeaf p x := do BonsaiSpec.Scheme.forsLeaf H k.S p x (← BonsaiSpec.Scheme.forsSecret H k p x)

namespace Cells

variable (H : Hashes m) (C : Cells m)

/-! ## The honest computations over cells -/

/-- `BonsaiSpec.Scheme.otsLeaf` over cells: the 53 chain ends are read, and hashed with T. -/
def otsLeaf (S : Node) (p : Position) : m Node := do
  let ends ← Vector.ofFnM fun i : Fin chains => C.chainValue p i chainSteps
  otsPublicKey H S p ends

/-- `BonsaiSpec.Scheme.xmssTree` over cells. -/
def xmssTree (k : Seeds) (p : Position) : m (Node × Vector Node (height p.layer)) :=
  prunedSubtree
    (leafAt := fun i => otsLeaf H C k.S { p with leaf := i.toUInt32 })
    (hashParent := treeParent H k.S p)
    (siblingAt := derivedSibling H k.S k.skPrf p)
    (built := builtHeight k.mode p.layer)
    (x := p.leaf.toNat)
    (height p.layer)

/-- `BonsaiSpec.Scheme.xmssRoot` over cells. -/
def xmssRoot (k : Seeds) (layer : Fin 3) (tree : UInt32) : m Node :=
  (·.1) <$> xmssTree H C k { layer, tree, leaf := 0 }

/-- `BonsaiSpec.Scheme.forsTree` over cells: the leaves are read. -/
def forsTree (k : Seeds) (p : Position) (t index : ℕ) : m (Node × AuthPath forsHeight) :=
  subtree (leafAt := C.forsLeaf p) (hashParent := forsParent H k.S p) (x := index) forsHeight t

/-- `BonsaiSpec.Scheme.forsSign` over cells: the leaves and the eighteen opened secrets are read. -/
def forsSign (k : Seeds) (p : Position) (indices : ForsIndices) :
    m (Node × Vector ForsProof forsTrees) := do
  let trees ← Vector.ofFnM fun t : Fin forsTrees => do
    let (root, path) ← forsTree H C k p t indices[t]
    let secret ← C.forsSecret p (2 ^ forsHeight * t + indices[t])
    return (root, ({ secret, path } : ForsProof))
  let publicKey ← forsPublicKey H k.S p (trees.map (·.1))
  return (publicKey, trees.map (·.2))

/-- `BonsaiSpec.Scheme.otsSign` over cells: after the counter search, each chain is read at its
digit. -/
def otsSign (k : Seeds) (p : Position) (V : Node) : m (Option (UInt32 × Vector Node chains)) := do
  let some (counter, digits) ← otsCounter H k.S p V | return none
  let values ← Vector.ofFnM fun i : Fin chains => C.chainValue p i digits[i]
  return some (counter, values)

/-- `BonsaiSpec.Scheme.xmssSign` over cells. -/
def xmssSign (k : Seeds) (p : Position) (V : Node) :
    m (Option (XmssSig (height p.layer) × Node)) := do
  let some (counter, chains) ← otsSign H C k p V | return none
  let (root, path) ← xmssTree H C k p
  return some ({ counter, chains, path }, root)

/-- `BonsaiSpec.Scheme.signedNode` over cells. -/
def signedNode (k : Seeds) (p : Position) : m Node :=
  match p.layer with
  | 0 => (·.1) <$> forsSign H C k p (Vector.replicate forsTrees 0)
  | 1 => xmssRoot H C k 0 (p.tree <<< (height 1).toUInt32 ||| p.leaf)
  | 2 => xmssRoot H C k 1 (p.tree <<< (height 2).toUInt32 ||| p.leaf)

/-- `structureAt` over cells. -/
def structureAt (k : Seeds) (J : UInt32) : m Unit := do
  let p0 := position 0 J
  let p1 := position 1 p0.tree
  let p2 := position 2 p1.tree
  let _ ← forsSign H C k p0 (Vector.replicate forsTrees 0)
  let _ ← xmssTree H C k p0
  let V0 ← signedNode H C k p0
  let _ ← otsCounter H k.S p0 V0
  let _ ← xmssTree H C k p1
  let V1 ← signedNode H C k p1
  let _ ← otsCounter H k.S p1 V1
  let _ ← xmssTree H C k p2
  let V2 ← signedNode H C k p2
  let _ ← otsCounter H k.S p2 V2

/-- `structureOn` over cells. -/
def structureOn (k : Seeds) (positions : List UInt32) : m Unit :=
  positions.forM (structureAt H C k)

/-- `BonsaiSpec.Scheme.signMessageWithContext` over cells. -/
def signMessageWithContext (sk : SecretKey) (M' : Bytes) : m (Option SignDetail) := do
  let k := sk.toSeeds
  let some (randomizerCounter, R, D) ← findRandomizer H sk M' | return none
  let J := positionJ D
  let p0 := position 0 J
  let (V0, fors) ← forsSign H C k p0 (forsIndices D)
  let some (layer0, V1) ← xmssSign H C k p0 V0 | return none
  let p1 := position 1 p0.tree
  let some (layer1, V2) ← xmssSign H C k p1 V1 | return none
  let p2 := position 2 p1.tree
  let some (layer2, V3) ← xmssSign H C k p2 V2 | return none
  return some
    { randomizerCounter
      forsIndices := forsIndices D
      J
      forsPublicKey := V0
      layerRoots := #v[V1, V2, V3]
      signature := { R, fors, layer0, layer1, layer2 } }

/-- `BonsaiSpec.Scheme.signDetail` over cells. -/
def signDetail (sk : SecretKey) (ctx M : Bytes) : m (Except SignError SignDetail) :=
  match messageWithContext ctx M with
  | none => pure (.error .contextTooLong)
  | some M' => do
    match ← signMessageWithContext H C sk M' with
    | none => return .error .counterExhausted
    | some detail => return .ok detail

/-- `BonsaiSpec.Scheme.sign` over cells. -/
def sign (sk : SecretKey) (ctx M : Bytes) : m (Except SignError Signature) := do
  return (← signDetail H C sk ctx M).map (·.signature)

/-! ## The cells of the specification query F at the cells below -/

/-- The cell at step 0 of a chain is the one-time secret: F at the address of the secret, with
payload SK.seed. -/
theorem ofHashes_chainValue_zero [LawfulMonad m] (k : Seeds) (p : Position) (i : ℕ) :
    (ofHashes H k).chainValue p i 0 = H.F k.S (p.otsSecret i) k.skSeed := by
  simp [ofHashes, otsChainValue, BonsaiSpec.Scheme.otsSecret, SpecLemmas.chain_eq_pure]

/-- **A chain cell is F of the cell below it.** The cell at step `t + 1` reads the cell at step
`t` and evaluates F at the address of chain step `t` with that value as payload. The value of the
cell at step `t` is used in no other way. -/
theorem ofHashes_chainValue_succ [LawfulMonad m] (k : Seeds) (p : Position) (i t : ℕ) :
    (ofHashes H k).chainValue p i (t + 1) =
      (ofHashes H k).chainValue p i t >>= fun v => H.F k.S (p.chainStep i t) v := by
  simp only [ofHashes, otsChainValue, SpecLemmas.chain_succ_right H k.S p i _ (Nat.zero_le t),
    bind_assoc]

/-- A FORS secret cell is F at the address of the secret, with payload SK.seed. -/
theorem ofHashes_forsSecret (k : Seeds) (p : Position) (x : ℕ) :
    (ofHashes H k).forsSecret p x = H.F k.S (p.forsSecret x) k.skSeed := rfl

/-- **A FORS leaf cell is F of its secret cell.** -/
theorem ofHashes_forsLeaf (k : Seeds) (p : Position) (x : ℕ) :
    (ofHashes H k).forsLeaf p x =
      (ofHashes H k).forsSecret p x >>= fun v => H.F k.S (p.forsNode 0 x) v := rfl

/-! ## Conformance with the specification -/

variable (k : Seeds)

theorem otsLeaf_ofHashes (p : Position) :
    otsLeaf H (ofHashes H k) k.S p = BonsaiSpec.Scheme.otsLeaf H k p := rfl

theorem xmssTree_ofHashes (p : Position) :
    xmssTree H (ofHashes H k) k p = BonsaiSpec.Scheme.xmssTree H k p := rfl

theorem xmssRoot_ofHashes (layer : Fin 3) (tree : UInt32) :
    xmssRoot H (ofHashes H k) k layer tree = BonsaiSpec.Scheme.xmssRoot H k layer tree := rfl

theorem forsTree_ofHashes (p : Position) (t index : ℕ) :
    forsTree H (ofHashes H k) k p t index = BonsaiSpec.Scheme.forsTree H k p t index := rfl

theorem forsSign_ofHashes (p : Position) (indices : ForsIndices) :
    forsSign H (ofHashes H k) k p indices = BonsaiSpec.Scheme.forsSign H k p indices := rfl

theorem otsSign_ofHashes (p : Position) (V : Node) :
    otsSign H (ofHashes H k) k p V = BonsaiSpec.Scheme.otsSign H k p V := rfl

theorem xmssSign_ofHashes (p : Position) (V : Node) :
    xmssSign H (ofHashes H k) k p V = BonsaiSpec.Scheme.xmssSign H k p V := rfl

theorem signedNode_ofHashes (p : Position) :
    signedNode H (ofHashes H k) k p = BonsaiSpec.Scheme.signedNode H k p := rfl

theorem structureAt_ofHashes (J : UInt32) :
    structureAt H (ofHashes H k) k J = BonsaiProof.Scheme.structureAt H k J := rfl

/-- **Conformance of the honest structure.** -/
theorem structureOn_ofHashes (positions : List UInt32) :
    structureOn H (ofHashes H k) k positions = BonsaiProof.Scheme.structureOn H k positions := rfl

/-- **Conformance of signing** on a message with its context. -/
theorem signMessageWithContext_ofHashes (sk : SecretKey) (M' : Bytes) :
    signMessageWithContext H (ofHashes H sk.toSeeds) sk M' =
      BonsaiSpec.Scheme.signMessageWithContext H sk M' := rfl

theorem signDetail_ofHashes (sk : SecretKey) (ctx M : Bytes) :
    signDetail H (ofHashes H sk.toSeeds) sk ctx M = BonsaiSpec.Scheme.signDetail H sk ctx M := rfl

/-- **Conformance of signing.** -/
theorem sign_ofHashes (sk : SecretKey) (ctx M : Bytes) :
    sign H (ofHashes H sk.toSeeds) sk ctx M = BonsaiSpec.Scheme.sign H sk ctx M := rfl

end Cells

end BonsaiProof.Scheme
