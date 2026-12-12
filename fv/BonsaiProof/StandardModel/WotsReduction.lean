import BonsaiProof.StandardModel.ItsrReduction
import BonsaiProof.StandardModel.WinSplitWots
import BonsaiProof.StandardModel.PlantedStructure
import BonsaiProof.StandardModel.HonestCallScope
import BonsaiProof.Scheme.CellsNatural

/-!
# T6-B: the adversary against the one-time keys

The adversary `redWots H mode A` against `d` instances of WOTS+C at Bonsai
(`BonsaiProof.StandardModel.Collection.wotsC H`), built from an adversary `A` of `game3`.
Compositional finish.

Source: Theorem T6 of `fv/sphincs-roadmap.typ` (the hop G3.4 → G4) and Theorem T8.

**The first stage** (`Wots.choose`) has no public seed. It samples the tables `sec` and `sib` of
`game3` and asks the signing oracle of the game once for every one-time key of the hypertree
(`Counts.InHypertree`, the list `Wots.keys`), with the node that the key signs. It asks no
position outside the hypertree, so it makes at most `q_G` signing queries
(`BonsaiProof/StandardModel/WotsTargetCounts.lean`).

- `Wots.SigSpec` is the signing oracle and the collection oracle, without uniform sampling.
  `Wots.signQ` and `Wots.collQ` are its queries.
- `Wots.memoImpl` answers a signing query at a position that was asked before from a memo, whatever
  the node of the query, and passes every other query on. So the first stage asks each instance
  once, and a query with the zero node at a position that was asked reads the stored answer.
- `Wots.hq` is the hash family of the first stage, run with the zero node as a placeholder seed: a
  call of H or T, read back from its bytes (`Wots.readH`, `Wots.readT`), is a collection query,
  and a derived sibling is read from `sib`.
- `Wots.peekCells sec n` are the cells of pass `n`: a chain value at a key of the hypertree of
  layer `n − 1` is the chain end of the stored answer, a FORS secret is read from `sec`, and a
  FORS leaf is a collection query of F.
- `Wots.pass n` asks the signing oracle at every key of the hypertree of layer `n`, with the node
  that
  `Cells.signedNode` computes over the cells of the pass: the FORS public key at layer 0, and the
  root of the tree below at layers 1 and 2. `Wots.body` is the three passes from layer 0.

The first stage makes no collection query of G and none of F at a chain step.

**The second stage** (`Wots.forge`) receives the public seed. It runs the adversary as `game3`
does, with the randomizer candidates lazily sampled, and signs with `Cells.signMsg` over the cells
`Wots.memoCells`: a chain value is the stored chain end at step `chainSteps` and the stored
signature value at every other step. From the forgery it outputs, for the first layer whose
candidate wins (`Wots.extract`), if verification accepts the forgery, the index of the signing query of the position of that layer, the
node that verification makes the layer sign, and the counter and the chain values of the layer.
-/

open OracleSpec OracleComp ENNReal

namespace BonsaiProof.Scheme.Cells

open BonsaiSpec.Scheme

/-- **The signer on the message with its context over cells**: the signature of
`Cells.signMessageWithContext`, or `none` when a counter search is exhausted. It is
`BonsaiProof.StandardModel.signMsg` with the chain values, the FORS secrets and the FORS leaves
read from the cells `C`. -/
def signMsg {m : Type → Type} [Monad m] (H : Hashes m) (C : Cells m) (sk : SecretKey)
    (M' : Bytes) : m (Option Signature) := do
  return (← signMessageWithContext H C sk M').map (·.signature)

end BonsaiProof.Scheme.Cells

namespace BonsaiProof.StandardModel

open BonsaiSpec BonsaiSpec.Security BonsaiSpec.Scheme BonsaiSpec.Security.Notions
  BonsaiProof.Generic.Wots BonsaiProof.StandardModel.Collection BonsaiProof.Scheme

namespace Wots

/-! ## The oracles of the first stage -/

/-- The answer of the signing oracle: the counter, the signature values and the chain ends, or
`none` if the counter search is exhausted. -/
abbrev Ans := Option (UInt32 × Vector Node 53 × Vector Node 53)

/-- A signing query with its answer. -/
abbrev Entry := Position × Node × Ans

/-- The signing oracle and the collection oracle. -/
abbrev SigSpec := (Position × Node →ₒ Ans) + (BonsaiSpec.Security.Notions.Query →ₒ Node)

/-- The answers of the signing oracle by position. -/
abbrev Memo := Position → Option Ans

/-- A signing query. -/
def signQ (p : Position) (V : Node) : OracleComp SigSpec Ans :=
  SigSpec.query (Sum.inl (p, V))

/-- A collection query. -/
def collQ (q : BonsaiSpec.Security.Notions.Query) : OracleComp SigSpec Node :=
  SigSpec.query (Sum.inr q)

/-- **The memo of the first stage.** A signing query at a position with a stored answer is
answered with it, whatever its node. A signing query at a new position is passed on and its
answer stored. A collection query is passed on. -/
def memoImpl : QueryImpl SigSpec (StateT Memo (OracleComp SigSpec)) where
  toFun
    | .inl q => fun memo =>
      match memo q.1 with
      | some a => pure (a, memo)
      | none => (fun a => (a, Function.update memo q.1 (some a))) <$> signQ q.1 q.2
    | .inr q => fun memo => (fun y => (y, memo)) <$> collQ q

/-! ## The first stage -/

/-- Chain end `i` of an answer, and the zero node if there is none. -/
def endOf (a : Ans) (i : ℕ) : Node :=
  match a with
  | some (_, _, e) => e[i]?.getD zeroNode
  | none => zeroNode

/-- The address and the children of the call of H that a point of BLAKE2s is. -/
def readH (person : Vector UInt8 8) (input : Bytes) : Option (Address × Node × Node) :=
  match Plant.roleCall (.blake2s person input) with
  | some (.H _ A L R) => some (A, L, R)
  | _ => none

/-- The address and the nodes of the call of T that a point of BLAKE2b is. -/
def readT (person : Vector UInt8 16) (input : Bytes) : Option (Address × Array Node) :=
  match Plant.roleCall (.blake2b person input) with
  | some (.T _ A X) => some (A, X)
  | _ => none

/-- **The hash family of the first stage**, run with the zero node as a placeholder public seed: a
call of H or T is a collection query, and a derived sibling is read from `sib`. -/
def hq (H : Hashes Id) (sib : Address → Vector UInt8 64) : Hashes (OracleComp SigSpec) where
  query
    | .blake2s person input =>
      match readH person input with
      | some x => collQ (.H x.1 x.2.1 x.2.2)
      | none => pure zeroNode
    | .blake2b person input =>
      match readT person input with
      | some x => Plant.extend <$> collQ (.T x.1 x.2)
      | none => pure (Plant.extend zeroNode)
    | .blake2bKey40 _ _ _ => pure (Plant.extend zeroNode)
    | .blake2bKey20 key person input => pure (Plant.localK20 H sib key person input)

/-- **The cells of pass `n`.** A chain value at a key of the hypertree of layer `n − 1` is the
chain end of the stored answer, read by a signing query with the zero node. A FORS secret is read
from `sec`, and a FORS leaf is a collection query of F. -/
def peekCells (sec : Address → Node) (n : ℕ) : Cells (OracleComp SigSpec) where
  chainValue p i _ :=
    if p.layer.val + 1 = n ∧ Counts.InHypertree p then (fun a => endOf a i) <$> signQ p zeroNode
    else pure zeroNode
  forsSecret p x := pure (sec (p.forsSecret x))
  forsLeaf p x := collQ (.F (p.forsNode 0 x) (sec (p.forsSecret x)))

/-- The one-time keys of the hypertree, pairwise distinct: the elements of `Counts.keySet`. -/
noncomputable def keys : List Position := Counts.keySet.toList

theorem mem_keys {p : Position} (hp : Counts.InHypertree p) : p ∈ keys :=
  Finset.mem_toList.mpr ((Counts.mem_keySet_iff p).mpr hp)

theorem inHypertree_of_mem_keys {p : Position} (hp : p ∈ keys) : Counts.InHypertree p :=
  (Counts.mem_keySet_iff p).mp (Finset.mem_toList.mp hp)

/-- One step of pass `n`: at a position of layer `n`, the signing query with the node that the
one-time key signs, computed over the cells of the pass. -/
def passStep (H : Hashes Id) (mode : Mode) (sec : Address → Node)
    (sib : Address → Vector UInt8 64) (n : ℕ) (p : Position) : OracleComp SigSpec PUnit :=
  if p.layer.val = n then do
    let V ← Cells.signedNode (hq H sib) (peekCells sec n) (seeds0 mode zeroNode) p
    let _ ← signQ p V
    pure ⟨⟩
  else pure ⟨⟩

/-- Pass `n`: the signing queries of the keys of the hypertree of layer `n`. -/
noncomputable def pass (H : Hashes Id) (mode : Mode) (sec : Address → Node)
    (sib : Address → Vector UInt8 64) (n : ℕ) : OracleComp SigSpec PUnit :=
  keys.forM (passStep H mode sec sib n)

/-- The signing queries of the first stage: the three passes, from layer 0. -/
noncomputable def body (H : Hashes Id) (mode : Mode) (sec : Address → Node)
    (sib : Address → Vector UInt8 64) : OracleComp SigSpec PUnit := do
  pass H mode sec sib 0
  pass H mode sec sib 1
  pass H mode sec sib 2

/-- The state that the first stage hands to the second: the tables `sec` and `sib` and the
answers of the signing oracle by position. -/
abbrev State := (Address → Node) × (Address → Vector UInt8 64) × Memo

/-- **The first stage**: the tables of `game3`, and the signing queries of the keys of the
hypertree under the memo. -/
noncomputable def choose (H : Hashes Id) (mode : Mode) :
    OracleComp (unifSpec + SigSpec) State := do
  let sec ← ($ᵗ (Address → Node) : OracleComp (unifSpec + SigSpec) _)
  let sib ← ($ᵗ (Address → Vector UInt8 64) : OracleComp (unifSpec + SigSpec) _)
  let r ← (((simulateQ memoImpl (body H mode sec sib)).run fun _ => none :
    OracleComp SigSpec (PUnit × Memo)) : OracleComp (unifSpec + SigSpec) (PUnit × Memo))
  return (sec, sib, r.2)

/-! ## The second stage -/

/-- **The cells of the second stage**, from the answers of the signing oracle: a chain value is
the stored chain end at step `chainSteps` and the stored signature value at every other step. A
FORS secret is read from `sec`, and a FORS leaf is F of it under the public seed. -/
def memoCells (H : Hashes Id) (S : Node) (sec : Address → Node) (memo : Memo) : Cells Id where
  chainValue p i t :=
    pure (match memo p with
      | some (some (_, σ, e)) =>
        if t = chainSteps then e[i]?.getD zeroNode else σ[i]?.getD zeroNode
      | _ => zeroNode)
  forsSecret p x := pure (sec (p.forsSecret x))
  forsLeaf p x := H.F S (p.forsNode 0 x) (sec (p.forsSecret x))

/-- The root of the top tree that the second stage computes from the stored chain ends. -/
noncomputable def rootOf (H : Hashes Id) (mode : Mode) (S : Node) (st : State) : Node :=
  (Cells.xmssRoot (hk H S st.1 st.2.1) (memoCells H S st.1 st.2.2) (seeds0 mode S) 2 0).run

/-- The signing oracle of the second stage: `Cells.signMsg` over the stored answers, with the public
roles of the signer of `game3`. -/
noncomputable def sgn (H : Hashes Id) (mode : Mode) (S : Node) (st : State) (M : Bytes) :
    StateT prfSpec.QueryCache ProbComp (Option Bytes) :=
  (·.map Signature.encode) <$> Cells.signMsg (hashes3 H S st.1 st.2.1)
    ((memoCells H S st.1 st.2.2).map (MonadHom.pure _)) (keyOf (seeds0 mode S) (rootOf H mode S st))
    M

/-- The output for layer `ℓ` of the forgery `(M, sig)`: the index of the signing query of the
position of the layer, the node that verification makes the layer sign, and the counter and the
chain values of the layer. -/
noncomputable def candidate (H : Hashes Id) (S root : Node) (signed : List Entry) (M sig : Bytes)
    (ℓ : Fin 3) : Option (ℕ × Node × UInt32 × Vector Node 53) :=
  (Signature.decode sig).map fun σ =>
    (signed.findIdx fun e =>
        e.1 = pathPos (positionJ (messageDigest H σ.R { S, root } M).run) ℓ,
      Forged.signed H S (positionJ (messageDigest H σ.R { S, root } M).run)
        (forsIndices (messageDigest H σ.R { S, root } M).run) σ ℓ,
      (sigLayer σ ℓ).counter, (sigLayer σ ℓ).chains)

/-- The output that names no signing query. -/
def noOut (signed : List Entry) : ℕ × Node × UInt32 × Vector Node 53 :=
  (signed.length, zeroNode, 0, Vector.replicate 53 zeroNode)

/-- The candidate of the first layer that wins. -/
noncomputable def firstWin (H : Hashes Id) (S root : Node) (signed : List Entry) (M sig : Bytes) :
    ℕ × Node × UInt32 × Vector Node 53 :=
  (((List.finRange 3).filterMap (candidate H S root signed M sig)).find? fun out =>
    (wotsC H).Wins S signed out).getD (noOut signed)

/-- **The output of the second stage**: for a forgery that verification accepts, the candidate of
the first layer that wins. The second stage reads no forgery that verification rejects, so it
evaluates the hash functions only where the verification of the forgery does. -/
noncomputable def extract (H : Hashes Id) (S root : Node) (signed : List Entry) (M sig : Bytes) :
    ℕ × Node × UInt32 × Vector Node 53 :=
  if (verifyMsg H (PublicKey.encode ⟨S, root⟩) M sig).run = true then
    firstWin H S root signed M sig
  else noOut signed

/-- **The second stage**: the adversary of `game3` against the signer over the stored answers,
and the output for its forgery. -/
noncomputable def forge (H : Hashes Id) (mode : Mode) (A : Adversary) (signed : List Entry)
    (st : State) (S : Node) : ProbComp (ℕ × Node × UInt32 × Vector Node 53) :=
  (fun z : ((Bytes × Bytes) × QueryLog signSpec) × prfSpec.QueryCache =>
      extract H S (rootOf H mode S st) signed z.1.1.1 z.1.1.2) <$>
    (forgeRun unifS H (sgn H mode S st)
      (keyOf (seeds0 mode S) (rootOf H mode S st)).publicKey.encode A).run ∅

end Wots

/-- **The adversary against `d` instances of WOTS+C at Bonsai.** -/
noncomputable def redWots (H : Hashes Id) (mode : Mode) (A : Adversary) :
    (wotsC H).Adversary where
  State := Wots.State
  choose := Wots.choose H mode
  forge := Wots.forge H mode A

end BonsaiProof.StandardModel
