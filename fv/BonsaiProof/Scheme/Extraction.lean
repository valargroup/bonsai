import BonsaiProof.Scheme.Honest
import BonsaiProof.Generic.EncodingAntichain
import BonsaiProof.Generic.ChainExtraction
import BonsaiProof.Generic.HypertreeExtraction
import BonsaiProof.Generic.ForsExtraction

/-!
# Extraction

Every signature that verifies under an honestly generated public key shows one of a fixed list of
events relative to the honest structure.

Source: spec section 6; lemmas L1 and L3 to L5 and the chain extraction of
`fv/sphincs-roadmap.typ`, through `BonsaiProof/Generic/`, with L3 in its form for a pruned tree
(`BonsaiProof/Generic/PrunedExtraction.lean`).

Everything here is deterministic and holds for an arbitrary hash family `H : Hashes Id`, in both
key modes.

- `Collision H honest forged` is the shape of the collision events: two calls of one role with
  one address, different payloads and the same result.
- `Forged` names the values that verification computes from a signature. They are
  functions of the signature, the position and the public seed only, and every forged call of
  an event is stated with them.
- `XmssEvent` (seven events of one layer), `ForsEvent` (four events of the FORS part) and `Event`
  (an event of a layer or of FORS, on the path of the position of the digest) are the events.
- `xmss_sound` is the extraction for one layer and `fors_sound` the extraction for FORS.
- `extraction` is the headline theorem, and `extraction_keyGen` its form for a key from `keyGen`.

The events:

| Event | Constructor |
| --- | --- |
| H collision at an honest tree node | `XmssEvent.treeCollision` |
| H collision at an honest FORS node | `ForsEvent.treeCollision` |
| H preimage of a derived sibling (regular) | `XmssEvent.siblingPreimage` |
| T collision at a FORS public key | `ForsEvent.rootsCollision` |
| T collision at a one-time public key | `XmssEvent.otsKeyCollision` |
| F collision at a FORS leaf | `ForsEvent.leafCollision` |
| digit-hash collision | `XmssEvent.digitCollision` |
| F collision in a chain | `XmssEvent.chainCollision` |
| hidden chain value | `XmssEvent.hiddenChainValue` |
| honest counter search exhausted | `XmssEvent.searchExhausted` |
| all FORS secrets honest | `ForsEvent.secretsHonest` |
-/

namespace BonsaiProof.Scheme

open BonsaiSpec.Scheme BonsaiProof.Generic

/-! ## Collisions -/

/-- `Collision H honest forged`: two calls of one role, F, G, H or T, with one public seed and
one address and different payloads, that give the same result under `H`. The first call is the
honest one. -/
inductive Collision (H : Hashes Id) : Call → Call → Prop
  /-- Two inputs of F at one address. -/
  | F (S : Node) (A : Address) (X X' : Node) (ne : X' ≠ X) (eq : H.F S A X' = H.F S A X) :
    Collision H (.F S A X) (.F S A X')
  /-- Two pairs (node, counter) of the digit hash G at one address. -/
  | G (S : Node) (A : Address) (V : Node) (c : UInt32) (V' : Node) (c' : UInt32)
    (ne : (V', c') ≠ (V, c)) (eq : H.G S A V' c' = H.G S A V c) :
    Collision H (.G S A V c) (.G S A V' c')
  /-- Two pairs of children of H at one address. -/
  | H (S : Node) (A : Address) (L R L' R' : Node) (ne : (L', R') ≠ (L, R))
    (eq : H.H S A L' R' = H.H S A L R) : Collision H (.H S A L R) (.H S A L' R')
  /-- Two inputs of T at one address. -/
  | T (S : Node) (A : Address) (X X' : Array Node) (ne : X' ≠ X) (eq : H.T S A X' = H.T S A X) :
    Collision H (.T S A X) (.T S A X')

/-! ## The values that verification computes from a signature -/

/-- The absolute index of the leaf that FORS index `indices[t]` selects in tree `t`. -/
def forsIndex (indices : Vector ℕ 18) (t : Fin 18) : ℕ := 2 ^ forsHeight * t + indices[t]

namespace Forged

variable (H : Hashes Id) (S : Node) (p : Position)

section Xmss

variable (V : Node) {h : ℕ} (sig : XmssSig h)

/-- The digit hash that verification computes for one layer: of the node `V` that the layer
signs and the counter of the signature. -/
def digitHash : Node := (BonsaiSpec.Scheme.digitHash H S p V sig.counter).run

/-- Digit `i` of that digit hash: the step at which chain value `i` of the signature enters its
chain. -/
def digit (i : ℕ) : ℕ := BonsaiSpec.Scheme.digit (digitHash H S p V sig) i

/-- The value at step `s` that verification computes in chain `i`, from the chain value of the
signature at step `digit i`. -/
def chainValue (i : Fin 53) (s : ℕ) : Node :=
  (chain H S p i sig.chains[i] (digit H S p V sig i) s).run

/-- The 53 chain ends that verification computes. -/
def chainEnds : Vector Node 53 := Vector.ofFn fun i => chainValue H S p V sig i chainSteps

/-- The one-time public key that verification computes: a leaf of the tree of `p`. -/
def otsLeaf : Node := (otsPublicKey H S p (chainEnds H S p V sig)).run

/-- The node at height `j` that verification computes on the path of the leaf of `p`. -/
def treeNode (j : ℕ) : Node :=
  MerkleExtraction.nodeAt (treeParentFn H S p) 0 p.leaf.toNat (otsLeaf H S p V sig) sig.path.toList
    j

/-- The children, in order, from which verification computes its node at height `j + 1`: its node
at height `j` and sibling `j` of the signature. -/
def treeChildren (j : Fin h) : Node × Node :=
  MerkleExtraction.children (p.leaf.toNat / 2 ^ j.val) (treeNode H S p V sig j) sig.path[j]

/-- The root that verification computes for the layer. -/
def root : Node := treeNode H S p V sig h

end Xmss

section Fors

variable (indices : Vector ℕ 18) (proofs : Vector ForsProof 18)

/-- The FORS leaf that verification computes in tree `t`, from the secret of the signature. -/
def forsLeaf (t : Fin 18) : Node :=
  (BonsaiSpec.Scheme.forsLeaf H S p (forsIndex indices t) proofs[t].secret).run

/-- The node at height `j` that verification computes in FORS tree `t`. -/
def forsNode (t : Fin 18) (j : ℕ) : Node :=
  MerkleExtraction.nodeAt (forsParentFn H S p) 0 (forsIndex indices t)
    (forsLeaf H S p indices proofs t)
    proofs[t].path.toList j

/-- The children, in order, from which verification computes its node at height `j + 1` of FORS
tree `t`. -/
def forsChildren (t : Fin 18) (j : Fin forsHeight) : Node × Node :=
  MerkleExtraction.children (forsIndex indices t / 2 ^ j.val) (forsNode H S p indices proofs t j)
    proofs[t].path[j]

/-- The eighteen FORS roots that verification computes. -/
def forsRoots : Vector Node 18 :=
  Vector.ofFn fun t => forsNode H S p indices proofs t forsHeight

/-- The FORS public key that verification computes. -/
def forsPk : Node := (forsPublicKey H S p (forsRoots H S p indices proofs)).run

end Fors

/-- The node that verification makes each layer sign, for the position `J` and the FORS
`indices`: the FORS public key computed from the signature at layer 0, and at layers 1 and 2 the
root computed for the layer below. -/
def signed (J : UInt32) (indices : Vector ℕ 18) (σ : Signature) : Fin 3 → Node
  | 0 => forsPk H S (pathPos J 0) indices σ.fors
  | 1 => root H S (pathPos J 0) (forsPk H S (pathPos J 0) indices σ.fors) σ.layer0
  | 2 => root H S (pathPos J 1)
      (root H S (pathPos J 0) (forsPk H S (pathPos J 0) indices σ.fors) σ.layer0) σ.layer1

/-- The root that verification computes for a layer is the fold of its path. -/
theorem root_eq_fold (V : Node) {h : ℕ} (sig : XmssSig h) :
    root H S p V sig =
      MerkleExtraction.fold (treeParentFn H S p) 0 p.leaf.toNat (otsLeaf H S p V sig)
        sig.path.toList := by
  rw [root, treeNode, ← MerkleExtraction.nodeAt_length, Vector.length_toList]

/-- `xmssRootFromSig` in terms of the values above: the layer is accepted exactly when the digit
hash qualifies, and then the result is `root`. -/
theorem xmssRootFromSig_run (V : Node) (sig : XmssSig (height p.layer)) :
    (xmssRootFromSig H S p V sig).run =
      if qualifies (digitHash H S p V sig) then some (root H S p V sig) else none := by
  rw [root_eq_fold]
  simp only [xmssRootFromSig, otsPublicKeyFromSig, Id.run_bind]
  by_cases hq : qualifies (digitHash H S p V sig) = true
  · have hq' : qualifies (BonsaiSpec.Scheme.digitHash H S p V sig.counter).run = true := hq
    simp only [hq, hq', ite_true, Id.run_bind, Vector.idRun_ofFnM, Id.run_map]
    exact congrArg some (SpecLemmas.rootFromPath_run _ _ _ _ _)
  · have hq' : ¬ qualifies (BonsaiSpec.Scheme.digitHash H S p V sig.counter).run = true := hq
    simp only [hq, hq']
    rfl

/-- The FORS root that verification computes is the fold of the path of the proof. -/
theorem forsNode_height (indices : Vector ℕ 18) (proofs : Vector ForsProof 18) (t : Fin 18) :
    forsNode H S p indices proofs t forsHeight =
      MerkleExtraction.fold (forsParentFn H S p) 0 (forsIndex indices t)
        (forsLeaf H S p indices proofs t)
        proofs[t].path.toList := by
  rw [forsNode, ← MerkleExtraction.nodeAt_length, Vector.length_toList]

/-- `forsRootFromProof` is the FORS root above. -/
theorem forsRootFromProof_run (indices : Vector ℕ 18) (proofs : Vector ForsProof 18)
    (t : Fin 18) :
    (forsRootFromProof H S p t indices[t] proofs[t]).run =
      forsNode H S p indices proofs t forsHeight := by
  rw [forsNode_height]
  exact SpecLemmas.rootFromPath_run _ _ _ _ _

/-- `forsPublicKeyFromSig` is `forsPk`. -/
theorem forsPublicKeyFromSig_run (indices : Vector ℕ 18) (proofs : Vector ForsProof 18) :
    (forsPublicKeyFromSig H S p indices proofs).run = forsPk H S p indices proofs := by
  simp only [forsPublicKeyFromSig, Id.run_bind, Vector.idRun_ofFnM, forsPk, forsRoots,
    forsRootFromProof_run]

end Forged

/-! ## Events -/

/-- The events of one layer. The position `p` names the one-time key of the layer on the path, `V'`
is the node that verification makes the layer sign, and `sig` is the part of the signature for the
layer. Each event compares the values that verification computes (`Forged`) with the honest values
at `p` (`Honest`). -/
inductive XmssEvent (H : Hashes Id) (k : Seeds) (p : Position) (V' : Node) {h : ℕ}
    (sig : XmssSig h) : Prop
  /-- **H collision at an honest tree node** (L3, L3P). The node at height `j + 1` on the path
  of the leaf of `p` is one that the key builds: a node of the built slice, or the leftmost node
  above it (`slice`; for a custody key, every node of the path). There the honest value is H of
  the honest children, and the children that verification computes are different and have the
  same H. -/
  | treeCollision (j : Fin h)
    (slice : p.leaf.toNat / 2 ^ (j.val + 1) < 2 ^ (builtHeight k.mode p.layer - (j.val + 1)))
    (honest : Honest.treeNode H k p (j + 1) (p.leaf.toNat / 2 ^ (j.val + 1)) =
      (H.H k.S (p.treeNode (j + 1) (p.leaf.toNat / 2 ^ (j.val + 1)))
        (Honest.treeNode H k p j (2 * (p.leaf.toNat / 2 ^ (j.val + 1))))
        (Honest.treeNode H k p j (2 * (p.leaf.toNat / 2 ^ (j.val + 1)) + 1))).run)
    (collision : Collision H
      (.H k.S (p.treeNode (j + 1) (p.leaf.toNat / 2 ^ (j.val + 1)))
        (Honest.treeNode H k p j (2 * (p.leaf.toNat / 2 ^ (j.val + 1))))
        (Honest.treeNode H k p j (2 * (p.leaf.toNat / 2 ^ (j.val + 1)) + 1)))
      (.H k.S (p.treeNode (j + 1) (p.leaf.toNat / 2 ^ (j.val + 1)))
        (Forged.treeChildren H k.S p V' sig j).1 (Forged.treeChildren H k.S p V' sig j).2))
  /-- **H preimage of a derived sibling** (L3P, regular keys only). The path of
  the leaf of `p` leaves the built slice: at height `j + 1`, at or above the live height, it
  passes index 1, the position of a derived sibling. H at the address of that position, of the
  children that verification computes, is the value of the derived sibling. -/
  | siblingPreimage (j : Fin h) (regular : k.mode = .regular)
    (above : liveHeight p.layer ≤ j + 1) (below : j + 1 < h)
    (index : p.leaf.toNat / 2 ^ (j.val + 1) = 1)
    (preimage : H.H k.S (p.treeNode (j + 1) 1)
        (Forged.treeChildren H k.S p V' sig j).1 (Forged.treeChildren H k.S p V' sig j).2 =
      derivedSibling H k.S k.skPrf p (j + 1))
  /-- **T collision in a one-time public key** (L4). The chain ends that
  verification computes differ from the honest chain ends and have the same T at the address of
  the one-time public key at `p`. -/
  | otsKeyCollision (live : Live k p)
    (collision : Collision H
      (.T k.S p.otsPublicKey (Honest.chainEnds H k p).toArray)
      (.T k.S p.otsPublicKey (Forged.chainEnds H k.S p V' sig).toArray))
  /-- **Honest search exhausted.** The honest counter search of the one-time key at `p`, for the
  node it signs, finds no counter: an honest signer gives no signature through `p`. -/
  | searchExhausted (live : Live k p) (exhausted : Honest.counter H k p = none)
  /-- **Digit-hash collision**. The honest search finds the counter `c`. The
  node and counter of the forgery differ from the honest node and `c`, and have the same digit
  hash. -/
  | digitCollision (live : Live k p) (c : UInt32) (d : Vector ℕ 53)
    (counter : Honest.counter H k p = some (c, d))
    (collision : Collision H
      (.G k.S p.digitHash (Honest.signedNode H k p) c)
      (.G k.S p.digitHash V' sig.counter))
  /-- **F collision in a chain** (L1, CHAIN). The honest search finds digits `d`,
  and digit `i` of the forgery is below `d[i]`. At some step `s` from the digit of the forgery,
  the chain value that verification computes differs from the honest chain value and has the
  same F at the address of step `s`. -/
  | chainCollision (live : Live k p) (c : UInt32) (d : Vector ℕ 53)
    (counter : Honest.counter H k p = some (c, d))
    (i : Fin 53) (below : Forged.digit H k.S p V' sig i < d[i])
    (s : ℕ) (ge : Forged.digit H k.S p V' sig i ≤ s) (lt : s < chainSteps)
    (collision : Collision H
      (.F k.S (p.chainStep i s) (Honest.chainValue H k p i s))
      (.F k.S (p.chainStep i s) (Forged.chainValue H k.S p V' sig i s)))
  /-- **Hidden chain value** (L1, CHAIN). The honest search finds digits `d`.
  Digit `i` of the forgery is below `d[i]`, and chain value `i` of the signature is the honest
  chain value at that step: a value below the one an honest signature shows. -/
  | hiddenChainValue (live : Live k p) (c : UInt32) (d : Vector ℕ 53)
    (counter : Honest.counter H k p = some (c, d))
    (i : Fin 53) (below : Forged.digit H k.S p V' sig i < d[i])
    (value : sig.chains[i] = Honest.chainValue H k p i (Forged.digit H k.S p V' sig i))

/-- The events of the FORS part of a signature, for the FORS instance at `p`, the indices of the
digest and the eighteen proofs. -/
inductive ForsEvent (H : Hashes Id) (k : Seeds) (p : Position) (indices : Vector ℕ 18)
    (proofs : Vector ForsProof 18) : Prop
  /-- **T collision in the FORS public key** (L5 a). The roots that
  verification computes differ from the honest roots and have the same T at the address of the
  FORS public key at `p`. -/
  | rootsCollision
    (collision : Collision H
      (.T k.S p.forsRoots (Honest.forsRoots H k p).toArray)
      (.T k.S p.forsRoots (Forged.forsRoots H k.S p indices proofs).toArray))
  /-- **H collision at an honest FORS node** (L5 b, L3). In tree `t`, at the node
  at height `j + 1` on the path of the selected leaf, the children that verification computes
  differ from the honest children and have the same H. -/
  | treeCollision (t : Fin 18) (j : Fin forsHeight)
    (collision : Collision H
      (.H k.S (p.forsNode (j + 1) (forsIndex indices t / 2 ^ (j.val + 1)))
        (Honest.forsNode H k p j (2 * (forsIndex indices t / 2 ^ (j.val + 1))))
        (Honest.forsNode H k p j (2 * (forsIndex indices t / 2 ^ (j.val + 1)) + 1)))
      (.H k.S (p.forsNode (j + 1) (forsIndex indices t / 2 ^ (j.val + 1)))
        (Forged.forsChildren H k.S p indices proofs t j).1
        (Forged.forsChildren H k.S p indices proofs t j).2))
  /-- **F collision at a FORS leaf** (L5 c). In tree `t`, the secret of the
  signature differs from the honest secret at the selected leaf and has the same F at the address
  of that leaf. -/
  | leafCollision (t : Fin 18)
    (collision : Collision H
      (.F k.S (p.forsNode 0 (forsIndex indices t)) (Honest.forsSecret H k p (forsIndex indices t)))
      (.F k.S (p.forsNode 0 (forsIndex indices t)) proofs[t].secret))
  /-- **All FORS secrets honest** (L5 d). Every secret of the signature is the honest FORS
  secret at the selected leaf of its tree. -/
  | secretsHonest
    (secrets : ∀ t : Fin 18, proofs[t].secret = Honest.forsSecret H k p (forsIndex indices t))

/-- The events of a signature, for the position `J` and the FORS `indices` of its digest, against
the honest structure of the seeds `k`. -/
inductive Event (H : Hashes Id) (k : Seeds) (J : UInt32) (indices : Vector ℕ 18)
    (σ : Signature) : Prop
  /-- An event of layer `ℓ`, at the position of the path of `J` in that layer. The root that
  verification computes for layer `ℓ` is the honest root, so every layer above signs its honest
  node, and the leaves of the path in the layers above are in the built slice. -/
  | xmss (ℓ : Fin 3) (above : ∀ ℓ' : Fin 3, ℓ < ℓ' → Live k (pathPos J ℓ'))
    (root : Forged.root H k.S (pathPos J ℓ) (Forged.signed H k.S J indices σ ℓ) (sigLayer σ ℓ) =
      Honest.treeRoot H k (pathPos J ℓ))
    (event : XmssEvent H k (pathPos J ℓ) (Forged.signed H k.S J indices σ ℓ) (sigLayer σ ℓ))
  /-- An event of the FORS instance at `J`. The FORS public key that verification computes is
  the honest one, so every layer signs its honest node, and the leaves of the path in all layers
  are in the built slice. -/
  | fors (live : ∀ ℓ : Fin 3, Live k (pathPos J ℓ))
    (publicKey : Forged.forsPk H k.S (pathPos J 0) indices σ.fors = Honest.forsPk H k (pathPos J 0))
    (event : ForsEvent H k (pathPos J 0) indices σ.fors)

/-! ## One layer -/

/-- **Extraction for one layer** (L3, L3P, L1, CHAIN; the step of L4). The layer of the
signature recomputes the honest root of the tree of `p` from the node `V'`. Then `V'` is the
node that the honest one-time key at `p` signs and the leaf of `p` is in the built slice, or
the layer shows one of the events of `XmssEvent`. -/
theorem xmss_sound (H : Hashes Id) (k : Seeds) (p : Position)
    (hleaf : p.leaf.toNat < 2 ^ height p.layer) (sig : XmssSig (height p.layer)) (V' : Node)
    (hrec : (xmssRootFromSig H k.S p V' sig).run = some (Honest.treeRoot H k p)) :
    (V' = Honest.signedNode H k p ∧ Live k p) ∨ XmssEvent H k p V' sig := by
  rw [Forged.xmssRootFromSig_run] at hrec
  split at hrec
  case isFalse => exact absurd hrec (by simp)
  rename_i hq
  have hroot : Forged.root H k.S p V' sig = Honest.treeRoot H k p := Option.some.inj hrec
  have hlen : sig.path.toList.length = height p.layer := Vector.length_toList
  rw [Forged.root_eq_fold] at hroot
  rw [← hlen] at hleaf
  have hfold : MerkleExtraction.fold (treeParentFn H k.S p) 0 p.leaf.toNat
    (Forged.otsLeaf H k.S p V' sig)
      sig.path.toList =
      PrunedExtraction.prunedNode (fun i => Honest.otsLeaf H k { p with leaf := i.toUInt32 })
        (treeParentFn H k.S p) (fun h => (derivedSibling H k.S k.skPrf p h).run)
        (builtHeight k.mode p.layer) sig.path.toList.length 0 := by
    rw [hroot, hlen]
    rfl
  rcases PrunedExtraction.pruned_fold_cases _ _ _ _ _ _ _ hleaf hfold with
    ⟨hlive, hx⟩ | ⟨j, L, R, hslice, hc⟩ | ⟨h, hb, hh, hidx, hnode⟩
  · -- The leaf is in the built slice and is the honest one-time public key.
    have hleafEq : Forged.otsLeaf H k.S p V' sig = Honest.otsLeaf H k p := by
      rw [hx]
      simp
    rw [Honest.otsLeaf_eq] at hleafEq
    by_cases hends : Forged.chainEnds H k.S p V' sig = Honest.chainEnds H k p
    · cases hcount : Honest.counter H k p with
      | none => exact Or.inr (.searchExhausted hlive hcount)
      | some cd =>
        obtain ⟨c, d⟩ := cd
        obtain ⟨hqual, hd, -⟩ := (OneTimeUse.otsCounter_eq_some H k.S p _ c d).mp hcount
        by_cases hVc : (V', sig.counter) = (Honest.signedNode H k p, c)
        · exact Or.inl ⟨(Prod.mk.inj hVc).1, hlive⟩
        · right
          by_cases hdig : digits (Forged.digitHash H k.S p V' sig) = d
          · have hG : Forged.digitHash H k.S p V' sig =
                (digitHash H k.S p (Honest.signedNode H k p) c).run :=
              eq_of_digits_eq _ _ (isLeadingBitZero_of_qualifies hq)
                (isLeadingBitZero_of_qualifies hqual) (hdig.trans hd)
            exact .digitCollision hlive c d hcount (.G _ _ _ _ _ _ hVc hG)
          · have hsum : d.toList.sum =
                (digits (Forged.digitHash H k.S p V' sig)).toList.sum := by
              rw [hd, sum_digits_of_qualifies hqual, sum_digits_of_qualifies hq]
            obtain ⟨i, hi⟩ := EncodingAntichain.Vector.exists_lt_of_sum_eq hsum (Ne.symm hdig)
            rw [digits_getElem] at hi
            have hend : Forged.chainValue H k.S p V' sig i chainSteps =
                Honest.chainValue H k p i chainSteps := by
              have := congrArg (fun v : Vector Node 53 => v[i]) hends
              simpa [Forged.chainEnds, Honest.chainEnds] using this
            rw [Forged.chainValue, SpecLemmas.chain_run, Honest.chainValue_eq] at hend
            rcases ChainExtraction.chain_extraction (chainStepFn H k.S p i) (otsSecret H k p i).run
                sig.chains[i] (digit_le _ _) hend with hx | ⟨s, hlo, hhi, hne, heq, -⟩
            · exact .hiddenChainValue hlive c d hcount i hi
                (hx.trans (Honest.chainValue_eq H k p i _).symm)
            · refine .chainCollision hlive c d hcount i hi s hlo hhi (.F _ _ _ _ ?_ ?_)
              · rw [Forged.chainValue, SpecLemmas.chain_run, Honest.chainValue_eq]
                exact hne
              · rw [Forged.chainValue, SpecLemmas.chain_run, Honest.chainValue_eq]
                exact heq
    · exact Or.inr (.otsKeyCollision hlive
        (.T _ _ _ _ (fun h => hends (Vector.toArray_inj.mp h)) hleafEq))
  · -- A collision at a position whose honest value is a parent.
    right
    have hj : j < height p.layer := hlen ▸ hc.lt
    have hcomp : (L, R) = Forged.treeChildren H k.S p V' sig ⟨j, hj⟩ := by
      rw [hc.computed]
      simp [Forged.treeChildren, Forged.treeNode]
    have hne := hc.ne
    have heq := hc.eq
    have hpar := hc.honest
    simp only [Nat.zero_add] at hne heq hpar
    have hL : L = (Forged.treeChildren H k.S p V' sig ⟨j, hj⟩).1 := congrArg Prod.fst hcomp
    have hR : R = (Forged.treeChildren H k.S p V' sig ⟨j, hj⟩).2 := congrArg Prod.snd hcomp
    subst hL hR
    exact .treeCollision ⟨j, hj⟩ hslice hpar (.H _ _ _ _ _ _ hne heq)
  · -- The path leaves the built slice.
    right
    cases hmode : k.mode with
    | custody =>
      rw [hmode] at hb
      have : builtHeight .custody p.layer = height p.layer := rfl
      omega
    | regular =>
      rw [hmode] at hb
      have hb' : liveHeight p.layer ≤ h := hb
      have hpos : ∀ ℓ : Fin 3, 1 ≤ liveHeight ℓ := by decide
      have := hpos p.layer
      obtain ⟨j, rfl⟩ : ∃ j, h = j + 1 := ⟨h - 1, by omega⟩
      have hj : j < sig.path.toList.length := by omega
      have hj' : j < height p.layer := by omega
      rw [MerkleExtraction.nodeAt_succ _ _ _ _ _ _ hj, hidx] at hnode
      have hcomp : MerkleExtraction.children (p.leaf.toNat / 2 ^ j)
          (MerkleExtraction.nodeAt (treeParentFn H k.S p) 0 p.leaf.toNat
            (Forged.otsLeaf H k.S p V' sig)
            sig.path.toList j) sig.path.toList[j] =
          Forged.treeChildren H k.S p V' sig ⟨j, hj'⟩ := by
        simp [Forged.treeChildren, Forged.treeNode]
      rw [hcomp, Nat.zero_add] at hnode
      exact .siblingPreimage ⟨j, hj'⟩ hmode hb' (show j + 1 < height p.layer by omega) hidx hnode

/-! ## FORS -/

/-- **Extraction for FORS** (L5, L3). The FORS public key that verification computes from the
proofs is the honest public key of the FORS instance at `p`. Then the FORS part shows one of the
events of `ForsEvent`. -/
theorem fors_sound (H : Hashes Id) (k : Seeds) (p : Position) (indices : Vector ℕ 18)
    (hindices : ∀ t : Fin 18, indices[t] < 2 ^ forsHeight) (proofs : Vector ForsProof 18)
    (hpk : Forged.forsPk H k.S p indices proofs = Honest.forsPk H k p) :
    ForsEvent H k p indices proofs := by
  have hforged : Forged.forsRoots H k.S p indices proofs =
      Vector.ofFn fun t : Fin 18 =>
        ForsExtraction.forgedRoot (fun x s => (forsLeaf H k.S p x s).run) (forsParentFn H k.S p)
          forsHeight t
          indices[t] proofs[t].secret proofs[t].path.toList := by
    simp only [Forged.forsRoots, Forged.forsNode_height]
    rfl
  have heq : (forsPublicKey H k.S p (Vector.ofFn fun t : Fin 18 =>
        ForsExtraction.forgedRoot (fun x s => (forsLeaf H k.S p x s).run) (forsParentFn H k.S p)
          forsHeight t
          indices[t] proofs[t].secret proofs[t].path.toList)).run =
      (forsPublicKey H k.S p (Vector.ofFn fun t : Fin 18 =>
        ForsExtraction.honestRoot (fun x s => (forsLeaf H k.S p x s).run) (forsParentFn H k.S p)
          forsHeight
          (Honest.forsSecret H k p) t)).run := by
    rw [← hforged]
    exact hpk
  rcases ForsExtraction.fors_extraction (fun x s => (forsLeaf H k.S p x s).run)
    (forsParentFn H k.S p)
      (fun roots : Fin 18 → Node => (forsPublicKey H k.S p (Vector.ofFn roots)).run) forsHeight
      (Honest.forsSecret H k p) (fun t => indices[t]) (fun t => proofs[t].secret)
      (fun t => proofs[t].path.toList) hindices (fun t => Vector.length_toList) heq with
    ⟨hne, hcol⟩ | ⟨t, j, L, R, hc⟩ | ⟨t, hne, hleaf⟩ | hall
  · refine .rootsCollision (.T _ _ _ _ ?_ hpk)
    intro h
    apply hne
    have h' := Vector.toArray_inj.mp h
    rw [hforged] at h'
    funext t
    have := congrArg (fun v : Vector Node 18 => v[t]) h'
    simp only [Honest.forsRoots, Fin.getElem_fin, Vector.getElem_ofFn] at this
    exact this
  · have hj : j < forsHeight := by
      have := hc.lt
      rwa [Vector.length_toList] at this
    have hcomp : (L, R) = Forged.forsChildren H k.S p indices proofs t ⟨j, hj⟩ := by
      rw [hc.computed]
      simp [Forged.forsChildren, Forged.forsNode, Forged.forsLeaf, forsIndex]
    have hne := hc.ne
    have heq' := hc.eq
    simp only [Nat.zero_add] at hne heq'
    have hL : L = (Forged.forsChildren H k.S p indices proofs t ⟨j, hj⟩).1 :=
      congrArg Prod.fst hcomp
    have hR : R = (Forged.forsChildren H k.S p indices proofs t ⟨j, hj⟩).2 :=
      congrArg Prod.snd hcomp
    subst hL hR
    exact .treeCollision t ⟨j, hj⟩ (.H _ _ _ _ _ _ hne heq')
  · exact .leafCollision t (.F _ _ _ _ hne hleaf)
  · exact .secretsHonest hall

/-! ## The hypertree -/

/-- One layer of the hypertree as a layer of L4: verification of the layer, the honest signed
node and root, the events of the layer, and for a layer without an event that its leaf is in the
built slice. -/
def layerOf (H : Hashes Id) (k : Seeds) (p : Position) (sig : XmssSig (height p.layer)) :
    HypertreeExtraction.Layer Node where
  recover V := (xmssRootFromSig H k.S p V sig).run
  signed := Honest.signedNode H k p
  root := Honest.treeRoot H k p
  Clean := Live k p
  Bad V := XmssEvent H k p V sig

/-- The three layers on the path of `J`, bottom layer first. -/
def layers (H : Hashes Id) (k : Seeds) (J : UInt32) (σ : Signature) :
    List (HypertreeExtraction.Layer Node) :=
  [layerOf H k (pathPos J 0) σ.layer0, layerOf H k (pathPos J 1) σ.layer1,
    layerOf H k (pathPos J 2) σ.layer2]

/-- Each layer on the path is sound in the sense of L4: `xmss_sound`. -/
theorem layers_sound (H : Hashes Id) (k : Seeds) (J : UInt32) (σ : Signature) :
    ∀ L ∈ layers H k J σ, L.Sound := by
  intro L hL
  simp only [layers, List.mem_cons, List.not_mem_nil, or_false] at hL
  rcases hL with rfl | rfl | rfl
  · exact fun V hrec => xmss_sound H k (pathPos J 0) (pathPos_leaf_lt J 0) σ.layer0 V hrec
  · exact fun V hrec => xmss_sound H k (pathPos J 1) (pathPos_leaf_lt J 1) σ.layer1 V hrec
  · exact fun V hrec => xmss_sound H k (pathPos J 2) (pathPos_leaf_lt J 2) σ.layer2 V hrec

/-- The honest structure on the path is linked (OTS1): the honest root of each tree is the node
that the one-time key above it signs, and the honest root of the top tree is `PK.root`. -/
theorem layers_linked (H : Hashes Id) (k : Seeds) (J : UInt32) (σ : Signature) :
    HypertreeExtraction.Linked (layers H k J σ) (xmssRoot H k 2 0).run :=
  ⟨(Honest.signedNode_pathPos_one H k J).symm, (Honest.signedNode_pathPos_two H k J).symm,
    Honest.treeRoot_pathPos_two H k J, trivial⟩

/-- Verification of three layers that succeed in turn is the climb of L4 through them. -/
theorem climb_three {α : Type} (L₀ L₁ L₂ : HypertreeExtraction.Layer α) (V₀ V₁ V₂ V₃ : α)
    (h₀ : L₀.recover V₀ = some V₁) (h₁ : L₁.recover V₁ = some V₂) (h₂ : L₂.recover V₂ = some V₃) :
    HypertreeExtraction.climb [L₀, L₁, L₂] V₀ = some V₃ := by
  simp [HypertreeExtraction.climb_cons, h₀, h₁, h₂]

/-- A verifying signature climbs the three layers on the path of its position, from the FORS
public key that verification computes to `PK.root`. -/
theorem verifySignature_climb (H : Hashes Id) (k : Seeds) (pk : PublicKey) (hS : pk.S = k.S)
    (M' : Bytes) (σ : Signature) (hverify : (verifySignature H pk M' σ).run = true) :
    HypertreeExtraction.climb (layers H k (positionJ (messageDigest H σ.R pk M').run) σ)
      (Forged.signed H k.S (positionJ (messageDigest H σ.R pk M').run)
        (forsIndices (messageDigest H σ.R pk M').run) σ 0) = some pk.root := by
  simp only [verifySignature, Id.run_bind, hS] at hverify
  generalize (messageDigest H σ.R pk M').run = D at hverify ⊢
  rw [Forged.forsPublicKeyFromSig_run] at hverify
  split at hverify
  · rename_i V₁ h₁
    simp only [Id.run_bind] at hverify
    split at hverify
    · rename_i V₂ h₂
      simp only [Id.run_bind] at hverify
      split at hverify
      · rename_i V₃ h₃
        have h : V₃ = pk.root := by simpa using hverify
        rw [← h]
        exact climb_three (layerOf H k (pathPos (positionJ D) 0) σ.layer0)
          (layerOf H k (pathPos (positionJ D) 1) σ.layer1)
          (layerOf H k (pathPos (positionJ D) 2) σ.layer2) _ _ _ _ h₁ h₂ h₃
      · exact absurd hverify (by simp)
    · exact absurd hverify (by simp)
  · exact absurd hverify (by simp)

/-- The root that a layer recomputes, when it accepts, is the root of `Forged`.
-/
theorem recover_eq_root (H : Hashes Id) (S : Node) (p : Position) (V V₁ : Node)
    (sig : XmssSig (height p.layer)) (h : (xmssRootFromSig H S p V sig).run = some V₁) :
    V₁ = Forged.root H S p V sig := by
  rw [Forged.xmssRootFromSig_run] at h
  split at h
  · exact (Option.some.inj h).symm
  · exact absurd h (by simp)

/-! ## The headline theorem -/

/-- **Extraction along a path** (L4 over the three layers, then L5). The three layers on the path
of `J` recompute `PK.root`, as key generation computes it, from the FORS public key that
verification computes. Then the signature shows one of the events of `Event`. -/
theorem extraction_of_climb (H : Hashes Id) (k : Seeds) (J : UInt32) (indices : Vector ℕ 18)
    (hindices : ∀ t : Fin 18, indices[t] < 2 ^ forsHeight) (σ : Signature)
    (hclimb : HypertreeExtraction.climb (layers H k J σ) (Forged.signed H k.S J indices σ 0) =
      some (xmssRoot H k 2 0).run) :
    Event H k J indices σ := by
  rcases HypertreeExtraction.hypertree_extraction (layers H k J σ) _ _ (layers_sound H k J σ)
      (layers_linked H k J σ) hclimb with
    ⟨hV, hclean⟩ | ⟨j, L, V', hj, hV', hroot, hbad, hclean⟩
  · have hlive : ∀ ℓ : Fin 3, Live k (pathPos J ℓ)
      | 0 => hclean (layerOf H k (pathPos J 0) σ.layer0) (by simp [layers])
      | 1 => hclean (layerOf H k (pathPos J 1) σ.layer1) (by simp [layers])
      | 2 => hclean (layerOf H k (pathPos J 2) σ.layer2) (by simp [layers])
    have hpk : Forged.forsPk H k.S (pathPos J 0) indices σ.fors = Honest.forsPk H k (pathPos J 0) :=
      hV.trans (Honest.signedNode_pathPos_zero H k J)
    exact .fors hlive hpk (fors_sound H k (pathPos J 0) indices hindices σ.fors hpk)
  · have hsome : ∀ {x y : Node}, some x = some y → y = x := fun h => (Option.some.inj h).symm
    match j, hj, hV', hroot, hclean with
    | 0, hj, hV', hroot, hclean =>
      obtain rfl : layerOf H k (pathPos J 0) σ.layer0 = L := by simpa [layers] using hj
      obtain rfl : V' = Forged.signed H k.S J indices σ 0 := hsome hV'
      refine .xmss 0 ?_ (recover_eq_root _ _ _ _ _ _ hroot).symm hbad
      intro ℓ' hℓ
      match ℓ', hℓ with
      | 1, _ => exact hclean (layerOf H k (pathPos J 1) σ.layer1) (by simp [layers])
      | 2, _ => exact hclean (layerOf H k (pathPos J 2) σ.layer2) (by simp [layers])
    | 1, hj, hV', hroot, hclean =>
      obtain rfl : layerOf H k (pathPos J 1) σ.layer1 = L := by simpa [layers] using hj
      obtain ⟨V₁, h₀, h₁⟩ := Option.bind_eq_some_iff.mp hV'
      obtain rfl : V' = V₁ := hsome h₁
      obtain rfl : V' = Forged.signed H k.S J indices σ 1 := recover_eq_root _ _ _ _ _ _ h₀
      refine .xmss 1 ?_ (recover_eq_root _ _ _ _ _ _ hroot).symm hbad
      intro ℓ' hℓ
      match ℓ', hℓ with
      | 2, _ => exact hclean (layerOf H k (pathPos J 2) σ.layer2) (by simp [layers])
    | 2, hj, hV', hroot, hclean =>
      obtain rfl : layerOf H k (pathPos J 2) σ.layer2 = L := by simpa [layers] using hj
      obtain ⟨V₁, h₀, h₁'⟩ := Option.bind_eq_some_iff.mp hV'
      obtain ⟨V₂, h₁, h₂⟩ := Option.bind_eq_some_iff.mp h₁'
      obtain rfl : V' = V₂ := hsome h₂
      obtain rfl : V₁ = Forged.signed H k.S J indices σ 1 := recover_eq_root _ _ _ _ _ _ h₀
      obtain rfl : V' = Forged.signed H k.S J indices σ 2 := recover_eq_root _ _ _ _ _ _ h₁
      refine .xmss 2 ?_ (recover_eq_root _ _ _ _ _ _ hroot).symm hbad
      intro ℓ' hℓ
      exact absurd hℓ (by omega)
    | j + 3, hj, _, _, _ => simp [layers] at hj

/-- **Extraction** (the events of `Event` are complete). The public key `pk` is honest for the
seeds `k`: its seed is `k.S` and its root is the root of the top tree as key generation computes
it. Then every signature `σ` that verifies for a message with its context `M'` under `pk` shows
one of the events of `Event`, at the position and the FORS indices of the digest of
verification, against the honest structure of `k`.

The theorem holds for every hash family `H` and in both key modes. For a custody key the event
`XmssEvent.siblingPreimage` does not occur, and `Live` holds at every position. -/
theorem extraction (H : Hashes Id) (k : Seeds) (pk : PublicKey) (hS : pk.S = k.S)
    (hroot : pk.root = (xmssRoot H k 2 0).run) (M' : Bytes) (σ : Signature)
    (hverify : (verifySignature H pk M' σ).run = true) :
    Event H k (positionJ (messageDigest H σ.R pk M').run)
      (forsIndices (messageDigest H σ.R pk M').run) σ :=
  extraction_of_climb H k _ _ (forsIndices_lt _) σ
    (hroot ▸ verifySignature_climb H k pk hS M' σ hverify)

/-- The root of a generated key is the root of the top tree for the seeds of the key. -/
theorem keyGen_run_root (H : Hashes Id) (K : MasterKey) (S : Node) (mode : Mode) :
    (keyGen H K S mode).run.root = (xmssRoot H (keyGen H K S mode).run.toSeeds 2 0).run := rfl

/-- **Extraction for a generated key.** Every signature that verifies under the public key of
`keyGen` shows one of the events of `Event` against the honest structure of the seeds of that
key. -/
theorem extraction_keyGen (H : Hashes Id) (K : MasterKey) (S : Node) (mode : Mode)
    (M' : Bytes) (σ : Signature)
    (hverify : (verifySignature H (keyGen H K S mode).run.publicKey M' σ).run = true) :
    Event H (keyGen H K S mode).run.toSeeds
      (positionJ (messageDigest H σ.R (keyGen H K S mode).run.publicKey M').run)
      (forsIndices (messageDigest H σ.R (keyGen H K S mode).run.publicKey M').run) σ :=
  extraction H _ _ rfl (keyGen_run_root H K S mode) M' σ hverify

/-- `verify` accepts only byte strings that decode to a public key and a signature, with a
context of at most 255 bytes, such that `verifySignature` accepts the signature for the message
with its context. -/
theorem verify_run_true (H : Hashes Id) (pk ctx M sig : Bytes)
    (hverify : (verify H pk ctx M sig).run = true) :
    ∃ pk' M' σ, PublicKey.decode pk = some pk' ∧ messageWithContext ctx M = some M' ∧
      Signature.decode sig = some σ ∧ (verifySignature H pk' M' σ).run = true :=
  (SpecLemmas.verify_eq_true_iff H pk ctx M sig).mp hverify

end BonsaiProof.Scheme
