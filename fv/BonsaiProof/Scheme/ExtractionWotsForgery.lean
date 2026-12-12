import BonsaiProof.Scheme.Extraction

/-!
# Extraction with the one-time signature forgery as one event

The extraction theorem with the three one-time signature events of `XmssEvent` replaced by one
event, `WotsForgery`: a forgery against the one-time key of a layer, in the form in which the
game for `d` instances of WOTS+C counts a win.

Source: lemmas L3 to L5 of `fv/sphincs-roadmap.typ`, through `BonsaiProof/Generic/`, with L3 in
its form for a pruned tree; Theorem T8 of the same notes, whose game for WOTS+C fixes the form of
a win.

**Why the refinement is needed.** A win of the game of WOTS+C (`WotsC.Wins` of
`BonsaiProof/Generic/WotsC.lean`) names a node different from the node that the instance signed, a
counter whose digit hash satisfies the predicate, and chain values that give all the chain ends of
the instance. `XmssEvent.digitCollision`, `XmssEvent.chainCollision` and
`XmssEvent.hiddenChainValue` do not record this. Each speaks of one digit hash or of one chain, and
`xmss_sound` produces them also when the layer signs its honest node with a counter different from
the honest counter, where the game has no win. `xmss_soundW` splits on the node alone. In the branch
of the proof of `xmss_sound` where the leaf is in the built slice, the chain ends of verification
are the honest chain ends, the honest counter search succeeds and the digit hash of verification
qualifies, the layer signs its honest node, whatever the counter, or it signs another node and the
five facts are a `WotsForgery`.

Everything here is deterministic and holds for an arbitrary hash family `H : Hashes Id`, in both
key modes. The lemmas L1 and CHAIN are not used: the step from a forgery to a chain collision or
a hidden chain value is the work of the reduction to WOTS-TW.

- `WotsForgery H k p V' sig` is the forgery against the one-time key at `p`.
- `XmssEventW` is the events of one layer: the four events of `XmssEvent` that are not events of
  the one-time signature, and `wotsForgery`. `XmssEventW.event_or_forgery` maps them to
  `XmssEvent` and `WotsForgery`.
- `xmss_soundW` is the extraction for one layer.
- `EventW` is the events of a signature, with `XmssEventW` at the layers and `ForsEvent` at
  FORS. `EventW.event_or_forgery` maps them to `Event` and `WotsForgery`.
- `extractionW_of_climb` and `extractionW` are `extraction_of_climb` and `extraction` with
  `EventW`.
-/

namespace BonsaiProof.Scheme

open BonsaiSpec.Scheme BonsaiProof.Generic

/-! ## The forgery against a one-time key -/

/-- **A forgery against the one-time key at `p`.** The leaf of `p` is in the built slice, the
honest counter search of the key succeeds, the node `V'` that verification makes the layer sign
is not the node that the key signs, the digit hash of `V'` and the counter of the signature
qualifies, and the chain ends that verification computes are the honest chain ends. -/
structure WotsForgery (H : Hashes Id) (k : Seeds) (p : Position) (V' : Node) {h : ℕ}
    (sig : XmssSig h) : Prop where
  /-- The leaf of `p` is in the built slice. -/
  live : Live k p
  /-- The honest counter search of the one-time key at `p` succeeds. -/
  counter : ∃ c d, Honest.counter H k p = some (c, d)
  /-- The node of the forgery is not the node that the one-time key signs. -/
  node : V' ≠ Honest.signedNode H k p
  /-- The digit hash that verification computes qualifies. -/
  accepted : qualifies (Forged.digitHash H k.S p V' sig) = true
  /-- The chain ends that verification computes are the honest chain ends. -/
  ends : Forged.chainEnds H k.S p V' sig = Honest.chainEnds H k p

/-! ## The events of one layer -/

/-- The events of one layer, with the one-time signature events as one. The first four are the
constructors of the same names of `XmssEvent`; `wotsForgery` takes the place of
`XmssEvent.digitCollision`, `XmssEvent.chainCollision` and `XmssEvent.hiddenChainValue`. -/
inductive XmssEventW (H : Hashes Id) (k : Seeds) (p : Position) (V' : Node) {h : ℕ}
    (sig : XmssSig h) : Prop
  /-- **H collision at an honest tree node**: `XmssEvent.treeCollision`. -/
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
  /-- **H preimage of a derived sibling**: `XmssEvent.siblingPreimage`. -/
  | siblingPreimage (j : Fin h) (regular : k.mode = .regular)
    (above : liveHeight p.layer ≤ j + 1) (below : j + 1 < h)
    (index : p.leaf.toNat / 2 ^ (j.val + 1) = 1)
    (preimage : H.H k.S (p.treeNode (j + 1) 1)
        (Forged.treeChildren H k.S p V' sig j).1 (Forged.treeChildren H k.S p V' sig j).2 =
      derivedSibling H k.S k.skPrf p (j + 1))
  /-- **T collision in a one-time public key**: `XmssEvent.otsKeyCollision`. -/
  | otsKeyCollision (live : Live k p)
    (collision : Collision H
      (.T k.S p.otsPublicKey (Honest.chainEnds H k p).toArray)
      (.T k.S p.otsPublicKey (Forged.chainEnds H k.S p V' sig).toArray))
  /-- **Honest search exhausted**: `XmssEvent.searchExhausted`. -/
  | searchExhausted (live : Live k p) (exhausted : Honest.counter H k p = none)
  /-- **Forgery against the one-time key.** The layer signs a node that is not its honest node,
  with a digit hash that qualifies and chain values that give the honest chain ends. -/
  | wotsForgery (forgery : WotsForgery H k p V' sig)

/-- An event of `XmssEventW` is one of the four events of `XmssEvent` that are not events of the
one-time signature, or a forgery against the one-time key. -/
theorem XmssEventW.event_or_forgery {H : Hashes Id} {k : Seeds} {p : Position} {V' : Node}
    {h : ℕ} {sig : XmssSig h} (e : XmssEventW H k p V' sig) :
    XmssEvent H k p V' sig ∨ WotsForgery H k p V' sig := by
  cases e with
  | treeCollision j slice honest collision => exact .inl (.treeCollision j slice honest collision)
  | siblingPreimage j regular above below index preimage =>
    exact .inl (.siblingPreimage j regular above below index preimage)
  | otsKeyCollision live collision => exact .inl (.otsKeyCollision live collision)
  | searchExhausted live exhausted => exact .inl (.searchExhausted live exhausted)
  | wotsForgery forgery => exact .inr forgery

/-! ## One layer -/

/-- **Extraction for one layer, with the forgery** (L3, L3P; the step of L4). The layer of the
signature recomputes the honest root of the tree of `p` from the node `V'`. Then `V'` is the
node that the honest one-time key at `p` signs and the leaf of `p` is in the built slice, or
the layer shows one of the events of `XmssEventW`.

The proof is the proof of `xmss_sound` up to the branch where the chain ends agree and the
honest counter search succeeds. There the split is on the node alone: the honest node with any
counter gives the left disjunct, and another node is a `WotsForgery`. -/
theorem xmss_soundW (H : Hashes Id) (k : Seeds) (p : Position)
    (hleaf : p.leaf.toNat < 2 ^ height p.layer) (sig : XmssSig (height p.layer)) (V' : Node)
    (hrec : (xmssRootFromSig H k.S p V' sig).run = some (Honest.treeRoot H k p)) :
    (V' = Honest.signedNode H k p ∧ Live k p) ∨ XmssEventW H k p V' sig := by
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
        by_cases hV : V' = Honest.signedNode H k p
        · exact Or.inl ⟨hV, hlive⟩
        · exact Or.inr (.wotsForgery ⟨hlive, ⟨cd.1, cd.2, hcount⟩, hV, hq, hends⟩)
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

/-! ## The events of a signature -/

/-- The events of a signature, for the position `J` and the FORS `indices` of its digest, against
the honest structure of the seeds `k`: `Event` with the events `XmssEventW` at the layers. -/
inductive EventW (H : Hashes Id) (k : Seeds) (J : UInt32) (indices : Vector ℕ 18)
    (σ : Signature) : Prop
  /-- An event of layer `ℓ`, at the position of the path of `J` in that layer. The root that
  verification computes for layer `ℓ` is the honest root, and the leaves of the path in the
  layers above are in the built slice. -/
  | xmss (ℓ : Fin 3) (above : ∀ ℓ' : Fin 3, ℓ < ℓ' → Live k (pathPos J ℓ'))
    (root : Forged.root H k.S (pathPos J ℓ) (Forged.signed H k.S J indices σ ℓ) (sigLayer σ ℓ) =
      Honest.treeRoot H k (pathPos J ℓ))
    (event : XmssEventW H k (pathPos J ℓ) (Forged.signed H k.S J indices σ ℓ) (sigLayer σ ℓ))
  /-- An event of the FORS instance at `J`. The FORS public key that verification computes is
  the honest one, and the leaves of the path in all layers are in the built slice. -/
  | fors (live : ∀ ℓ : Fin 3, Live k (pathPos J ℓ))
    (publicKey : Forged.forsPk H k.S (pathPos J 0) indices σ.fors = Honest.forsPk H k (pathPos J 0))
    (event : ForsEvent H k (pathPos J 0) indices σ.fors)

/-- **An event of `EventW` is an event of `Event` or a forgery against a one-time key on the
path.** The event of `Event` is not one of the one-time signature events: it is built from
`XmssEvent.treeCollision`, `XmssEvent.siblingPreimage`, `XmssEvent.otsKeyCollision`,
`XmssEvent.searchExhausted` or an event of FORS. The forgery is at a layer `ℓ` that recomputes
its honest root, below layers whose leaves are in the built slice. -/
theorem EventW.event_or_forgery {H : Hashes Id} {k : Seeds} {J : UInt32} {indices : Vector ℕ 18}
    {σ : Signature} (e : EventW H k J indices σ) :
    Event H k J indices σ ∨ ∃ ℓ : Fin 3, (∀ ℓ' : Fin 3, ℓ < ℓ' → Live k (pathPos J ℓ')) ∧
      Forged.root H k.S (pathPos J ℓ) (Forged.signed H k.S J indices σ ℓ) (sigLayer σ ℓ) =
        Honest.treeRoot H k (pathPos J ℓ) ∧
      WotsForgery H k (pathPos J ℓ) (Forged.signed H k.S J indices σ ℓ) (sigLayer σ ℓ) := by
  cases e with
  | xmss ℓ above root event =>
    rcases event.event_or_forgery with h | h
    · exact .inl (.xmss ℓ above root h)
    · exact .inr ⟨ℓ, above, root, h⟩
  | fors live publicKey event => exact .inl (.fors live publicKey event)

/-! ## The hypertree -/

/-- One layer of the hypertree as a layer of L4, with the events `XmssEventW`. It is `layerOf`
in every other field. -/
def layerOfW (H : Hashes Id) (k : Seeds) (p : Position) (sig : XmssSig (height p.layer)) :
    HypertreeExtraction.Layer Node where
  recover V := (xmssRootFromSig H k.S p V sig).run
  signed := Honest.signedNode H k p
  root := Honest.treeRoot H k p
  Clean := Live k p
  Bad V := XmssEventW H k p V sig

/-- The three layers on the path of `J`, bottom layer first, with the events `XmssEventW`. -/
def layersW (H : Hashes Id) (k : Seeds) (J : UInt32) (σ : Signature) :
    List (HypertreeExtraction.Layer Node) :=
  [layerOfW H k (pathPos J 0) σ.layer0, layerOfW H k (pathPos J 1) σ.layer1,
    layerOfW H k (pathPos J 2) σ.layer2]

/-- Each layer on the path is sound in the sense of L4: `xmss_soundW`. -/
theorem layersW_sound (H : Hashes Id) (k : Seeds) (J : UInt32) (σ : Signature) :
    ∀ L ∈ layersW H k J σ, L.Sound := by
  intro L hL
  simp only [layersW, List.mem_cons, List.not_mem_nil, or_false] at hL
  rcases hL with rfl | rfl | rfl
  · exact fun V hrec => xmss_soundW H k (pathPos J 0) (pathPos_leaf_lt J 0) σ.layer0 V hrec
  · exact fun V hrec => xmss_soundW H k (pathPos J 1) (pathPos_leaf_lt J 1) σ.layer1 V hrec
  · exact fun V hrec => xmss_soundW H k (pathPos J 2) (pathPos_leaf_lt J 2) σ.layer2 V hrec

/-- The honest structure on the path is linked, as for `layers`. -/
theorem layersW_linked (H : Hashes Id) (k : Seeds) (J : UInt32) (σ : Signature) :
    HypertreeExtraction.Linked (layersW H k J σ) (xmssRoot H k 2 0).run :=
  layers_linked H k J σ

/-- The climb reads only the verification of the layers, which `layersW` shares with `layers`. -/
theorem climb_layersW (H : Hashes Id) (k : Seeds) (J : UInt32) (σ : Signature) (V : Node) :
    HypertreeExtraction.climb (layersW H k J σ) V =
      HypertreeExtraction.climb (layers H k J σ) V :=
  rfl

/-! ## The headline theorem -/

/-- **Extraction along a path, with the forgery** (L4 over the three layers, then L5). The three
layers on the path of `J` recompute `PK.root`, as key generation computes it, from the FORS
public key that verification computes. Then the signature shows one of the events of `EventW`. -/
theorem extractionW_of_climb (H : Hashes Id) (k : Seeds) (J : UInt32) (indices : Vector ℕ 18)
    (hindices : ∀ t : Fin 18, indices[t] < 2 ^ forsHeight) (σ : Signature)
    (hclimb : HypertreeExtraction.climb (layers H k J σ) (Forged.signed H k.S J indices σ 0) =
      some (xmssRoot H k 2 0).run) :
    EventW H k J indices σ := by
  rw [← climb_layersW] at hclimb
  rcases HypertreeExtraction.hypertree_extraction (layersW H k J σ) _ _ (layersW_sound H k J σ)
      (layersW_linked H k J σ) hclimb with
    ⟨hV, hclean⟩ | ⟨j, L, V', hj, hV', hroot, hbad, hclean⟩
  · have hlive : ∀ ℓ : Fin 3, Live k (pathPos J ℓ)
      | 0 => hclean (layerOfW H k (pathPos J 0) σ.layer0) (by simp [layersW])
      | 1 => hclean (layerOfW H k (pathPos J 1) σ.layer1) (by simp [layersW])
      | 2 => hclean (layerOfW H k (pathPos J 2) σ.layer2) (by simp [layersW])
    have hpk : Forged.forsPk H k.S (pathPos J 0) indices σ.fors = Honest.forsPk H k (pathPos J 0) :=
      hV.trans (Honest.signedNode_pathPos_zero H k J)
    exact .fors hlive hpk (fors_sound H k (pathPos J 0) indices hindices σ.fors hpk)
  · have hsome : ∀ {x y : Node}, some x = some y → y = x := fun h => (Option.some.inj h).symm
    match j, hj, hV', hroot, hclean with
    | 0, hj, hV', hroot, hclean =>
      obtain rfl : layerOfW H k (pathPos J 0) σ.layer0 = L := by simpa [layersW] using hj
      obtain rfl : V' = Forged.signed H k.S J indices σ 0 := hsome hV'
      refine .xmss 0 ?_ (recover_eq_root _ _ _ _ _ _ hroot).symm hbad
      intro ℓ' hℓ
      match ℓ', hℓ with
      | 1, _ => exact hclean (layerOfW H k (pathPos J 1) σ.layer1) (by simp [layersW])
      | 2, _ => exact hclean (layerOfW H k (pathPos J 2) σ.layer2) (by simp [layersW])
    | 1, hj, hV', hroot, hclean =>
      obtain rfl : layerOfW H k (pathPos J 1) σ.layer1 = L := by simpa [layersW] using hj
      obtain ⟨V₁, h₀, h₁⟩ := Option.bind_eq_some_iff.mp hV'
      obtain rfl : V' = V₁ := hsome h₁
      obtain rfl : V' = Forged.signed H k.S J indices σ 1 := recover_eq_root _ _ _ _ _ _ h₀
      refine .xmss 1 ?_ (recover_eq_root _ _ _ _ _ _ hroot).symm hbad
      intro ℓ' hℓ
      match ℓ', hℓ with
      | 2, _ => exact hclean (layerOfW H k (pathPos J 2) σ.layer2) (by simp [layersW])
    | 2, hj, hV', hroot, hclean =>
      obtain rfl : layerOfW H k (pathPos J 2) σ.layer2 = L := by simpa [layersW] using hj
      obtain ⟨V₁, h₀, h₁'⟩ := Option.bind_eq_some_iff.mp hV'
      obtain ⟨V₂, h₁, h₂⟩ := Option.bind_eq_some_iff.mp h₁'
      obtain rfl : V' = V₂ := hsome h₂
      obtain rfl : V₁ = Forged.signed H k.S J indices σ 1 := recover_eq_root _ _ _ _ _ _ h₀
      obtain rfl : V' = Forged.signed H k.S J indices σ 2 := recover_eq_root _ _ _ _ _ _ h₁
      refine .xmss 2 ?_ (recover_eq_root _ _ _ _ _ _ hroot).symm hbad
      intro ℓ' hℓ
      exact absurd hℓ (by omega)
    | j + 3, hj, _, _, _ => simp [layersW] at hj

/-- **Extraction, with the forgery.** The public key `pk` is honest for the seeds `k`: its seed is
`k.S` and its root is the root of the top tree as key generation computes it. Then every signature
`σ` that verifies for a message with its context `M'` under `pk` shows one of the events of
`EventW`, at the position and the FORS indices of the digest of verification, against the honest
structure of `k`: an event of `Event` that is not `XmssEvent.digitCollision`,
`XmssEvent.chainCollision` or `XmssEvent.hiddenChainValue`, or a forgery against a one-time key on
the path (`EventW.event_or_forgery`). -/
theorem extractionW (H : Hashes Id) (k : Seeds) (pk : PublicKey) (hS : pk.S = k.S)
    (hroot : pk.root = (xmssRoot H k 2 0).run) (M' : Bytes) (σ : Signature)
    (hverify : (verifySignature H pk M' σ).run = true) :
    EventW H k (positionJ (messageDigest H σ.R pk M').run)
      (forsIndices (messageDigest H σ.R pk M').run) σ :=
  extractionW_of_climb H k _ _ (forsIndices_lt _) σ
    (hroot ▸ verifySignature_climb H k pk hS M' σ hverify)

end BonsaiProof.Scheme
