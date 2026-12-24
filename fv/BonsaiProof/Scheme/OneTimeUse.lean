import BonsaiProof.Scheme.SpecLemmas

/-!
# One-time use of the one-time keys

OTS1 and OTS2, for the specification with any deterministic hash family (`Hashes Id`).

Source: spec section 5 ("One counter per one-time key"); the row on the smallest qualifying
counter of the table in "Where Bonsai bends the roadmap" (`fv/sphincs-roadmap.typ`).

OTS1 says that each one-time key always signs the same node, and OTS2 that it releases one
counter and one set of chain values, whatever is signed. The statements are about
`signMessageWithContext`, the steps of signing on the message with its context M'; the last one
is restated for `signDetail`, on contexts and messages.

- OTS2, the search: `otsCounter` returns the smallest qualifying counter and its digits, and
  `none` exactly when no counter qualifies (`otsCounter_eq_some`, `otsCounter_eq_none`).
- OTS1: in an honest signature, the node that the one-time key at each position on the path
  signs is `signedNode` of the key and the position (`signMessageWithContext_signedAt`). It does
  not depend on the context, the message, the randomizer or the opened leaves.
- OTS2, one release per key: the counter and the chain values that a one-time key releases are a
  function of the key and the position (`signMessageWithContext_release`,
  `signMessageWithContext_release_unique`, `signDetail_release_unique`).
-/

namespace BonsaiProof.Scheme.OneTimeUse

open BonsaiSpec.Scheme BonsaiProof.Scheme.SpecLemmas

variable (H : Hashes Id)

/-! ## OTS2: the counter search -/

/-- OTS2. `otsCounter` returns the smallest counter whose digit hash qualifies, with the digits
of that digit hash. -/
theorem otsCounter_eq_some (S : Node) (p : Position) (V : Node) (c : UInt32)
    (ds : Vector Nat 53) :
    (otsCounter H S p V).run = some (c, ds) ↔
      qualifies (digitHash H S p V c).run = true ∧ ds = digits (digitHash H S p V c).run ∧
        ∀ c' < c, qualifies (digitHash H S p V c').run = false := by
  unfold otsCounter
  rw [smallestCounter_eq_some]
  simp only [otsAttempt_run]
  constructor
  · rintro ⟨h, hlt⟩
    by_cases hq : qualifies (digitHash H S p V c).run = true
    · rw [ite_eq_left hq] at h
      refine ⟨hq, (Option.some.inj h).symm, ?_⟩
      intro c' hc'
      have := hlt c' hc'
      by_cases hq' : qualifies (digitHash H S p V c').run = true
      · rw [ite_eq_left hq'] at this
        cases this
      · simpa using hq'
    · rw [ite_eq_right hq] at h
      cases h
  · rintro ⟨hq, rfl, hlt⟩
    refine ⟨by rw [ite_eq_left hq], ?_⟩
    intro c' hc'
    rw [ite_eq_right (by simp [hlt c' hc'])]

/-- OTS2. `otsCounter` is exhausted exactly when no counter below `2^32` qualifies. -/
theorem otsCounter_eq_none (S : Node) (p : Position) (V : Node) :
    (otsCounter H S p V).run = none ↔
      ∀ c : UInt32, qualifies (digitHash H S p V c).run = false := by
  unfold otsCounter
  rw [smallestCounter_eq_none]
  simp only [otsAttempt_run]
  constructor
  · intro h c
    have := h c
    by_cases hq : qualifies (digitHash H S p V c).run = true
    · rw [ite_eq_left hq] at this
      cases this
    · simpa using hq
  · intro h c
    rw [ite_eq_right (by simp [h c])]

/-! ## The layers of a signature -/

/-- The node that layer `layer` of a signature computation signs: the FORS public key at layer 0,
and at layers 1 and 2 the root that the layer below returned. -/
def signedAt (d : SignDetail) : Fin 3 → Node
  | 0 => d.forsPublicKey
  | 1 => d.layerRoots[0]
  | 2 => d.layerRoots[1]

/-- Each layer of an honest signature holds the one-time signature, by the key at the position
of that layer, of the node that the layer signs. -/
theorem signMessageWithContext_otsSign (sk : SecretKey) (M' : Bytes) (d : SignDetail)
    (h : (signMessageWithContext H sk M').run = some d) (layer : Fin 3) :
    (otsSign H sk.toSeeds (pathPos d.J layer) (signedAt d layer)).run =
      some ((sigLayer d.signature layer).counter, (sigLayer d.signature layer).chains) := by
  obtain ⟨D, -, -, -, -, h0, h1, h2⟩ := signMessageWithContext_eq_some H sk M' d h
  revert layer
  exact forall_fin3.mpr
    ⟨((xmssSign_eq_some H _ _ _ _ _).mp h0).1, ((xmssSign_eq_some H _ _ _ _ _).mp h1).1,
      ((xmssSign_eq_some H _ _ _ _ _).mp h2).1⟩

/-! ## OTS1: the signed node -/

/-- At layer 0, the signed node is the public key of the FORS instance at the position. -/
theorem signedNode_pathPos_zero (k : Seeds) (J : UInt32) :
    (signedNode H k (pathPos J 0)).run =
      (forsSign H k (pathPos J 0) (Vector.replicate 18 0)).run.1 := rfl

/-- At layer 1, the signed node is the root of the layer-0 tree on the path. -/
theorem signedNode_pathPos_one (k : Seeds) (J : UInt32) :
    (signedNode H k (pathPos J 1)).run = (xmssRoot H k 0 (pathPos J 0).tree).run := by
  rw [← pathPos_one_below]
  rfl

/-- At layer 2, the signed node is the root of the layer-1 tree on the path. -/
theorem signedNode_pathPos_two (k : Seeds) (J : UInt32) :
    (signedNode H k (pathPos J 2)).run = (xmssRoot H k 1 (pathPos J 1).tree).run := by
  rw [← pathPos_two_below]
  rfl

/-- The root that `xmssSign` returns is the root of the tree of the position. It does not depend
on the leaf or on the signed node. -/
theorem xmssSign_root (k : Seeds) (p : Position) (V : Node) (sig : XmssSig (height p.layer))
    (root : Node) (h : (xmssSign H k p V).run = some (sig, root)) :
    root = (xmssRoot H k p.layer p.tree).run := by
  rw [((xmssSign_eq_some H k p V sig root).mp h).2.2, xmssTree_fst]

/-- OTS1. In an honest signature, the node that the one-time key at each position on the path
signs is `signedNode` of the key and that position: the FORS public key at layer 0, and the root
of the tree below at layers 1 and 2. It depends only on the key and the position. -/
theorem signMessageWithContext_signedAt (sk : SecretKey) (M' : Bytes) (d : SignDetail)
    (h : (signMessageWithContext H sk M').run = some d) (layer : Fin 3) :
    signedAt d layer = (signedNode H sk.toSeeds (pathPos d.J layer)).run := by
  obtain ⟨D, -, -, -, hfs, h0, h1, -⟩ := signMessageWithContext_eq_some H sk M' d h
  revert layer
  refine forall_fin3.mpr ⟨?_, ?_, ?_⟩
  · rw [signedNode_pathPos_zero,
      forsSign_fst_congr H sk.toSeeds (pathPos d.J 0) (Vector.replicate 18 0) d.forsIndices,
      hfs]
    rfl
  · rw [signedNode_pathPos_one]
    exact xmssSign_root H _ _ _ _ _ h0
  · rw [signedNode_pathPos_two]
    exact xmssSign_root H _ _ _ _ _ h1

/-- The root of the top layer of an honest signature is the root of tree 0 of layer 2, the tree
of `PK.root`. -/
theorem signMessageWithContext_topRoot (sk : SecretKey) (M' : Bytes) (d : SignDetail)
    (h : (signMessageWithContext H sk M').run = some d) :
    d.layerRoots[2] = (xmssRoot H sk.toSeeds 2 0).run := by
  obtain ⟨D, -, -, -, -, -, -, h2⟩ := signMessageWithContext_eq_some H sk M' d h
  rw [xmssSign_root H _ _ _ _ _ h2, pathPos_two_tree]
  rfl

/-! ## OTS2: one release per one-time key -/

/-- The one-time signature that the key at `p` releases: the smallest qualifying counter for the
node `signedNode` and each chain secret advanced by its digit. A function of the key and the
position. -/
def otsRelease (k : Seeds) (p : Position) : Option (UInt32 × Vector Node 53) :=
  (otsSign H k p (signedNode H k p).run).run

/-- The release of the key at `p`: the smallest counter `c` whose digit hash `G` of the signed
node qualifies, and chain `i` at step `digit G i`. -/
theorem otsRelease_eq_some (k : Seeds) (p : Position) (c : UInt32) (values : Vector Node 53) :
    otsRelease H k p = some (c, values) ↔
      qualifies (digitHash H k.S p (signedNode H k p).run c).run = true ∧
        (∀ c' < c, qualifies (digitHash H k.S p (signedNode H k p).run c').run = false) ∧
        values = Vector.ofFn fun i : Fin 53 =>
          (otsChainValue H k p i
            (digit (digitHash H k.S p (signedNode H k p).run c).run i)).run := by
  unfold otsRelease
  rw [otsSign_eq_some]
  constructor
  · rintro ⟨ds, hc, rfl⟩
    obtain ⟨hq, rfl, hlt⟩ := (otsCounter_eq_some H _ _ _ _ _).mp hc
    refine ⟨hq, hlt, ?_⟩
    apply Vector.ext
    intro i hi
    rw [Vector.getElem_ofFn, Vector.getElem_ofFn, digits_getElem]
  · rintro ⟨hq, hlt, rfl⟩
    refine ⟨_, (otsCounter_eq_some H _ _ _ _ _).mpr ⟨hq, rfl, hlt⟩, ?_⟩
    apply Vector.ext
    intro i hi
    rw [Vector.getElem_ofFn, Vector.getElem_ofFn, digits_getElem]

/-- OTS1 and OTS2. Each layer of an honest signature holds the release of the one-time key at
the position of that layer. -/
theorem signMessageWithContext_release (sk : SecretKey) (M' : Bytes) (d : SignDetail)
    (h : (signMessageWithContext H sk M').run = some d) (layer : Fin 3) :
    otsRelease H sk.toSeeds (pathPos d.J layer) =
      some ((sigLayer d.signature layer).counter, (sigLayer d.signature layer).chains) := by
  unfold otsRelease
  rw [← signMessageWithContext_signedAt H sk M' d h layer]
  exact signMessageWithContext_otsSign H sk M' d h layer

/-- OTS2. Each one-time key releases one counter and one set of chain values: two honest
signatures, of any two messages with their contexts, whose paths pass through the same position
at layer `layer` sign the same node there, with the same counter and the same chain values. -/
theorem signMessageWithContext_release_unique (sk : SecretKey) (M₁' M₂' : Bytes)
    (d₁ d₂ : SignDetail) (h₁ : (signMessageWithContext H sk M₁').run = some d₁)
    (h₂ : (signMessageWithContext H sk M₂').run = some d₂) (layer : Fin 3)
    (hp : pathPos d₁.J layer = pathPos d₂.J layer) :
    signedAt d₁ layer = signedAt d₂ layer ∧
      (sigLayer d₁.signature layer).counter = (sigLayer d₂.signature layer).counter ∧
      (sigLayer d₁.signature layer).chains = (sigLayer d₂.signature layer).chains := by
  have r₁ := signMessageWithContext_release H sk M₁' d₁ h₁ layer
  have r₂ := signMessageWithContext_release H sk M₂' d₂ h₂ layer
  rw [hp, r₂] at r₁
  have e := Option.some.inj r₁
  refine ⟨?_, (Prod.mk.inj e).1.symm, (Prod.mk.inj e).2.symm⟩
  rw [signMessageWithContext_signedAt H sk M₁' d₁ h₁,
    signMessageWithContext_signedAt H sk M₂' d₂ h₂, hp]

/-- OTS2 for `signDetail`. Two honest signatures, under any two contexts and of any two
messages, whose paths pass through the same position at layer `layer` sign the same node there,
with the same counter and the same chain values. -/
theorem signDetail_release_unique (sk : SecretKey) (ctx₁ M₁ ctx₂ M₂ : Bytes)
    (d₁ d₂ : SignDetail) (h₁ : (signDetail H sk ctx₁ M₁).run = .ok d₁)
    (h₂ : (signDetail H sk ctx₂ M₂).run = .ok d₂) (layer : Fin 3)
    (hp : pathPos d₁.J layer = pathPos d₂.J layer) :
    signedAt d₁ layer = signedAt d₂ layer ∧
      (sigLayer d₁.signature layer).counter = (sigLayer d₂.signature layer).counter ∧
      (sigLayer d₁.signature layer).chains = (sigLayer d₂.signature layer).chains := by
  obtain ⟨M₁', -, h₁'⟩ := (signDetail_eq_ok H sk ctx₁ M₁ d₁).mp h₁
  obtain ⟨M₂', -, h₂'⟩ := (signDetail_eq_ok H sk ctx₂ M₂ d₂).mp h₂
  exact signMessageWithContext_release_unique H sk M₁' M₂' d₁ d₂ h₁' h₂' layer hp

end BonsaiProof.Scheme.OneTimeUse
