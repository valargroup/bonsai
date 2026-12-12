import BonsaiProof.StandardModel.PlantedStructure

/-!
# T6-B: the addresses of the calls of the honest structure

Every call of F at a FORS leaf, of H and of T that the honest structure makes on the path of a
position has its address on the hypertree. There is no oracle and no probability.

Source: Table 2 of `fv/sphincs-roadmap.typ` (the target counts).

`BonsaiProof.Scheme.HonestCall` names the honest calls at every `Position`, and a `Position` holds
any tree number and any leaf below `2^32`. So the honest calls of one role have more addresses than
the count of Table 2: `HonestCall.forsRoots p` holds at `3 · 2^64` positions `p`. The honest
structure on a path makes its calls at the positions of the path, and this file records them.

- `InTree p`: the tree of `p` is a tree of the hypertree, numbered below `2^24` in layer 0, below
  `2^16` in layer 1, and 0 in layer 2.
- `IsLeafAddr`, `IsRootsAddr`, `IsOtsAddr`, `IsTreeAddr`, `IsForsNodeAddr`: the addresses of the
  FORS leaves and of the FORS public key of a position of layer 0, of the one-time public key at
  a leaf of a tree of the hypertree, of a node of height at least 1 of such a tree, and of a
  node of height at least 1 of the FORS instance of a position of layer 0.
- `OnTree c`: a call of F at an address of type 3 is at a FORS leaf, a call of H is at a tree
  node or at a FORS node, and a call of T is at a FORS public key or at a one-time public key.
- `Scoped S q`: the evaluation `q` is a call of the key with public seed `S` that is `OnTree`.
- `scoped_structureOn`: every evaluation of the honest structure on a list of positions is
  `Scoped`. The lemmas `scoped_f` state it for the function `f` of the specification, with
  `BonsaiProof.Scheme.Logs`; they do not follow the values.
- `onTree_of_trace`, `onTree_of_target`: a role call of the trace of the first stage of the
  reductions of `BonsaiProof/StandardModel/PlantedStructure.lean` is `OnTree`, and so is the call of
  every target.
- `nodup_targets_address`, `length_targets_le_card`: the targets have pairwise distinct
  addresses, so they are at most as many as the elements of a finite set that holds their
  addresses.
-/

namespace BonsaiProof.StandardModel.Counts

open BonsaiSpec.Scheme BonsaiProof.Scheme

/-! ## The addresses on the hypertree -/

/-- The number of bits of the tree numbers of a layer: `32` minus the heights of the layers from
it up. -/
def treeBits : Fin 3 → ℕ
  | 0 => 24
  | 1 => 16
  | 2 => 0

/-- The tree of `p` is a tree of the hypertree. -/
def InTree (p : Position) : Prop := p.tree.toNat < 2 ^ treeBits p.layer

/-- The address of a FORS leaf of the FORS instance of a position of layer 0. -/
def IsLeafAddr (A : Address) : Prop :=
  ∃ (J : UInt32) (x : ℕ), x < 18 * 2 ^ forsHeight ∧ A = (position 0 J).forsNode 0 x

/-- The address of the public key of the FORS instance of a position of layer 0. -/
def IsRootsAddr (A : Address) : Prop := ∃ J : UInt32, A = (position 0 J).forsRoots

/-- The address of the one-time public key at a leaf of a tree of the hypertree. -/
def IsOtsAddr (A : Address) : Prop :=
  ∃ p : Position, InTree p ∧ p.leaf.toNat < 2 ^ height p.layer ∧ A = p.otsPublicKey

/-- The address of a node of height at least 1 of a tree of the hypertree. -/
def IsTreeAddr (A : Address) : Prop :=
  ∃ (p : Position) (h i : ℕ), InTree p ∧ h < height p.layer ∧
    i < 2 ^ (height p.layer - (h + 1)) ∧ A = p.treeNode (h + 1) i

/-- The address of a node of height at least 1 of the FORS instance of a position of layer 0. -/
def IsForsNodeAddr (A : Address) : Prop :=
  ∃ (J : UInt32) (h i : ℕ), h < forsHeight ∧ i < 18 * 2 ^ (forsHeight - (h + 1)) ∧
    A = (position 0 J).forsNode (h + 1) i

/-- The address of a call of F at type 3, of H or of T is on the hypertree. -/
def OnTree : Call → Prop
  | .F _ A _ => A.type = .fors → IsLeafAddr A
  | .H _ A _ _ => IsTreeAddr A ∨ IsForsNodeAddr A
  | .T _ A _ => IsRootsAddr A ∨ IsOtsAddr A
  | _ => True

/-- The evaluation `q` is a call of the key with public seed `S` whose address is on the
hypertree. -/
def Scoped (S : Node) (q : Query) : Prop :=
  ∃ c : Call, q.point = c.point ∧ Encodings.OfSeed S c ∧ OnTree c

/-! ## The one-time keys of the hypertree -/

/-- The one-time key at `p` is a key of the hypertree: its tree is a tree of the hypertree and its
leaf is a leaf of that tree. -/
def InHypertree (p : Position) : Prop := InTree p ∧ p.leaf.toNat < 2 ^ height p.layer

instance (p : Position) : Decidable (InHypertree p) := by
  unfold InHypertree InTree
  infer_instance

/-- A 32-bit word is the word of its number. -/
theorem toUInt32_toNat (J : UInt32) : J.toNat.toUInt32 = J := UInt32.ofNat_toNat

/-- The one-time keys of the hypertree, as the image of ranges: one per layer, tree of the layer
and leaf. -/
@[irreducible] def keySet : Finset Position :=
  Finset.univ.biUnion fun ℓ : Fin 3 =>
    (Finset.range (2 ^ treeBits ℓ) ×ˢ Finset.range (2 ^ height ℓ)).image
      fun x => (⟨ℓ, x.1.toUInt32, x.2.toUInt32⟩ : Position)

theorem treeBits_add_height (ℓ : Fin 3) : treeBits ℓ + height ℓ ≤ 32 := by
  revert ℓ
  decide

theorem mem_keySet_iff (p : Position) : p ∈ keySet ↔ InHypertree p := by
  unfold keySet
  rw [Finset.mem_biUnion]
  constructor
  · rintro ⟨ℓ, -, hp⟩
    rw [Finset.mem_image] at hp
    obtain ⟨⟨t, x⟩, hx, rfl⟩ := hp
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hx
    have h32 := treeBits_add_height ℓ
    have ht : t < 2 ^ 32 := lt_of_lt_of_le hx.1 (Nat.pow_le_pow_right (by decide) (by omega))
    have hx' : x < 2 ^ 32 := lt_of_lt_of_le hx.2 (Nat.pow_le_pow_right (by decide) (by omega))
    refine ⟨?_, ?_⟩
    · show (t.toUInt32).toNat < 2 ^ treeBits ℓ
      rw [Nat.toUInt32, UInt32.toNat_ofNat', Nat.mod_eq_of_lt ht]
      exact hx.1
    · show (x.toUInt32).toNat < 2 ^ height ℓ
      rw [Nat.toUInt32, UInt32.toNat_ofNat', Nat.mod_eq_of_lt hx']
      exact hx.2
  · rintro ⟨ht, hl⟩
    refine ⟨p.layer, Finset.mem_univ _, ?_⟩
    rw [Finset.mem_image]
    refine ⟨(p.tree.toNat, p.leaf.toNat), ?_, ?_⟩
    · rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
      exact ⟨ht, hl⟩
    · obtain ⟨ℓ, t, x⟩ := p
      show (⟨ℓ, t.toNat.toUInt32, x.toNat.toUInt32⟩ : Position) = ⟨ℓ, t, x⟩
      rw [toUInt32_toNat, toUInt32_toNat]

/-- The positions on a path are keys of the hypertree. -/
theorem inHypertree_pathPos (J : UInt32) (ℓ : Fin 3) : InHypertree (pathPos J ℓ) := by
  refine ⟨?_, by rw [pathPos_layer]; exact pathPos_leaf_lt J ℓ⟩
  unfold InTree
  rw [pathPos_layer]
  revert ℓ
  refine forall_fin3.mpr ⟨pathPos_zero_tree_lt J, pathPos_one_tree_lt J, ?_⟩
  show (pathPos J 2).tree.toNat < 2 ^ 0
  rw [pathPos_two_tree]
  decide

/-- A leaf of the built slice of a tree of the hypertree is a key of the hypertree. -/
theorem inHypertree_leaf (mode : Mode) (p : Position) (hp : InTree p) (j : ℕ)
    (hj : j < 2 ^ builtHeight mode p.layer) : InHypertree { p with leaf := j.toUInt32 } := by
  have hb := builtHeight_le mode p.layer
  have h16 : ∀ ℓ : Fin 3, height ℓ ≤ 16 := by decide
  have hj' : j < 2 ^ height p.layer := lt_of_lt_of_le hj (Nat.pow_le_pow_right (by decide) hb)
  have hj32 : j < 2 ^ 32 :=
    lt_of_lt_of_le hj' (Nat.pow_le_pow_right (by decide) ((h16 _).trans (by decide)))
  refine ⟨hp, ?_⟩
  show (j.toUInt32).toNat < 2 ^ height p.layer
  rw [Nat.toUInt32, UInt32.toNat_ofNat', Nat.mod_eq_of_lt hj32]
  exact hj'

/-- The number of a tree below a position: the tree shifted left by the height, joined with the
leaf. -/
theorem toNat_shiftLeft_or (t l : UInt32) (h : ℕ) (hh : h < 32) (ht : t.toNat * 2 ^ h < 2 ^ 32)
    (hl : l.toNat < 2 ^ h) : (t <<< h.toUInt32 ||| l).toNat = t.toNat * 2 ^ h + l.toNat := by
  rw [UInt32.toNat_or, UInt32.toNat_shiftLeft]
  have e : h.toUInt32.toNat % 32 = h := by
    rw [Nat.toUInt32, UInt32.toNat_ofNat']
    omega
  rw [e, Nat.shiftLeft_eq, Nat.mod_eq_of_lt ht, Nat.mul_comm,
    ← Nat.two_pow_add_eq_or_of_lt hl]

/-- The tree below a key of the hypertree at layer 1 is a tree of the hypertree. -/
theorem inTree_below_one (tree leaf x : UInt32) (h : InHypertree ⟨1, tree, leaf⟩) :
    InTree ⟨0, tree <<< (height 1).toUInt32 ||| leaf, x⟩ := by
  obtain ⟨ht, hl⟩ := h
  change tree.toNat < 2 ^ 16 at ht
  change leaf.toNat < 2 ^ 8 at hl
  show (tree <<< (8 : ℕ).toUInt32 ||| leaf).toNat < 2 ^ 24
  rw [toNat_shiftLeft_or tree leaf 8 (by decide) (by omega) hl]
  omega

/-- The tree below a key of the hypertree at layer 2 is a tree of the hypertree. -/
theorem inTree_below_two (tree leaf x : UInt32) (h : InHypertree ⟨2, tree, leaf⟩) :
    InTree ⟨1, tree <<< (height 2).toUInt32 ||| leaf, x⟩ := by
  obtain ⟨ht, hl⟩ := h
  change tree.toNat < 2 ^ 0 at ht
  change leaf.toNat < 2 ^ 16 at hl
  show (tree <<< (16 : ℕ).toUInt32 ||| leaf).toNat < 2 ^ 16
  rw [toNat_shiftLeft_or tree leaf 16 (by decide) (by omega) hl]
  omega

/-! ## The calls under the logging hashes -/

section Calls

variable {H : Hashes Id} {k : Seeds}

/-- The evaluation of a call of the key that is `OnTree` is `Scoped`. -/
theorem scoped_call (c : Call) (hS : Encodings.OfSeed k.S c) (hc : OnTree c) :
    Logs (Scoped k.S) (H.logging.query c.point) (fun _ => True) :=
  (logs_query H _ ⟨c, rfl, hS, hc⟩).mono fun _ _ => trivial

/-- A call of F. -/
theorem scoped_F {A : Address} {X : Node} (h : A.type = .fors → IsLeafAddr A) :
    Logs (Scoped k.S) (H.logging.F k.S A X) (fun _ => True) :=
  scoped_call (.F k.S A X) rfl h

/-- A call of H. -/
theorem scoped_H {A : Address} {L R : Node} (h : IsTreeAddr A ∨ IsForsNodeAddr A) :
    Logs (Scoped k.S) (H.logging.H k.S A L R) (fun _ => True) :=
  scoped_call (.H k.S A L R) rfl h

/-- A call of T. -/
theorem scoped_T {A : Address} {X : Array Node} (h : IsRootsAddr A ∨ IsOtsAddr A) :
    Logs (Scoped k.S) (H.logging.T k.S A X) (fun _ => True) :=
  (scoped_call (.T k.S A X) rfl h).map fun _ _ => trivial

/-- A digit hash. -/
theorem scoped_G (A : Address) (V : Node) (c : UInt32) :
    Logs (Scoped k.S) (H.logging.G k.S A V c) (fun _ => True) :=
  scoped_call (.G k.S A V c) rfl trivial

/-- A derived sibling. -/
theorem scoped_sibling (prf : Node) (A : Address) :
    Logs (Scoped k.S) (H.logging.sibling prf k.S A) (fun _ => True) :=
  (scoped_call (.sibling prf k.S A) rfl trivial).map fun _ _ => trivial

end Calls

/-! ## Folds and trees -/

/-- `List.foldlM` runs the steps in order. It is stated for an arbitrary step. -/
theorem logs_foldlM {ε α β : Type} {P : ε → Prop} {f : β → α → StateT (Array ε) Id β}
    (h : ∀ b a, Logs P (f b a) fun _ => True) (l : List α) (b : β) :
    Logs P (l.foldlM f b) fun _ => True := by
  induction l generalizing b with
  | nil => exact Logs.pure trivial
  | cons a l ih =>
    rw [List.foldlM_cons]
    exact Logs.bind (h b a) fun b' _ => ih b'

/-- The logged run of `subtree` over `n` adjacent trees of height `top`: the leaves and the
parents are evaluated at the indices of the trees. -/
theorem scoped_subtree {P : Query → Prop} {leaf : ℕ → StateT (Array Query) Id Node}
    {parent : ℕ → ℕ → Node → Node → StateT (Array Query) Id Node} (n top x : ℕ)
    (hleaf : ∀ i, i < n * 2 ^ top → Logs P (leaf i) fun _ => True)
    (hparent : ∀ h i L R, h < top → i < n * 2 ^ (top - (h + 1)) →
      Logs P (parent (h + 1) i L R) fun _ => True) :
    ∀ h i, h ≤ top → i < n * 2 ^ (top - h) →
      Logs P (subtree leaf parent x h i) fun _ => True := by
  intro h
  induction h with
  | zero =>
    intro i _ hi
    unfold subtree
    exact Logs.bind (hleaf i hi) fun _ _ => Logs.pure trivial
  | succ h ih =>
    intro i hh hi
    have hpow : 2 ^ (top - h) = 2 * 2 ^ (top - (h + 1)) := by
      rw [← Nat.pow_succ']
      congr 1
      omega
    have hlt : 2 * i + 1 < n * 2 ^ (top - h) := by
      rw [hpow, Nat.mul_left_comm]
      omega
    unfold subtree
    refine Logs.bind (ih (2 * i) (by omega) (by omega)) ?_
    rintro ⟨left, pathLeft⟩ -
    refine Logs.bind (ih (2 * i + 1) (by omega) hlt) ?_
    rintro ⟨right, pathRight⟩ -
    exact Logs.bind (hparent h i left right (by omega) hi) fun _ _ => Logs.pure trivial

/-- The logged run of `prunedSubtree`: the built slice is evaluated as `subtree`, and above it
the derived siblings and the parents of the leftmost nodes. -/
theorem scoped_prunedSubtree {P : Query → Prop} {leaf : ℕ → StateT (Array Query) Id Node}
    {parent : ℕ → ℕ → Node → Node → StateT (Array Query) Id Node}
    {sibling : ℕ → StateT (Array Query) Id Node} (built x top : ℕ)
    (hleaf : ∀ i, i < 2 ^ built → Logs P (leaf i) fun _ => True)
    (hparent : ∀ h i L R, h < built → i < 2 ^ (built - (h + 1)) →
      Logs P (parent (h + 1) i L R) fun _ => True)
    (hsibling : ∀ h, Logs P (sibling h) fun _ => True)
    (hspine : ∀ h L R, built ≤ h → h < top → Logs P (parent (h + 1) 0 L R) fun _ => True) :
    ∀ h, h ≤ top → Logs P (prunedSubtree leaf parent sibling built x h) fun _ => True := by
  have hslice : ∀ h, h ≤ built → Logs P (subtree leaf parent x h 0) fun _ => True := by
    intro h hh
    exact scoped_subtree 1 built x (fun i hi => hleaf i (by omega))
      (fun h i L R hh hi => hparent h i L R hh (by omega)) h 0 hh
      (by have := Nat.two_pow_pos (built - h); omega)
  intro h
  induction h with
  | zero =>
    intro _
    unfold prunedSubtree
    exact hslice 0 (Nat.zero_le _)
  | succ h ih =>
    intro hh
    unfold prunedSubtree
    split
    · rename_i hle
      exact hslice (h + 1) hle
    · rename_i hgt
      refine Logs.bind (ih (by omega)) ?_
      rintro ⟨left, path⟩ -
      refine Logs.bind (hsibling h) fun right _ => ?_
      exact Logs.bind (hspine h left right (by omega) (by omega)) fun _ _ => Logs.pure trivial

/-! ## The functions of the specification -/

section Signer

variable {H : Hashes Id} {k : Seeds}

/-- The logged run of `otsChainValue`: the secret and the chain steps are calls of F at
addresses of the types 5 and 0. -/
theorem scoped_otsChainValue (p : Position) (i s : ℕ) :
    Logs (Scoped k.S) (otsChainValue H.logging k p i s) (fun _ => True) := by
  unfold otsChainValue
  refine Logs.bind (scoped_F (A := p.otsSecret i) nofun) fun X _ => ?_
  unfold chain
  exact logs_foldlM (fun _ s => scoped_F (A := p.chainStep i s) nofun) _ _

/-- The logged run of `otsLeaf` at a leaf of a tree of the hypertree. -/
theorem scoped_otsLeaf (p : Position) (hp : InTree p) (hl : p.leaf.toNat < 2 ^ height p.layer) :
    Logs (Scoped k.S) (otsLeaf H.logging k p) (fun _ => True) := by
  unfold BonsaiSpec.Scheme.otsLeaf
  refine Logs.bind (Logs.ofFnM (Q := fun _ _ => True)
    fun i : Fin 53 => scoped_otsChainValue p i chainSteps) fun ends _ => ?_
  exact scoped_T (.inr ⟨p, hp, hl, rfl⟩)

/-- The logged run of `xmssTree` at a tree of the hypertree, in both modes. -/
theorem scoped_xmssTree (p : Position) (hp : InTree p) :
    Logs (Scoped k.S) (xmssTree H.logging k p) (fun _ => True) := by
  have hb := builtHeight_le k.mode p.layer
  refine scoped_prunedSubtree _ _ (height p.layer) (fun i hi => ?_) ?_ (fun h => ?_) ?_
    (height p.layer) (Nat.le_refl _)
  · refine scoped_otsLeaf _ hp ?_
    have h1 : i.toUInt32.toNat ≤ i := by
      simp only [Nat.toUInt32, UInt32.toNat_ofNat']
      exact Nat.mod_le _ _
    exact Nat.lt_of_le_of_lt h1
      (Nat.lt_of_lt_of_le hi (Nat.pow_le_pow_right (by decide) hb))
  · intro h i L R hh hi
    exact scoped_H (.inl ⟨p, h, i, hp, by omega,
      Nat.lt_of_lt_of_le hi (Nat.pow_le_pow_right (by decide) (by omega)), rfl⟩)
  · exact scoped_sibling _ _
  · intro h L R _ hlt
    exact scoped_H (.inl ⟨p, h, 0, hp, hlt, Nat.two_pow_pos _, rfl⟩)

/-- The logged run of `forsTree` at a position of layer 0. -/
theorem scoped_forsTree (J : UInt32) {t : ℕ} (ht : t < 18) (index : ℕ) :
    Logs (Scoped k.S) (forsTree H.logging k (position 0 J) t index) (fun _ => True) := by
  refine scoped_subtree 18 forsHeight index ?_ ?_ forsHeight t (Nat.le_refl _) (by omega)
  · intro x hx
    refine Logs.bind (scoped_F (A := (position 0 J).forsSecret x) nofun) fun _ _ => ?_
    exact scoped_F fun _ => ⟨J, x, hx, rfl⟩
  · intro h i L R hh hi
    exact scoped_H (.inr ⟨J, h, i, hh, hi, rfl⟩)

/-- The logged run of `forsSign` at a position of layer 0. -/
theorem scoped_forsSign (J : UInt32) (indices : Vector ℕ 18) :
    Logs (Scoped k.S) (forsSign H.logging k (position 0 J) indices) (fun _ => True) := by
  unfold forsSign
  refine Logs.bind (Logs.ofFnM (Q := fun _ _ => True) fun t => ?_) fun trees _ => ?_
  · refine Logs.bind (scoped_forsTree J t.isLt _) ?_
    rintro ⟨root, path⟩ -
    exact Logs.bind (scoped_F (A := (position 0 J).forsSecret _) nofun)
      fun _ _ => Logs.pure trivial
  · exact Logs.bind (scoped_T (.inl ⟨J, rfl⟩)) fun _ _ => Logs.pure trivial

/-- The logged run of the counter search of a one-time key: digit hashes only. -/
theorem scoped_otsCounter (p : Position) (V : Node) :
    Logs (Scoped k.S) (otsCounter H.logging k.S p V) (fun _ => True) := by
  refine (Classify.logs_searchFrom (Q := fun _ => True) (fun c => ?_) _ _).mono
    fun _ _ => trivial
  exact Logs.bind (scoped_G _ _ _) fun _ _ => Logs.pure fun _ _ => trivial

/-- The logged run of `signedNode`: the FORS instance of a position of layer 0, and at the layers
1 and 2 the tree below the position, which is a tree of the hypertree. -/
theorem scoped_signedNode (p : Position) (h0 : p.layer = 0 → ∃ J, p = position 0 J)
    (h1 : p.layer = 1 → (p.tree <<< (height 1).toUInt32 ||| p.leaf).toNat < 2 ^ 24)
    (h2 : p.layer = 2 → (p.tree <<< (height 2).toUInt32 ||| p.leaf).toNat < 2 ^ 16) :
    Logs (Scoped k.S) (signedNode H.logging k p) (fun _ => True) := by
  unfold signedNode
  split
  · rename_i h
    obtain ⟨J, rfl⟩ := h0 h
    exact (scoped_forsSign J _).map fun _ _ => trivial
  · rename_i h
    exact (scoped_xmssTree ⟨0, _, 0⟩ (h1 h)).map fun _ _ => trivial
  · rename_i h
    exact (scoped_xmssTree ⟨1, _, 0⟩ (h2 h)).map fun _ _ => trivial

/-- The logged run of `structureAt`. -/
theorem scoped_structureAt (J : UInt32) :
    Logs (Scoped k.S) (structureAt H.logging k J) (fun _ => True) := by
  have t0 : InTree (position 0 J) := pathPos_zero_tree_lt J
  have t1 : InTree (position 1 (position 0 J).tree) := pathPos_one_tree_lt J
  have t2 : InTree (position 2 (position 1 (position 0 J).tree).tree) := by
    show (pathPos J 2).tree.toNat < 2 ^ 0
    rw [pathPos_two_tree]
    decide
  have s1 : ((position 1 (position 0 J).tree).tree <<< (height 1).toUInt32 |||
      (position 1 (position 0 J).tree).leaf).toNat < 2 ^ 24 := by
    have := pathPos_one_below J
    have h0 := pathPos_zero_tree_lt J
    rwa [← this] at h0
  have s2 : ((position 2 (position 1 (position 0 J).tree).tree).tree <<< (height 2).toUInt32 |||
      (position 2 (position 1 (position 0 J).tree).tree).leaf).toNat < 2 ^ 16 := by
    have := pathPos_two_below J
    have h1 := pathPos_one_tree_lt J
    rwa [← this] at h1
  unfold structureAt
  refine Logs.bind (scoped_forsSign _ _) fun _ _ => ?_
  refine Logs.bind (scoped_xmssTree _ t0) fun _ _ => ?_
  refine Logs.bind (scoped_signedNode _ (fun _ => ⟨J, rfl⟩) nofun nofun) fun _ _ => ?_
  refine Logs.bind (scoped_otsCounter _ _) fun _ _ => ?_
  refine Logs.bind (scoped_xmssTree _ t1) fun _ _ => ?_
  refine Logs.bind (scoped_signedNode _ nofun (fun _ => s1) nofun) fun _ _ => ?_
  refine Logs.bind (scoped_otsCounter _ _) fun _ _ => ?_
  refine Logs.bind (scoped_xmssTree _ t2) fun _ _ => ?_
  refine Logs.bind (scoped_signedNode _ nofun nofun (fun _ => s2)) fun _ _ => ?_
  exact Logs.bind (scoped_otsCounter _ _) fun _ _ => Logs.pure trivial

end Signer

/-- **The calls of the honest structure are on the hypertree.** Every evaluation that the honest
structure on the paths of a list of positions makes is a call of the key, and its address is on
the hypertree if it is a call of F at type 3, of H or of T. -/
theorem scoped_structureOn (H : Hashes Id) (k : Seeds) (positions : List UInt32) :
    ∀ q ∈ trace (structureOn H.logging k positions), Scoped k.S q := by
  refine Logs.trace (Q := fun _ => True) ?_
  unfold structureOn
  exact Logs.forM (fun J => scoped_structureAt J) positions

/-! ## The targets of the first stage -/

open Plant

section Targets

variable {X : Type} [DecidableEq X] (K : Kind X) (H : Hashes Id) (mode : Mode) (S : Node)
  (sec : Address → Node) (sib : Address → Vector UInt8 64)

omit [DecidableEq X] in
/-- A role call of the trace of the first stage is on the hypertree. -/
theorem onTree_of_trace {q : Query} (hq : q ∈ plantTrace H mode S sec sib) {c : Call}
    (hc : roleCall q.point = some c) : OnTree c := by
  obtain ⟨c', hp, -, hh⟩ := scoped_structureOn _ _ _ q hq
  have h1 := (decode_of_roleCall hc).1
  rw [hp, Encodings.decode_point c'] at h1
  obtain rfl := Option.some.inj h1
  exact hh

/-- A target is the pick of a call on the hypertree. -/
theorem onTree_of_target {ax : Address × X} (h : ax ∈ (plantRec K H mode S sec sib).1) :
    ∃ c, OnTree c ∧ K.pick c = some ax := by
  obtain ⟨q, hq, c, hc, hp⟩ := mem_plantRec_fst K H mode S sec sib h
  exact ⟨c, onTree_of_trace H mode S sec sib hq hc, hp⟩

/-- The targets have pairwise distinct addresses: one call per tweak. -/
theorem nodup_targets_address : ((plantRec K H mode S sec sib).1.map Prod.fst).Nodup := by
  refine (nodup_plantRec K H mode S sec sib).map_on ?_
  intro ax₁ h₁ ax₂ h₂ e
  obtain ⟨q₁, hq₁, c₁, hc₁, hp₁⟩ := mem_plantRec_fst K H mode S sec sib h₁
  obtain ⟨q₂, hq₂, c₂, hc₂, hp₂⟩ := mem_plantRec_fst K H mode S sec sib h₂
  have e' : (callQuery c₁).tweak = (callQuery c₂).tweak := by
    rw [← K.pick_tweak H c₁ _ _ hp₁, ← K.pick_tweak H c₂ _ _ hp₂, e]
  obtain rfl := eq_of_tweak K H mode S sec sib hq₁ hq₂ hc₁ hc₂ hp₁ e'
  exact Option.some.inj (hp₁.symm.trans hp₂)

/-- **The targets are at most as many as their addresses.** If a finite set holds the address of
every target, the number of targets is at most its cardinality. -/
theorem length_targets_le_card (s : Finset Address)
    (hs : ∀ ax ∈ (plantRec K H mode S sec sib).1, ax.1 ∈ s) :
    (plantRec K H mode S sec sib).1.length ≤ s.card := by
  have hn := nodup_targets_address K H mode S sec sib
  rw [← List.length_map (f := Prod.fst), ← List.toFinset_card_of_nodup hn]
  refine Finset.card_le_card fun a ha => ?_
  obtain ⟨ax, hax, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ha)
  exact hs ax hax

end Targets

end BonsaiProof.StandardModel.Counts
