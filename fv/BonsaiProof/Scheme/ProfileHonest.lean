import BonsaiProof.Scheme.ProfileExtraction

/-!
# Linking the honest trees of the byte profile

Starting with the honest FORS key, each layer signs the root of the previous
tree. The verifier reads the corresponding one-time signatures at strictly
increasing offsets. The last tree number is zero because the index contains
only as many bits as the sum of the layer heights. Consequently its root is
the one computed by key generation, even when its selected leaf is different.
-/

namespace BonsaiProof.Scheme.ProfileExtraction

open BonsaiSpec.Scheme BonsaiProof.Generic SpecLemmas
open HypertreeExtraction (Linked entry)

variable (p : Profile) (H : Profile.Hash Id) (sk : p.Key)

def treeRoot (l : Layer) (j : UInt32) :=
  (p.tree H sk.S sk.seed sk.prf sk.mode l (l.atIndex j)).run.1

def treeAt (r : Frame) (v : p.Value) : Tree p where
  leaf i :=
    let b := { r.pos with leaf := i.toUInt32 }
    (p.T H sk.S b.otsPublicKey
      (p.chainValues H sk.S sk.seed b (fun _ => p.steps)).run).run
  sibling h := (p.long H sk.prf.toArray siblingPersonalization.toArray
    (sk.S.toArray ++ (r.pos.treeNode h 1).encode)).run
  signed := v
  built := r.l.built sk.mode

theorem layer_root (sig : Bytes) (r : Frame) (v : p.Value) :
    (layer p H sk.S sig r (treeAt p H sk r v)).root = treeRoot p H sk r.l r.j := by
  rw [treeRoot, Profile.tree, prunedSubtree_fst]
  rfl

def firstValue (D : Digest512) :=
  let a := forest p D
  let secret := fun i => (p.F H sk.S (a.forsSecret i) sk.seed).run
  compressRoots p H sk.S a (honest p H sk.S D secret)

/-- Look up a signed node by the offset at which the verifier reads its signature. -/
def inputs : List Frame → p.Value → Frame → p.Value
  | [], v, _ => v
  | r :: rs, v, x =>
    if x.off = r.off then v else inputs rs (treeRoot p H sk r.l r.j) x

def lastValue : List Frame → p.Value → p.Value
  | [], v => v
  | r :: rs, _ => lastValue rs (treeRoot p H sk r.l r.j)

def atFrames (rs : List Frame) (v : p.Value) (r : Frame) :=
  treeAt p H sk r (inputs p H sk rs v r)

theorem off_le (ls : List Layer) (j : UInt32) (off : ℕ) :
    ∀ r ∈ frames p ls j off, off ≤ r.off := by
  induction ls generalizing j off with
  | nil => simp [frames]
  | cons l ls ih =>
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · exact le_rfl
    · exact le_trans (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
        (ih _ _ r hr)

theorem linked (sig : Bytes) (ls : List Layer) (j : UInt32) (off : ℕ) (v : p.Value) :
    let rs := frames p ls j off
    let top := lastValue p H sk rs v
    let L := layers p H sk.S sig (atFrames p H sk rs v) ls j off
    Linked L top ∧ entry L top = v := by
  induction ls generalizing j off v with
  | nil => exact ⟨trivial, rfl⟩
  | cons l ls ih =>
    let r : Frame := ⟨l, j, off⟩
    let next := off + p.otsSize + p.n * l.fullHeight
    let rs := frames p ls r.pos.tree next
    let u := treeRoot p H sk l j
    have eq : (rs.map fun x => layer p H sk.S sig x (atFrames p H sk (r :: rs) v x)) =
        layers p H sk.S sig (atFrames p H sk rs u) ls r.pos.tree next := by
      refine List.map_congr_left fun x hx => ?_
      have hx' := off_le p ls r.pos.tree next x hx
      have hne : x.off ≠ r.off := by
        change x.off ≠ off
        dsimp [next, Profile.otsSize, counterBytes] at hx'
        omega
      simp only [atFrames, inputs, ite_eq_right hne]
      rfl
    change Linked (layer p H sk.S sig r (atFrames p H sk (r :: rs) v r) ::
      rs.map fun x => layer p H sk.S sig x (atFrames p H sk (r :: rs) v x))
        (lastValue p H sk rs u) ∧ _ = v
    rw [eq, Linked]
    have h := ih r.pos.tree next u
    exact ⟨⟨(layer_root p H sk sig r _).trans h.2.symm, h.1⟩, by
      simp only [layers, frames, List.map_cons, entry, layer, atFrames, treeAt, inputs, ↓reduceIte]⟩

theorem tree_number (l : Layer) (hl : l.fullHeight < 32) (j : UInt32) :
    (l.atIndex j).tree.toNat = j.toNat / 2 ^ l.fullHeight := by
  simp only [Layer.atIndex, UInt32.toNat_shiftRight, UInt32.toNat_ofNat',
    Nat.mod_eq_of_lt (show l.fullHeight < 2 ^ 32 by omega), Nat.mod_eq_of_lt hl,
    Nat.shiftRight_eq_div_pow]

theorem root_at_zero (l : Layer) (hl : l.fullHeight < 32) (j : UInt32)
    (hj : j.toNat < 2 ^ l.fullHeight) : treeRoot p H sk l j = treeRoot p H sk l 0 := by
  have he : (l.atIndex j).tree = (l.atIndex 0).tree := by
    apply UInt32.toNat_inj.mp
    rw [tree_number l hl, tree_number l hl, Nat.div_eq_of_lt hj]
    simp
  unfold treeRoot Profile.tree
  rw [prunedSubtree_fst, prunedSubtree_fst]
  simp only [Layer.atIndex] at he
  simp only [Layer.atIndex, Position.treeNode, Position.address, he]
  rfl

/-- The successive shifts consume the whole hypertree index. -/
theorem final_tree (ls : List Layer) (j : UInt32) (off : ℕ) (v : p.Value)
    (hl : ∀ a ∈ ls ++ [p.top], a.fullHeight < 32)
    (hj : j.toNat < 2 ^ ((ls ++ [p.top]).map Layer.fullHeight).sum) :
    lastValue p H sk (frames p (ls ++ [p.top]) j off) v = treeRoot p H sk p.top 0 := by
  induction ls generalizing j off v with
  | nil =>
    simp only [List.nil_append, List.map_singleton, List.sum_singleton] at hj
    exact root_at_zero p H sk p.top (hl _ (by simp)) j hj
  | cons l ls ih =>
    simp only [List.cons_append] at hl hj ⊢
    have hj' : (l.atIndex j).tree.toNat < 2 ^ ((ls ++ [p.top]).map Layer.fullHeight).sum := by
      rw [tree_number l (hl _ List.mem_cons_self)]
      apply Nat.div_lt_of_lt_mul
      rw [← Nat.pow_add]
      exact hj
    exact ih (l.atIndex j).tree (off + p.otsSize + p.n * l.fullHeight)
      (treeRoot p H sk l j) (fun b hb => hl b (List.mem_cons_of_mem _ hb)) hj'

theorem read_of_occurs {b : Bytes} {off : ℕ} {v : p.Value}
    (h : ReadsAt b off v.toArray) : p.read b off = v := by
  ext i hi
  have he := h i (by simpa using hi)
  rw [show v.toArray[i]? = some v[i] by simp [hi]] at he
  simp [Profile.read, Array.getD_eq_getD_getElem?, he]

theorem read_seed : p.read sk.public 0 = sk.S :=
  read_of_occurs p ((readsAt_self _).append_left _)

theorem read_root : p.read sk.public p.n = sk.root := by
  apply read_of_occurs
  simpa [Profile.Key.public] using (readsAt_self sk.root.toArray).append_right sk.S.toArray

def Heights (p : Profile) : Prop := ∀ l ∈ p.layers, l.fullHeight < 32

theorem top_root (hp : Heights p) (D : Digest512) :
    lastValue p H sk (frames p p.layers (p.index D) p.forsEnd) (firstValue p H sk D) =
      treeRoot p H sk p.top 0 := by
  apply final_tree p H sk p.lowerLayers _ _ _ hp
  have h := bits_lt D.toArray (p.forsTreeCount * forsHeight) p.positionBits
  rw [Profile.index, UInt32.toNat_ofNat']
  exact lt_of_le_of_lt (Nat.mod_le _ _) h

def treesFor (D : Digest512) :=
  atFrames p H sk (frames p p.layers (p.index D) p.forsEnd) (firstValue p H sk D)

/-- The live-leaf condition along the whole route is exactly the slice
check performed in a signing trial. The honest inputs can be arbitrary. -/
theorem clean_inSlice (sig : Bytes) (values : Frame → p.Value)
    (ls : List Layer) (j : UInt32) (off : ℕ)
    (h : ∀ l ∈ layers p H sk.S sig (fun r => treeAt p H sk r (values r)) ls j off,
      l.Clean) : Profile.inSlice sk.mode ls j = true := by
  induction ls generalizing j off with
  | nil => rfl
  | cons l ls ih =>
    simp only [layers, frames, List.map_cons, List.forall_mem_cons] at h
    rw [Profile.inSlice, Bool.and_eq_true]
    exact ⟨decide_eq_true h.1, ih _ _ h.2⟩

/-- The deterministic cases of a forgery. Each input uses the bytes and
offsets of the verifying signature. The clean FORS case includes the fact
that every selected leaf is live. -/
def CasesWith (sig : Bytes) (D : Digest512)
    (leaf : Frame → Tree p → p.Value → Prop) : Prop :=
  let rs := frames p p.layers (p.index D) p.forsEnd
  let trees := treesFor p H sk D
  let L := route p H sk.S sig trees D
  let a := forest p D
  let secret := fun i => (p.F H sk.S (a.forsSecret i) sk.seed).run
  (ForsEvent p H sk.S sig D secret ∧ p.accepts sk.mode D = true) ∨
    ∃ j r v, rs[j]? = some r ∧
      HypertreeExtraction.climb (L.take j) (forsKey p H sk.S sig D) = some v ∧
      EventWith p H sk.S sig r (trees r) v (leaf r (trees r) v)

def Cases (sig : Bytes) (D : Digest512) : Prop :=
  CasesWith p H sk sig D (Leaf p H sk.S sig)

/-- Supply the profile-specific one-time signature argument only for a live
leaf. All offsets, path collisions and FORS cases pass through unchanged. -/
theorem Cases.refine {sig : Bytes} {D : Digest512} (hc : Cases p H sk sig D)
    (leaf : Frame → Tree p → p.Value → Prop)
    (h : ∀ r signed v, p.validWotsDigits (digitsAt p H sk.S sig r v) = true →
      Leaf p H sk.S sig r (treeAt p H sk r signed) v →
      leaf r (treeAt p H sk r signed) v) :
    CasesWith p H sk sig D leaf := by
  rcases hc with hf | ⟨j, r, v, hj, hv, hg, he⟩
  · exact .inl hf
  refine .inr ⟨j, r, v, hj, hv, hg, ?_⟩
  rcases he with ⟨hi, hl⟩ | hp
  · exact .inl ⟨hi, h r _ v hg hl⟩
  · exact .inr hp

theorem extract_key (hp : Heights p) (hr : treeRoot p H sk p.top 0 = sk.root)
    (ctx M sig : Bytes) (hv : (p.verify H sk.public ctx M sig).run = true) :
    ∃ msg, messageWithContext ctx M = some msg ∧
      let D := (p.digest H (p.read sig 0) sk.S sk.public msg).run
      p.grindOK D = true ∧ Cases p H sk sig D := by
  cases hm : messageWithContext ctx M with
  | none =>
    simp [Profile.verify, hm] at hv
  | some msg =>
    let D := (p.digest H (p.read sig 0) sk.S sk.public msg).run
    obtain ⟨msg', he, hg, hc⟩ := verify_climb p H sig (treesFor p H sk D) _ _ _ hv
    rw [hm] at he
    cases he
    rw [read_seed] at hg hc
    rw [read_root] at hc
    have h := linked p H sk sig p.layers (p.index D) p.forsEnd (firstValue p H sk D)
    dsimp only at h
    rw [top_root p H sk hp D, hr] at h
    refine ⟨msg, rfl, hg, ?_⟩
    rcases extract p H sk.S sig (treesFor p H sk D) D sk.root
      (fun i => (p.F H sk.S ((forest p D).forsSecret i) sk.seed).run) hc h.1 h.2 with
      ⟨hf, hclean⟩ | htree
    · exact .inl ⟨hf, Bool.and_eq_true _ _ |>.mpr
        ⟨hg, clean_inSlice p H sk sig _ _ _ p.forsEnd hclean⟩⟩
    · exact .inr htree

/-- The executable verifier at a generated public key yields a concrete FORS
or hypertree case. No assumptions about the hash family or signing history. -/
theorem extract_keyGen (hp : Heights p) (mode : Mode) (K : p.Secret) (S : p.Value)
    (ctx M sig : Bytes) :
    let k := (p.keyGen H mode K S).run
    (p.verify H k.public ctx M sig).run = true →
      ∃ msg, messageWithContext ctx M = some msg ∧
        let D := (p.digest H (p.read sig 0) k.S k.public msg).run
        p.grindOK D = true ∧ Cases p H k sig D :=
  extract_key p H _ hp rfl ctx M sig

end BonsaiProof.Scheme.ProfileExtraction
