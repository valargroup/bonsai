import BonsaiProof.Scheme.ProfileHonest

/-!
# One signed node per WOTS address

The first layer signs a FORS key fixed by its position. Each subsequent
layer signs the root of a tree fixed by the tree number passed up to it.
Neither the selected FORS indices nor the leaf used to compute that root
can change the signed node. This argument permits repeated signing requests
and applies to both profiles.
-/

namespace BonsaiProof.Scheme.ProfileExtraction

open BonsaiSpec.Scheme SpecLemmas

variable (p : Profile) (H : Profile.Hash Id) (k : p.Key)

/-- The layer height need not be a particular scheme constant. Recover the
index from the quotient and remainder recorded in the position. -/
theorem atIndex_inj (l : Layer) (hl : l.fullHeight < 32) : Function.Injective l.atIndex := by
  have recover (j : UInt32) :
      (l.atIndex j).leaf.toNat + 2 ^ l.fullHeight * (l.atIndex j).tree.toNat = j.toNat := by
    rw [tree_number l hl]
    simp only [Layer.atIndex, UInt32.toNat_mod, UInt32.toNat_shiftLeft, Nat.shiftLeft_eq,
      UInt32.toNat_ofNat', Nat.mod_eq_of_lt (show l.fullHeight < 2 ^ 32 by omega),
      Nat.mod_eq_of_lt hl, UInt32.reduceToNat, one_mul,
      Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) hl : 2 ^ l.fullHeight < 2 ^ 32)]
    exact Nat.mod_add_div _ _
  intro i j e
  apply UInt32.toNat_inj.mp
  rw [← recover i, ← recover j, e]

/-- The index of the authentication path changes the path, never the root. -/
theorem root_of_tree_eq (l : Layer) {j j' : UInt32}
    (he : (l.atIndex j).tree = (l.atIndex j').tree) :
    treeRoot p H k l j = treeRoot p H k l j' := by
  unfold treeRoot Profile.tree
  rw [prunedSubtree_fst, prunedSubtree_fst]
  simp only [Layer.atIndex] at he
  simp only [Layer.atIndex, Position.treeNode, Position.address, he]
  rfl

theorem frame_level {ls : List Layer} {j : UInt32} {off : ℕ} {r : Frame}
    (hr : r ∈ frames p ls j off) : r.pos.layer ∈ ls.map Layer.level := by
  induction ls generalizing j off with
  | nil => simp [frames] at hr
  | cons l ls ih =>
    rcases List.mem_cons.mp hr with rfl | h
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih h)

theorem inputs_tail (l : Layer) (ls : List Layer) (j : UInt32) (off : ℕ)
    (v : p.Value) {r : Frame}
    (hr : r ∈ frames p ls (l.atIndex j).tree (off + p.otsSize + p.n * l.fullHeight)) :
    inputs p H k (frames p (l :: ls) j off) v r =
      inputs p H k (frames p ls (l.atIndex j).tree (off + p.otsSize + p.n * l.fullHeight))
        (treeRoot p H k l j) r := by
  have h := off_le p _ _ _ _ hr
  have ne : r.off ≠ off := by unfold Profile.otsSize at h; unfold counterBytes at h; omega
  simp only [frames, inputs, ite_eq_right ne]

/-- At the start of a suffix we need only know that equal positions
have equal inputs. Passing the root up establishes this for the next layer. -/
theorem inputs_unique (ls : List Layer) (hl : ∀ a ∈ ls, a.fullHeight < 32) (hn : (ls.map Layer.level).Nodup)
    (j j' : UInt32) (off : ℕ) (v v' : p.Value)
    (init : ∀ l tail, ls = l :: tail → l.atIndex j = l.atIndex j' → v = v')
    {r r' : Frame} (hr : r ∈ frames p ls j off) (hr' : r' ∈ frames p ls j' off)
    (he : r.pos = r'.pos) :
    inputs p H k (frames p ls j off) v r = inputs p H k (frames p ls j' off) v' r' := by
  induction ls generalizing j j' off v v' with
  | nil => simp [frames] at hr
  | cons l ls ih =>
    obtain ⟨fresh, nodup⟩ := List.nodup_cons.mp hn
    rcases List.mem_cons.mp hr with rfl | hr <;> rcases List.mem_cons.mp hr' with rfl | hr'
    · simp only [frames, inputs, ↓reduceIte]
      exact init l ls rfl he
    · have eq : l.level = r'.pos.layer := congrArg Position.layer he
      exact (fresh (eq.symm ▸ frame_level p hr')).elim
    · have eq : l.level = r.pos.layer := congrArg Position.layer he.symm
      exact (fresh (eq.symm ▸ frame_level p hr)).elim
    · rw [inputs_tail p H k l ls j off v hr, inputs_tail p H k l ls j' off v' hr']
      refine ih (fun a ha => hl a (List.mem_cons_of_mem _ ha)) nodup _ _ _ _ _ ?_ hr hr'
      intro a tail e h
      apply root_of_tree_eq
      exact atIndex_inj a (hl a (by simp [e])) h

/-- Heights fit in the index and layer numbers distinguish frames. -/
def Separated (p : Profile) := Heights p ∧ (p.layers.map Layer.level).Nodup

theorem signed_unique (hp : Separated p) {D E : Digest512} {r r' : Frame}
    (hr : r ∈ frames p p.layers (p.index D) p.forsEnd)
    (hr' : r' ∈ frames p p.layers (p.index E) p.forsEnd)
    (he : r.pos = r'.pos) :
    (treesFor p H k D r).signed = (treesFor p H k E r').signed := by
  refine inputs_unique p H k p.layers hp.1 hp.2 _ _ _ _ _ ?_ hr hr' he
  intro l tail h e
  have hb : p.bottom = l := by
    have hd : p.bottom = p.layers.headD p.top := by
      unfold Profile.bottom Profile.layers
      cases p.lowerLayers <;> rfl
    rw [hd, h]
    rfl
  have eq : forest p D = forest p E := by unfold forest; rw [hb]; exact e
  unfold firstValue honest
  rw [eq]

theorem lite_separated : Separated Profile.lite := by
  simp [Separated, Heights, Profile.layers, Profile.lite]

theorem standard_separated : Separated Profile.standard := by
  simp [Separated, Heights, Profile.layers, Profile.standard, height]

end BonsaiProof.Scheme.ProfileExtraction
