import BonsaiSpec.Scheme.Pruning
import BonsaiSpec.Scheme.KeyGen
import BonsaiSpec.Scheme.Signature

/-!
# Positions

The facts about `position` of `BonsaiSpec/Scheme`, the path of positions of a hypertree index, and
the live positions of a regular key. Every other file takes them from here.

Source: spec section 3 ("Position"); spec sections 1.3 and 1.4.

Sections:

- one position: `position layer J` splits `J` into the leaf `J mod 2^h` and the tree `J / 2^h`,
  and the two parts give `J` back (`position_tree_shiftLeft_or_leaf`);
- the path of positions: `pathPos J ℓ` is the position at layer `ℓ` on the path of `J`, as
  `signDetail` and `verifySignature` visit it, with its leaves and tree numbers as bits of `J`;
- the layers of a signature: `sigLayer σ ℓ`;
- live positions: `Live k p` (the key builds the leaf of `p`), `builtHeight_le`, the mask
  `0xFE008080` as arithmetic, `isLive_iff` (a position is live exactly when its leaf is in the
  live slice at every layer), and an accepted position is live at every layer
  (`live_of_acceptsPosition`).

Everything here is arithmetic on 32-bit words. There is no hash and no monad.
-/

namespace BonsaiProof.Scheme

open BonsaiSpec.Scheme

/-! ## One position -/

/-- A statement about the three layers is its three instances. -/
theorem forall_fin3 {P : Fin 3 → Prop} : (∀ i, P i) ↔ P 0 ∧ P 1 ∧ P 2 :=
  ⟨fun h => ⟨h 0, h 1, h 2⟩, fun ⟨h0, h1, h2⟩ i => match i with | 0 => h0 | 1 => h1 | 2 => h2⟩

/-- The layer of `position layer J` is `layer`. -/
theorem position_layer (layer : Fin 3) (J : UInt32) : (position layer J).layer = layer :=
  rfl

/-- The leaf of a position is the index modulo `2^h`, as a number. -/
theorem position_leaf_toNat (layer : Fin 3) (J : UInt32) :
    (position layer J).leaf.toNat = J.toNat % 2 ^ height layer := by
  revert layer
  exact forall_fin3.mpr ⟨rfl, rfl, rfl⟩

/-- The tree of a position is the index divided by `2^h`, as a number. -/
theorem position_tree_toNat (layer : Fin 3) (J : UInt32) :
    (position layer J).tree.toNat = J.toNat / 2 ^ height layer := by
  revert layer
  exact forall_fin3.mpr
    ⟨Nat.shiftRight_eq_div_pow _ _, Nat.shiftRight_eq_div_pow _ _, Nat.shiftRight_eq_div_pow _ _⟩

/-- The leaf of a position is a leaf of a tree of its layer. -/
theorem position_leaf_lt (layer : Fin 3) (J : UInt32) :
    (position layer J).leaf.toNat < 2 ^ height layer := by
  rw [position_leaf_toNat]
  exact Nat.mod_lt _ (Nat.two_pow_pos _)

/-- A position determines its index: the tree shifted left by the height of the layer, joined
with the leaf. This is the tree number, in the layer below, of the tree below the position. -/
theorem position_tree_shiftLeft_or_leaf (layer : Fin 3) (J : UInt32) :
    (position layer J).tree <<< (height layer).toUInt32 ||| (position layer J).leaf = J := by
  apply UInt32.toNat_inj.mp
  rw [UInt32.toNat_or, UInt32.toNat_shiftLeft, position_leaf_toNat, position_tree_toNat]
  have hJ := J.toNat_lt
  revert layer
  refine forall_fin3.mpr ⟨?_, ?_, ?_⟩
  · show (J.toNat / 2 ^ 8) <<< 8 % 2 ^ 32 ||| J.toNat % 2 ^ 8 = J.toNat
    rw [Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega), Nat.mul_comm,
      ← Nat.two_pow_add_eq_or_of_lt (Nat.mod_lt _ (by decide))]
    omega
  · show (J.toNat / 2 ^ 8) <<< 8 % 2 ^ 32 ||| J.toNat % 2 ^ 8 = J.toNat
    rw [Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega), Nat.mul_comm,
      ← Nat.two_pow_add_eq_or_of_lt (Nat.mod_lt _ (by decide))]
    omega
  · show (J.toNat / 2 ^ 16) <<< 16 % 2 ^ 32 ||| J.toNat % 2 ^ 16 = J.toNat
    rw [Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega), Nat.mul_comm,
      ← Nat.two_pow_add_eq_or_of_lt (Nat.mod_lt _ (by decide))]
    omega

/-! ## The path of positions -/

/-- The positions on the path of the hypertree position `J`: the leaf of the bottom tree, then at
each layer the leaf that signs the tree below. Layer 0 splits `J`, and each layer above splits
the tree number of the layer below. `signDetail` and `verifySignature` visit these three
positions. -/
def pathPos (J : UInt32) : Fin 3 → Position
  | 0 => position 0 J
  | 1 => position 1 (position 0 J).tree
  | 2 => position 2 (position 1 (position 0 J).tree).tree

/-- The layer of the position at layer `layer` on a path is `layer`. -/
@[simp] theorem pathPos_layer (J : UInt32) (layer : Fin 3) :
    (pathPos J layer).layer = layer := by
  revert layer
  exact forall_fin3.mpr ⟨rfl, rfl, rfl⟩

/-- Each position on a path has its leaf in range for its layer. -/
theorem pathPos_leaf_lt (J : UInt32) (layer : Fin 3) :
    (pathPos J layer).leaf.toNat < 2 ^ height layer := by
  revert layer
  exact forall_fin3.mpr ⟨position_leaf_lt 0 _, position_leaf_lt 1 _, position_leaf_lt 2 _⟩

/-- The leaf at layer 0 is bits 0 to 7 of `J`. -/
theorem pathPos_zero_leaf_toNat (J : UInt32) :
    (pathPos J 0).leaf.toNat = J.toNat % 2 ^ 8 := position_leaf_toNat 0 J

/-- The tree at layer 0 is bits 8 to 31 of `J`. -/
theorem pathPos_zero_tree_toNat (J : UInt32) :
    (pathPos J 0).tree.toNat = J.toNat / 2 ^ 8 := position_tree_toNat 0 J

/-- The leaf at layer 1 is bits 8 to 15 of `J`. -/
theorem pathPos_one_leaf_toNat (J : UInt32) :
    (pathPos J 1).leaf.toNat = J.toNat / 2 ^ 8 % 2 ^ 8 := by
  show (position 1 _).leaf.toNat = _
  rw [position_leaf_toNat, position_tree_toNat]

/-- The tree at layer 1 is bits 16 to 31 of `J`. -/
theorem pathPos_one_tree_toNat (J : UInt32) :
    (pathPos J 1).tree.toNat = J.toNat / 2 ^ 16 := by
  show (position 1 _).tree.toNat = _
  rw [position_tree_toNat, position_tree_toNat]
  show J.toNat / 2 ^ 8 / 2 ^ 8 = _
  omega

/-- The leaf at layer 2 is bits 16 to 31 of `J`. -/
theorem pathPos_two_leaf_toNat (J : UInt32) :
    (pathPos J 2).leaf.toNat = J.toNat / 2 ^ 16 := by
  have hJ := J.toNat_lt
  show (position 2 (pathPos J 1).tree).leaf.toNat = _
  rw [position_leaf_toNat, pathPos_one_tree_toNat]
  show J.toNat / 2 ^ 16 % 2 ^ 16 = _
  omega

/-- The tree number at layer 0 is below `2^24`. -/
theorem pathPos_zero_tree_lt (J : UInt32) : (pathPos J 0).tree.toNat < 2 ^ 24 := by
  have hJ := J.toNat_lt
  rw [pathPos_zero_tree_toNat]
  omega

/-- The tree number at layer 1 is below `2^16`. -/
theorem pathPos_one_tree_lt (J : UInt32) : (pathPos J 1).tree.toNat < 2 ^ 16 := by
  have hJ := J.toNat_lt
  rw [pathPos_one_tree_toNat]
  omega

/-- The top position of every path is in tree 0 of layer 2, the tree of `PK.root`. -/
theorem pathPos_two_tree (J : UInt32) : (pathPos J 2).tree = 0 := by
  have hJ := J.toNat_lt
  apply UInt32.toNat_inj.mp
  show (position 2 (pathPos J 1).tree).tree.toNat = _
  rw [position_tree_toNat, pathPos_one_tree_toNat]
  show J.toNat / 2 ^ 16 / 2 ^ 16 = 0
  omega

/-- The tree below the position at layer 1 is the tree of the position at layer 0. -/
theorem pathPos_one_below (J : UInt32) :
    (pathPos J 1).tree <<< (height 1).toUInt32 ||| (pathPos J 1).leaf =
      (pathPos J 0).tree :=
  position_tree_shiftLeft_or_leaf 1 _

/-- The tree below the position at layer 2 is the tree of the position at layer 1. -/
theorem pathPos_two_below (J : UInt32) :
    (pathPos J 2).tree <<< (height 2).toUInt32 ||| (pathPos J 2).leaf =
      (pathPos J 1).tree :=
  position_tree_shiftLeft_or_leaf 2 _

/-! ## The layers of a signature -/

/-- The part of a signature for layer `ℓ`. -/
def sigLayer (σ : Signature) : (ℓ : Fin 3) → XmssSig (height ℓ)
  | 0 => σ.layer0
  | 1 => σ.layer1
  | 2 => σ.layer2

/-! ## Live positions -/

/-- The leaf of `p` is in the slice of its tree that a key of the mode of `k` builds. Every leaf
of a custody key is. -/
def Live (k : Seeds) (p : Position) : Prop := p.leaf.toNat < 2 ^ builtHeight k.mode p.layer

/-- The built height of a layer is at most its height. -/
theorem builtHeight_le (mode : Mode) (layer : Fin 3) : builtHeight mode layer ≤ height layer := by
  cases mode <;> revert layer <;> decide

/-- A leaf of a custody key is always in the built slice. -/
theorem live_of_custody (k : Seeds) (hmode : k.mode = .custody) (p : Position)
    (hleaf : p.leaf.toNat < 2 ^ height p.layer) : Live k p := by
  unfold Live
  rw [hmode]
  exact hleaf

private theorem testBit_mask (i : Nat) :
    Nat.testBit 0xFE008080 i = (i = 7 ∨ i = 15 ∨ (25 ≤ i ∧ i < 32) : Bool) := by
  by_cases hi : i < 32
  · revert i
    decide
  · have : Nat.testBit 0xFE008080 i = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide)
        (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt hi)))
    rw [this]
    simp; omega

/-- The mask `0xFE008080` as arithmetic: the leaf index at each layer is in the slice that a
regular key builds. -/
theorem and_prunedMask_eq_zero_iff (n : Nat) :
    n &&& 0xFE008080 = 0 ↔
      n % 2 ^ 8 < 2 ^ 7 ∧ n / 2 ^ 8 % 2 ^ 8 < 2 ^ 7 ∧ n / 2 ^ 16 % 2 ^ 16 < 2 ^ 9 := by
  have key : n &&& 0xFE008080 = 0 ↔
      ∀ i, (i = 7 ∨ i = 15 ∨ (25 ≤ i ∧ i < 32)) → n / 2 ^ i % 2 = 0 := by
    constructor
    · intro h i hi
      have := congrArg (Nat.testBit · i) h
      simp only [Nat.testBit_and, testBit_mask, Nat.zero_testBit, hi, decide_true,
        Bool.and_true] at this
      rw [Nat.testBit_eq_decide_div_mod_eq] at this
      have h2 := Nat.mod_lt (n / 2 ^ i) (show 0 < 2 by decide)
      simp at this
      omega
    · intro h
      apply Nat.eq_of_testBit_eq
      intro i
      rw [Nat.testBit_and, testBit_mask, Nat.zero_testBit]
      by_cases hi : i = 7 ∨ i = 15 ∨ (25 ≤ i ∧ i < 32)
      · have := h i hi
        rw [Nat.testBit_eq_decide_div_mod_eq]
        simp [this]
      · simp [hi]
  rw [key]
  constructor
  · intro h
    have h7 := h 7 (by omega)
    have h15 := h 15 (by omega)
    have h25 := h 25 (by omega)
    have h26 := h 26 (by omega)
    have h27 := h 27 (by omega)
    have h28 := h 28 (by omega)
    have h29 := h 29 (by omega)
    have h30 := h 30 (by omega)
    have h31 := h 31 (by omega)
    omega
  · rintro ⟨h0, h1, h2⟩ i hi
    rcases hi with rfl | rfl | ⟨hlo, hhi⟩
    · omega
    · omega
    · obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl :
          i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 := by omega
      all_goals omega

/-- `isLive` on the number `J`. -/
theorem isLive_iff_toNat (J : UInt32) : isLive J = true ↔ J.toNat &&& 0xFE008080 = 0 := by
  simp only [isLive, prunedPositionBits, beq_iff_eq]
  rw [← UInt32.toNat_inj, UInt32.toNat_and]
  rfl

/-- **Pruning**: a position `J` is live, `J & 0xFE008080 = 0`, exactly when at every layer the
leaf of `J` is in the live slice. -/
theorem isLive_iff (J : UInt32) :
    isLive J = true ↔ ∀ layer, inLiveSlice layer (pathPos J layer).leaf = true := by
  have hJ := J.toNat_lt
  have h2 : J.toNat / 2 ^ 16 % 2 ^ 16 = J.toNat / 2 ^ 16 := by omega
  rw [isLive_iff_toNat, and_prunedMask_eq_zero_iff, forall_fin3, h2]
  simp only [inLiveSlice, pathPos_zero_leaf_toNat, pathPos_one_leaf_toNat,
    pathPos_two_leaf_toNat, decide_eq_true_eq]

/-- An accepted position has, at every layer, its leaf in the subtree that the key builds: every
leaf for a custody key, and the live slice for a regular key. -/
theorem acceptsPosition_leaf_lt (mode : Mode) (J : UInt32) (h : acceptsPosition mode J = true)
    (layer : Fin 3) : (pathPos J layer).leaf.toNat < 2 ^ builtHeight mode layer := by
  cases mode with
  | custody => exact pathPos_leaf_lt J layer
  | regular =>
    have := (isLive_iff J).mp h layer
    simpa [inLiveSlice, builtHeight] using this

/-- An accepted position is live at every layer of its path: the key builds each leaf. -/
theorem live_of_acceptsPosition (k : Seeds) (J : UInt32)
    (h : acceptsPosition k.mode J = true) (ℓ : Fin 3) : Live k (pathPos J ℓ) := by
  unfold Live
  rw [pathPos_layer]
  exact acceptsPosition_leaf_lt k.mode J h ℓ

end BonsaiProof.Scheme
