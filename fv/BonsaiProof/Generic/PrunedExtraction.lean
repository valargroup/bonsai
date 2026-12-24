import BonsaiProof.Generic.MerkleExtraction

/-!
# Pruned extraction (L3P)

Forged paths through pruned regions (regular mode).

Source: lemma L3 of `fv/sphincs-roadmap.typ` and, for the pruned trees, the row on the derived
right siblings of the table in its section "Where Bonsai bends the roadmap"; spec section 1.4.

A pruned tree builds only the leaves below its leftmost node at height `built`. Above that node,
the right sibling at each height is a derived value and not the root of a subtree. L3P is the
extraction for such a tree: a path that computes its root starts from a built leaf, or collides
at a position whose value is a parent, or computes the value of a derived sibling at that
sibling's position.

The lemma is parametric, in the style of L3 (`BonsaiProof/Generic/MerkleExtraction.lean`): any node
type, leaf function, parent function, sibling function `sibling h` (the derived node at height
`h` and index 1) and heights.

- `spine` is the leftmost node at each height, and `prunedNode` the virtual tree of honest values.
  `BonsaiSpec.Scheme.prunedSubtree` in the monad `Id` computes `spine`
  (`prunedSubtree_fst` in `BonsaiProof/Scheme/SpecLemmas.lean`).
- `pruned_fold_cases` is L3P. For `built` at least the height of the tree nothing is pruned and
  the third case is empty (`pruned_fold_cases_of_le`): this is L3 for a custody key.
-/

namespace BonsaiProof.Generic.PrunedExtraction

open MerkleExtraction

variable {α : Type*} (leaf : ℕ → α) (parent : ℕ → ℕ → α → α → α) (sibling : ℕ → α) (built : ℕ)

/-- The leftmost node at height `h` of the pruned tree. Up to height `built` it is the node of
the full tree over the leaves. Above, it is the parent of the leftmost node below it and the
derived sibling at that height. -/
def spine : ℕ → α
  | 0 => leaf 0
  | h + 1 =>
    if h + 1 ≤ built then node leaf parent (h + 1) 0
    else parent (h + 1) 0 (spine h) (sibling h)

/-- The honest value at height `h` and index `i` of the pruned tree:

* index 0: the leftmost node `spine h`;
* below height `built`, index `i < 2^(built − h)`: the node of the full tree over the built
  leaves;
* from height `built`, index 1: the derived sibling `sibling h`.

At the other positions the tree has no honest value, and the definition returns the value of the
same expression. -/
def prunedNode (h i : ℕ) : α :=
  if i = 0 then spine leaf parent sibling built h
  else if h < built then node leaf parent h i
  else sibling h

/-- Up to height `built` the leftmost node is the node of the full tree. -/
theorem spine_of_le {h : ℕ} (hh : h ≤ built) :
    spine leaf parent sibling built h = node leaf parent h 0 := by
  cases h with
  | zero => rfl
  | succ h => simp [spine, hh]

/-- Above height `built` the leftmost node is the parent of the leftmost node below it and the
derived sibling. -/
theorem spine_succ_of_le {h : ℕ} (hh : built ≤ h) :
    spine leaf parent sibling built (h + 1) =
      parent (h + 1) 0 (spine leaf parent sibling built h) (sibling h) := by
  have hlt : ¬ h + 1 ≤ built := by omega
  simp [spine, hlt]

/-- Up to height `built` every value is the node of the full tree, except the derived sibling at
height `built`. -/
theorem prunedNode_of_le {h i : ℕ} (hh : h ≤ built) (hi : i = 0 ∨ h < built) :
    prunedNode leaf parent sibling built h i = node leaf parent h i := by
  unfold prunedNode
  split
  · rename_i h0
    rw [h0, spine_of_le leaf parent sibling built hh]
  · rcases hi with h0 | hlt
    · contradiction
    · simp [hlt]

/-- The value at index 0 is the leftmost node. -/
@[simp]
theorem prunedNode_zero (h : ℕ) :
    prunedNode leaf parent sibling built h 0 = spine leaf parent sibling built h := by
  simp [prunedNode]

/-- From height `built`, the value at a nonzero index is the derived sibling. -/
theorem prunedNode_sibling {h i : ℕ} (hh : built ≤ h) (hi : i ≠ 0) :
    prunedNode leaf parent sibling built h i = sibling h := by
  simp [prunedNode, hi, Nat.not_lt.mpr hh]

/-- The positions of the built slice above the leaves are parents. -/
theorem isParent_slice {h i : ℕ} (hh : h + 1 ≤ built) (hi : i < 2 ^ (built - (h + 1))) :
    IsParent parent (prunedNode leaf parent sibling built) h i := by
  have hi0 : i = 0 ∨ h + 1 < built := by
    rcases Nat.lt_or_ge (h + 1) built with hlt | hge
    · exact Or.inr hlt
    · left
      have : built - (h + 1) = 0 := by omega
      rw [this] at hi
      omega
  unfold IsParent
  rw [prunedNode_of_le leaf parent sibling built hh hi0,
    prunedNode_of_le leaf parent sibling built (Nat.le_of_succ_le hh) (Or.inr hh),
    prunedNode_of_le leaf parent sibling built (Nat.le_of_succ_le hh) (Or.inr hh)]
  rfl

/-- The leftmost positions above height `built` are parents: of the leftmost node below and the
derived sibling. -/
theorem isParent_spine {h : ℕ} (hh : built ≤ h) :
    IsParent parent (prunedNode leaf parent sibling built) h 0 := by
  unfold IsParent
  rw [prunedNode_zero, prunedNode_zero, spine_succ_of_le leaf parent sibling built hh,
    prunedNode_sibling leaf parent sibling built hh (by omega)]

/-- The positions that hold a parent, in one condition: the position at height `h + 1` and index
`i` with `i < 2^(built − (h + 1))` is in the built slice, or it is the leftmost position above
it. -/
theorem isParent_of_lt_built {h i : ℕ} (hi : i < 2 ^ (built - (h + 1))) :
    IsParent parent (prunedNode leaf parent sibling built) h i := by
  rcases Nat.lt_or_ge h built with hlt | hge
  · exact isParent_slice leaf parent sibling built hlt hi
  · obtain rfl : i = 0 := by
      rw [show built - (h + 1) = 0 by omega] at hi
      omega
    exact isParent_spine leaf parent sibling built hge

omit leaf parent sibling in
/-- On the path of a built leaf, the index at height `j + 1` satisfies the condition of
`isParent_of_lt_built`. -/
theorem div_lt_of_lt_built {idx : ℕ} (hidx : idx < 2 ^ built) (j : ℕ) :
    idx / 2 ^ (j + 1) < 2 ^ (built - (j + 1)) := by
  apply Nat.div_lt_of_lt_mul
  rw [← Nat.pow_add]
  exact Nat.lt_of_lt_of_le hidx (Nat.pow_le_pow_right (by omega) (by omega))

/-- Every position on the path of a built leaf is a parent. -/
theorem isParent_of_lt {idx : ℕ} (hidx : idx < 2 ^ built) (j : ℕ) :
    IsParent parent (prunedNode leaf parent sibling built) j (idx / 2 ^ (j + 1)) := by
  rcases Nat.lt_or_ge j built with hlt | hge
  · apply isParent_slice leaf parent sibling built hlt
    apply Nat.div_lt_of_lt_mul
    rw [← Nat.pow_add]
    have : j + 1 + (built - (j + 1)) = built := by omega
    rwa [this]
  · have h0 : idx / 2 ^ (j + 1) = 0 :=
      Nat.div_eq_of_lt (Nat.lt_of_lt_of_le hidx
        (Nat.pow_le_pow_right (by omega) (Nat.le_succ_of_le hge)))
    rw [h0]
    exact isParent_spine leaf parent sibling built hge

/-- **L3P** (pruned extraction). A path of the length of the tree, from the node `x` with leaf
index `idx`, computes the root of the pruned tree. Then one of:

* the leaf is in the built slice and `x` is the honest leaf with that index;
* at some level `j` of the path, at a position whose honest value is a parent, the computed
  children differ from the honest children and have the same parent (the event of L3). The
  position is in the built slice or is the leftmost position above it:
  `idx / 2^(j+1) < 2^(built − (j+1))`;
* the path leaves the built slice: at some height `h ≥ built` it passes the position of the
  derived sibling, index 1, and the node it computes there is the value of that sibling. -/
theorem pruned_fold_cases (idx : ℕ) (x : α) (path : List α) (hidx : idx < 2 ^ path.length)
    (hfold : fold parent 0 idx x path = prunedNode leaf parent sibling built path.length 0) :
    (idx < 2 ^ built ∧ x = leaf idx) ∨
    (∃ j L R, idx / 2 ^ (j + 1) < 2 ^ (built - (j + 1)) ∧
      PathCollision parent (prunedNode leaf parent sibling built) 0 idx x path j L R) ∨
    (∃ h, built ≤ h ∧ h < path.length ∧ idx / 2 ^ h = 1 ∧
      nodeAt parent 0 idx x path h = sibling h) := by
  have htop : fold parent 0 idx x path =
      prunedNode leaf parent sibling built (0 + path.length) (idx / 2 ^ path.length) := by
    rw [Nat.div_eq_of_lt hidx, Nat.zero_add]
    exact hfold
  rcases Nat.lt_or_ge idx (2 ^ built) with hlt | hge
  · rcases fold_cases parent (prunedNode leaf parent sibling built) 0 idx x path
        (fun j _ => by
          rw [Nat.zero_add]
          exact isParent_of_lt leaf parent sibling built hlt j) htop with hx | hc
    · left
      refine ⟨hlt, ?_⟩
      rw [hx]
      rcases Nat.eq_zero_or_pos idx with h0 | hpos
      · rw [h0]; rfl
      · have hb : 0 < built := by
          rcases Nat.eq_zero_or_pos built with hb0 | hb
          · rw [hb0] at hlt; omega
          · exact hb
        exact prunedNode_of_le leaf parent sibling built (Nat.zero_le _) (Or.inr hb)
    · obtain ⟨j, L, R, hc⟩ := hc
      exact Or.inr (Or.inl ⟨j, L, R, div_lt_of_lt_built built hlt j, hc⟩)
  · right
    have hne : idx ≠ 0 := by
      have := Nat.two_pow_pos built
      omega
    have hlo : 2 ^ idx.log2 ≤ idx := Nat.log2_self_le hne
    have hhi : idx < 2 ^ (idx.log2 + 1) := Nat.lt_log2_self
    have hbuilt : built ≤ idx.log2 := (Nat.le_log2 hne).mpr hge
    have hlen : idx.log2 < path.length := (Nat.log2_lt hne).mpr hidx
    have hdiv : idx / 2 ^ idx.log2 = 1 :=
      Nat.div_eq_of_lt_le (by omega) (by rw [Nat.pow_succ] at hhi; omega)
    rcases fold_cases_above parent (prunedNode leaf parent sibling built) 0 idx x path idx.log2
        (Nat.le_of_lt hlen)
        (fun j hj _ => by
          have h0 : idx / 2 ^ (j + 1) = 0 :=
            Nat.div_eq_of_lt (Nat.lt_of_lt_of_le hhi
              (Nat.pow_le_pow_right (by omega) (Nat.succ_le_succ hj)))
          rw [h0, Nat.zero_add]
          exact isParent_spine leaf parent sibling built (Nat.le_trans hbuilt hj)) htop with
      hx | ⟨j, L, R, hj, hc⟩
    · right
      refine ⟨idx.log2, hbuilt, hlen, hdiv, ?_⟩
      rw [hx, hdiv, Nat.zero_add]
      exact prunedNode_sibling leaf parent sibling built hbuilt (by omega)
    · refine Or.inl ⟨j, L, R, ?_, hc⟩
      rw [Nat.div_eq_of_lt (Nat.lt_of_lt_of_le hhi
        (Nat.pow_le_pow_right (by omega) (Nat.succ_le_succ hj)))]
      exact Nat.two_pow_pos _

/-- L3P for a tree that is built in full (`built` at least the height of the tree, as for a
custody key): the path does not leave the built slice, and the result is L3. -/
theorem pruned_fold_cases_of_le (idx : ℕ) (x : α) (path : List α) (hidx : idx < 2 ^ path.length)
    (hbuilt : path.length ≤ built)
    (hfold : fold parent 0 idx x path = prunedNode leaf parent sibling built path.length 0) :
    x = leaf idx ∨
    ∃ j L R, PathCollision parent (prunedNode leaf parent sibling built) 0 idx x path j L R := by
  rcases pruned_fold_cases leaf parent sibling built idx x path hidx hfold with
    ⟨-, hx⟩ | ⟨j, L, R, -, hc⟩ | ⟨h, hb, hh, -, -⟩
  · exact Or.inl hx
  · exact Or.inr ⟨j, L, R, hc⟩
  · omega

end BonsaiProof.Generic.PrunedExtraction
