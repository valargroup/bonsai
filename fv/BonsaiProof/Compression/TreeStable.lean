import BonsaiProof.Scheme.SpecLemmas

/-!
# Local congruence for the full and pruned tree algorithms

Changing a parent function away from the canonical pair of children
preserves the root and every authentication path. There is no premise
about the parent function at a derived sibling. The same bound on the
index describes the built slice and the left spine above it.
-/

namespace BonsaiProof.Compression.TreeStable

open BonsaiSpec.Scheme Scheme.SpecLemmas Generic.MerkleExtraction Generic.PrunedExtraction

structure Data (α : Type) where
  leaf : ℕ → α
  parent : ℕ → ℕ → α → α → α
  sibling : ℕ → α

variable {α : Type} (t u : Data α) (b : ℕ)

def value := prunedNode t.leaf t.parent t.sibling b

def pair (h i : ℕ) := (value t b h (2*i), value t b h (2*i+1))

def full (x h i : ℕ) := (subtree (m := Id) t.leaf t.parent x h i).run

def pruned (x h : ℕ) := (prunedSubtree (m := Id) t.leaf t.parent t.sibling b x h).run

structure Agrees (limit : ℕ) : Prop where
  leaves : t.leaf = u.leaf
  siblings : t.sibling = u.sibling
  computed : ∀ h i, h + 1 ≤ limit → i < 2 ^ (b - (h+1)) →
    let lr := pair t b h i
    t.parent (h+1) i lr.1 lr.2 = u.parent (h+1) i lr.1 lr.2

theorem full_value (x h i : ℕ) (hb : h ≤ b) (hi : i < 2 ^ (b-h)) :
    (full t x h i).1 = value t b h i := by
  have he : i = 0 ∨ h < b := by
    rcases lt_or_eq_of_le hb with h | rfl
    · exact .inr h
    · simp at hi
      exact .inl hi
  unfold full value
  rw [subtree_fst, prunedNode_of_le _ _ _ _ hb he]
  rfl

theorem pruned_value (x h : ℕ) : (pruned t b x h).1 = value t b h 0 := by
  unfold pruned value
  rw [prunedSubtree_fst, prunedNode_zero]
  rfl

theorem child_bound {h i : ℕ} (hh : h + 1 ≤ b) (hi : i < 2 ^ (b-(h+1))) :
    2*i < 2^(b-h) ∧ 2*i+1 < 2^(b-h) := by
  rw [show b-h = b-(h+1)+1 by omega, Nat.pow_succ]
  omega

variable {limit : ℕ} (hs : Agrees t u b limit)
include hs

theorem full_eq (x h i : ℕ) (hl : h ≤ limit) (hb : h ≤ b) (hi : i < 2 ^ (b-h)) :
    full t x h i = full u x h i := by
  induction h generalizing i with
  | zero => simp only [full, subtree, hs.leaves]
  | succ h ih =>
    obtain ⟨hlf, hrt⟩ := child_bound b hb hi
    have eq := hs.computed h i hl hi
    unfold pair at eq
    rw [← full_value t b x h _ (by omega) hlf, ← full_value t b x h _ (by omega) hrt] at eq
    have el := ih _ (by omega) (by omega) hlf
    have er := ih _ (by omega) (by omega) hrt
    unfold full at *
    rw [subtree, subtree]
    simp only [Id.run_bind, Id.run_pure, ← el, ← er, eq]

theorem pruned_eq (x h : ℕ) (hl : h ≤ limit) :
    pruned t b x h = pruned u b x h := by
  induction h with
  | zero => exact full_eq t u b hs _ _ _ hl (by omega) (by positivity)
  | succ h ih =>
    unfold pruned
    rw [prunedSubtree, prunedSubtree]
    split
    · exact full_eq t u b hs _ _ _ hl ‹_› (by positivity)
    rename_i hn
    have eq := hs.computed h 0 hl (by positivity)
    have he : value t b h 1 = t.sibling h := prunedNode_sibling _ _ _ _ (by omega) (by decide)
    simp only [pair, Nat.mul_zero, Nat.zero_add, he, ← pruned_value t b x] at eq
    have el := ih (by omega)
    unfold pruned at el eq
    simp only [Id.run_bind, Id.run_pure, ← el]
    erw [← hs.siblings, eq]
    rfl

theorem value_eq (h i : ℕ) (hl : h ≤ limit) (hi : i < 2 ^ (b-h) ∨ b ≤ h ∧ i = 1) :
    value t b h i = value u b h i := by
  by_cases he : i = 0
  · subst i
    rw [← pruned_value t b 0, ← pruned_value u b 0, pruned_eq t u b hs _ _ hl]
  rcases lt_or_ge h b with hb | hb
  · have hx := hi.resolve_right (fun e => (Nat.not_le_of_lt hb) e.1)
    rw [← full_value t b 0 _ _ hb.le hx, ← full_value u b 0 _ _ hb.le hx,
      full_eq t u b hs _ _ _ hl hb.le hx]
  · unfold value
    rw [prunedNode_sibling _ _ _ _ hb he, prunedNode_sibling _ _ _ _ hb he, hs.siblings]

end BonsaiProof.Compression.TreeStable
