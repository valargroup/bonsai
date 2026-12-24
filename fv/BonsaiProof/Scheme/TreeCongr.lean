import BonsaiProof.Scheme.Cells
import BonsaiProof.Scheme.Positions
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Congruence of the trees over cells, across public seeds and in the built leaves

The trees and the FORS signatures over cells (`BonsaiProof/Scheme/Cells.lean`) use the hash family
only for the roles H and T and the derived siblings, and a tree reads the chain ends only of the
leaves of its built slice. The reduction to WOTS+C of the standard-model proof uses these
statements: it computes the trees under a placeholder seed, from chain ends that it gets from its
challenger. There is no oracle and no probability.

- `subtree_congr_on` and `prunedSubtree_congr`: a tree depends on its leaves only at the indices
  below it, and a pruned tree only at the indices of its built slice.
- `TreeRoles H H' k k'`: the roles H and T and the derived siblings of `H'` under the seeds `k'`
  agree with those of `H` under `k`, and the key modes are equal. The public seeds may differ.
- `Cells.xmssTree_congr_live`: a tree over cells depends on the cells only through the 53 chain
  ends of the leaves of its built slice. `Cells.forsSign_congr_leaves` is the statement for the FORS
  signature at one position.
-/

namespace BonsaiProof.Scheme

open BonsaiSpec.Scheme

variable {m : Type → Type} [Monad m]

/-! ## Trees and their leaves -/

/-- A tree depends on its leaves only at the indices below its root. -/
theorem subtree_congr_on {leaf leaf' : ℕ → m Node} (parent : ℕ → ℕ → Node → Node → m Node)
    (x : ℕ) : ∀ (h i : ℕ), (∀ j, i * 2 ^ h ≤ j → j < (i + 1) * 2 ^ h → leaf' j = leaf j) →
      subtree leaf' parent x h i = subtree leaf parent x h i
  | 0, i, hl => by
    have e := hl i (by simp) (by simp)
    simp only [subtree, e]
  | h + 1, i, hl => by
    have a1 : i * 2 ^ (h + 1) = 2 * i * 2 ^ h := by ring
    have a2 : (i + 1) * 2 ^ (h + 1) = (2 * i + 1) * 2 ^ h + 2 ^ h := by ring
    have a3 : (2 * i + 1 + 1) * 2 ^ h = (2 * i + 1) * 2 ^ h + 2 ^ h := by ring
    have a4 : (2 * i + 1) * 2 ^ h = 2 * i * 2 ^ h + 2 ^ h := by ring
    have e1 := subtree_congr_on parent x h (2 * i) fun j h1 h2 => hl j (by omega) (by omega)
    have e2 := subtree_congr_on parent x h (2 * i + 1) fun j h1 h2 => hl j (by omega) (by omega)
    simp only [subtree, e1, e2]

/-- A pruned tree depends on its leaves only at the indices of its built slice. -/
theorem prunedSubtree_congr {leaf leaf' : ℕ → m Node} (parent : ℕ → ℕ → Node → Node → m Node)
    (sibling : ℕ → m Node) (built x : ℕ) (hl : ∀ j, j < 2 ^ built → leaf' j = leaf j) :
    ∀ h, prunedSubtree leaf' parent sibling built x h = prunedSubtree leaf parent sibling built x h
  | 0 => subtree_congr_on parent x 0 0 fun j _ hj =>
      hl j (lt_of_lt_of_le hj (by simpa using Nat.one_le_two_pow))
  | h + 1 => by
    by_cases hb : h + 1 ≤ built
    · simp only [prunedSubtree, hb, ↓reduceIte]
      exact subtree_congr_on parent x (h + 1) 0 fun j _ hj =>
        hl j (lt_of_lt_of_le hj (by simpa using Nat.pow_le_pow_right (by norm_num) hb))
    · simp only [prunedSubtree, hb, ↓reduceIte, prunedSubtree_congr parent sibling built x hl h]

/-- A leaf below the built height is in the built slice. -/
theorem live_toUInt32 (k : Seeds) (layer : Fin 3) (tree : UInt32) (j : ℕ)
    (hj : j < 2 ^ builtHeight k.mode layer) : Live k ⟨layer, tree, j.toUInt32⟩ := by
  have h16 : ∀ ℓ : Fin 3, height ℓ ≤ 16 := by decide
  have hlt : j < 2 ^ 32 := lt_of_lt_of_le hj
    (Nat.pow_le_pow_right (by norm_num) ((builtHeight_le k.mode layer).trans
      ((h16 layer).trans (by norm_num))))
  show (j.toUInt32).toNat < 2 ^ builtHeight k.mode layer
  simp only [Nat.toUInt32_eq, UInt32.toNat_ofNat']
  rwa [Nat.mod_eq_of_lt hlt]

/-! ## The roles of the trees -/

/-- **The roles of the trees.** `H'` under the seeds `k'` agrees with `H` under the seeds `k` on
the roles H and T and on the derived siblings, and the key modes are equal. -/
structure TreeRoles (H H' : Hashes m) (k k' : Seeds) : Prop where
  /-- The key modes are equal. -/
  mode : k'.mode = k.mode
  /-- H. -/
  roleH : ∀ (A : Address) (L R : Node), H'.H k'.S A L R = H.H k.S A L R
  /-- T. -/
  roleT : ∀ (A : Address) (X : Array Node), H'.T k'.S A X = H.T k.S A X
  /-- The derived siblings, each side with its SK.prf. -/
  sibling : ∀ A : Address, H'.sibling k'.skPrf k'.S A = H.sibling k.skPrf k.S A

namespace TreeRoles

variable {H H' : Hashes m} {k k' : Seeds}

/-- A hash family has its own roles. -/
protected theorem refl (H : Hashes m) (k : Seeds) : TreeRoles H H k k :=
  ⟨rfl, fun _ _ _ => rfl, fun _ _ => rfl, fun _ => rfl⟩

theorem treeParent_eq (h : TreeRoles H H' k k') (p : Position) :
    treeParent H' k'.S p = treeParent H k.S p := by
  funext j i L R
  simp only [treeParent, h.roleH]

theorem forsParent_eq (h : TreeRoles H H' k k') (p : Position) :
    forsParent H' k'.S p = forsParent H k.S p := by
  funext j i L R
  simp only [forsParent, h.roleH]

theorem derivedSibling_eq (h : TreeRoles H H' k k') (p : Position) :
    derivedSibling H' k'.S k'.skPrf p = derivedSibling H k.S k.skPrf p := by
  funext j
  simp only [derivedSibling, h.sibling]

end TreeRoles

namespace Cells

variable {H H' : Hashes m} {C C' : Cells m} {k k' : Seeds}

/-- **A tree over cells reads the chain ends of the leaves of its built slice.** -/
theorem xmssTree_congr_live (h : TreeRoles H H' k k') (p : Position)
    (hend : ∀ j, j < 2 ^ builtHeight k.mode p.layer → ∀ i : Fin 53,
      C'.chainValue { p with leaf := j.toUInt32 } i chainSteps =
        C.chainValue { p with leaf := j.toUInt32 } i chainSteps) :
    xmssTree H' C' k' p = xmssTree H C k p := by
  simp only [xmssTree, h.mode, h.treeParent_eq, h.derivedSibling_eq]
  refine prunedSubtree_congr _ _ _ _ (fun j hj => ?_) _
  simp only [otsLeaf, hend j hj, otsPublicKey, h.roleT]

/-- The root of a tree over cells reads the chain ends of the leaves of its built slice. -/
theorem xmssRoot_congr_live (h : TreeRoles H H' k k') (layer : Fin 3) (tree : UInt32)
    (hend : ∀ j, j < 2 ^ builtHeight k.mode layer → ∀ i : Fin 53,
      C'.chainValue { layer, tree, leaf := j.toUInt32 } i chainSteps =
        C.chainValue { layer, tree, leaf := j.toUInt32 } i chainSteps) :
    xmssRoot H' C' k' layer tree = xmssRoot H C k layer tree := by
  simp only [xmssRoot, xmssTree_congr_live h { layer, tree, leaf := 0 } hend]

/-- A FORS signature over cells reads the FORS leaves and the FORS secrets of its position. -/
theorem forsSign_congr_leaves (h : TreeRoles H H' k k') (p : Position)
    (hleaf : ∀ x, C'.forsLeaf p x = C.forsLeaf p x)
    (hsec : ∀ x, C'.forsSecret p x = C.forsSecret p x) (indices : Vector ℕ 18) :
    forsSign H' C' k' p indices = forsSign H C k p indices := by
  have hl : C'.forsLeaf p = C.forsLeaf p := funext hleaf
  simp only [forsSign, forsTree, hl, hsec, h.forsParent_eq, forsPublicKey, h.roleT]

end Cells

end BonsaiProof.Scheme
