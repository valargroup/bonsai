import Refinement.Tree
import Refinement.SignCore

/-!
# Authentication paths

The authentication paths of the specification node by node, and the functions of `src/common/sign.rs`
that read a path and a root from the levels of a tree.

- `subtree_snd` and `prunedSubtree_snd`: entry `j` of the path that `subtree` and
  `prunedSubtree` return is the sibling of the ancestor at height `j` of the selected leaf.
  `xmssTree_path` gives the path of the tree of a layer as `pathNode`.
- `concatNodes_eq_nodesBytes`: the encoding of a path is its nodes in order.
- `sibling_spec`: `sign::sibling` reads the entry of the path at a height from the levels that
  `SigningKey::tree` returns.
- `root_spec`: `sign::root` reads the node of the top level.
-/

namespace Refinement

open Aeneas Aeneas.Std Result ControlFlow
open Refinement.Bytes
open BonsaiSpec.Scheme BonsaiProof.Scheme BonsaiProof.Scheme.SpecLemmas BonsaiProof.Generic
open zpq_blake2_160

/-! ## The specification's paths -/

/-- The index at height `j` of the ancestor of leaf `x` in the subtree of height `h` at index
`i`: bit `h` of `x` moves into the index. -/
theorem ancestor_succ (x h i j : Nat) :
    (i * 2 ^ (h + 1) + x % 2 ^ (h + 1)) / 2 ^ j =
      ((2 * i + x / 2 ^ h % 2) * 2 ^ h + x % 2 ^ h) / 2 ^ j := by
  congr 1
  rw [Nat.mod_pow_succ, Nat.pow_succ]
  ring

/-- The index at height `j` of a node whose index at the leaves has `r < 2^j` after `a · 2^j`. -/
theorem mul_pow_add_div (a j r : Nat) (hr : r < 2 ^ j) : (a * 2 ^ j + r) / 2 ^ j = a := by
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hr,
    Nat.zero_add]

/-- Entry `j` of the path of `subtree` is the sibling of the ancestor at height `j` of the leaf
that `x` selects. -/
theorem subtree_snd (leaf : Nat → Id Node) (parent : Nat → Nat → Node → Node → Id Node)
    (x h i j : Nat) (hj : j < h) :
    (subtree leaf parent x h i).run.2[j] =
      MerkleExtraction.node (fun i => (leaf i).run) (fun h i L R => (parent h i L R).run) j
        ((i * 2 ^ h + x % 2 ^ h) / 2 ^ j ^^^ 1) := by
  induction h generalizing i with
  | zero => omega
  | succ h ih =>
    rw [subtree_succ]
    simp only [Id.run_bind, Id.run_pure]
    by_cases hbit : x / 2 ^ h % 2 = 0
    · simp only [hbit, ↓reduceIte]
      rw [Vector.getElem_push]
      by_cases hjh : j < h
      · simp only [hjh, ↓reduceDIte]
        rw [ih (2 * i) hjh, ancestor_succ x h i j, hbit]
        rfl
      · have hje : j = h := by omega
        subst hje
        simp only [Nat.lt_irrefl, ↓reduceDIte]
        rw [subtree_fst, ancestor_succ x j i j, hbit,
          mul_pow_add_div _ _ _ (Nat.mod_lt _ (Nat.two_pow_pos _))]
        show _ = MerkleExtraction.node _ _ j (2 * i ^^^ 1)
        rw [Nat.xor_one_of_even (even_two_mul i)]
    · have hbit1 : x / 2 ^ h % 2 = 1 := by omega
      simp only [hbit, ↓reduceIte]
      rw [Vector.getElem_push]
      by_cases hjh : j < h
      · simp only [hjh, ↓reduceDIte]
        rw [ih (2 * i + 1) hjh, ancestor_succ x h i j, hbit1]
      · have hje : j = h := by omega
        subst hje
        simp only [Nat.lt_irrefl, ↓reduceDIte]
        rw [subtree_fst, ancestor_succ x j i j, hbit1,
          mul_pow_add_div _ _ _ (Nat.mod_lt _ (Nat.two_pow_pos _)),
          Nat.xor_one_of_odd (odd_two_mul_add_one i)]
        rfl

/-- Entry `j` of the path of `prunedSubtree` for a built leaf `x`: below the built height the
sibling in the tree over the built leaves, and from the built height the derived sibling. -/
theorem prunedSubtree_snd (leaf : Nat → Id Node) (parent : Nat → Nat → Node → Node → Id Node)
    (sibling : Nat → Id Node) (built x h j : Nat) (hb : built ≤ h) (hx : x < 2 ^ built)
    (hj : j < h) :
    (prunedSubtree leaf parent sibling built x h).run.2[j] =
      if j < built then
        MerkleExtraction.node (fun i => (leaf i).run) (fun h i L R => (parent h i L R).run) j
          (x / 2 ^ j ^^^ 1)
      else (sibling j).run := by
  induction h, hb using Nat.le_induction with
  | base =>
    simp only [hj, ↓reduceIte]
    have e := subtree_snd leaf parent x built 0 j hj
    rw [Nat.zero_mul, Nat.zero_add, Nat.mod_eq_of_lt hx] at e
    rw [← e]
    congr 3
    exact prunedSubtree_of_le leaf parent sibling built x (Nat.le_refl _)
  | succ h hb ih =>
    have e : (prunedSubtree leaf parent sibling built x (h + 1)).run.2 =
        (prunedSubtree leaf parent sibling built x h).run.2.push (sibling h).run := by
      rw [prunedSubtree_succ leaf parent sibling built x hb]
      rfl
    have e' : (prunedSubtree leaf parent sibling built x (h + 1)).run.2[j] =
        ((prunedSubtree leaf parent sibling built x h).run.2.push (sibling h).run)[j] := by
      congr 1
    rw [e', Vector.getElem_push]
    by_cases hjh : j < h
    · simp only [hjh, ↓reduceDIte]
      exact ih hjh
    · have hje : j = h := by omega
      subst hje
      have : ¬ j < built := by omega
      simp [this]

/-- Node `j` of the authentication path of a built leaf `x` in the tree of `p`. -/
def pathNode (k : Seeds) (p : Position) (built x j : Nat) : Node :=
  if j < built then
    MerkleExtraction.node (fun i => Id.run (xmssLeaf Hashes.blake2 k p i))
      (fun h i L R => Id.run (treeParent Hashes.blake2 k.S p h i L R)) j (x / 2 ^ j ^^^ 1)
  else Id.run (derivedSibling Hashes.blake2 k.S k.skPrf p j)

/-- The authentication path of the specification's tree, node by node, for a built leaf. -/
theorem xmssTree_path (k : Seeds) (p : Position)
    (hx : p.leaf.toNat < 2 ^ builtHeight k.mode p.layer) (j : Nat) (hj : j < height p.layer) :
    (xmssTree Hashes.blake2 k p).run.2[j] =
      pathNode k p (builtHeight k.mode p.layer) p.leaf.toNat j := by
  rw [pathNode]
  exact prunedSubtree_snd _ _ _ _ _ _ _ (builtHeight_le _ _) hx hj

/-- Flipping the low bit keeps an index below an even bound. -/
theorem xor_one_lt (n m : Nat) (h : n < 2 * m) : n ^^^ 1 < 2 * m := by
  rcases Nat.even_or_odd n with he | ho
  · rw [Nat.xor_one_of_even he]
    obtain ⟨c, rfl⟩ := he
    omega
  · rw [Nat.xor_one_of_odd ho]
    omega

/-! ## Nodes in the signature buffer -/

/-- The bytes of the nodes `f 0, …, f (n - 1)`, in order. -/
def nodesBytes (f : Nat → Node) : Nat → Bytes
  | 0 => #[]
  | n + 1 => nodesBytes f n ++ (f n).toArray

/-- The concatenation of a vector of nodes is the bytes of its entries in order. -/
theorem concatNodes_eq_nodesBytes {n : Nat} (v : Vector Node n) (f : Nat → Node)
    (h : ∀ j (hj : j < n), v[j] = f j) : concatNodes v.toArray = nodesBytes f n := by
  induction n with
  | zero =>
    obtain ⟨a, ha⟩ := v
    have : a = #[] := Array.eq_empty_of_size_eq_zero ha
    subst this
    simp [concatNodes, nodesBytes]
  | succ n ih =>
    have hv : v = v.pop.push v[n] := by
      apply Vector.ext
      intro i hi
      rw [Vector.getElem_push]
      by_cases hin : i < n
      · simp [hin]
      · have : i = n := by omega
        subst this
        simp
    rw [hv, nodesBytes, ← ih v.pop (fun j hj => by simpa using h j (by omega)), ← h n (by omega)]
    simp [concatNodes]

/-- The bytes of a Rust node are the bytes of its node. -/
theorem ofList_node (a : Std.Array U8 20#usize) : ofList a.val = (node a).toArray := rfl

/-! ## `sibling` and `root` -/

/-- `sign::sibling` reads, from the levels of a tree, the sibling at height `height` on the path
of a built leaf. -/
theorem sibling_spec (k : Seeds) (p : Position) (built full : Nat)
    (levels : alloc.vec.Vec (alloc.vec.Vec (Std.Array U8 20#usize))) (height : Usize)
    (leaf : U32) (hlen : levels.val.length = full + 1) (hfull : full ≤ 16)
    (hlow : LowerLevels k p built full levels.val) (hx : leaf.val < 2 ^ built)
    (hh : height.val < full) :
    sign.sibling levels height leaf ⦃ a => node a = pathNode k p built leaf.val height.val ⦄ := by
  unfold sign.sibling
  have hll : levels.len.val = full + 1 := by simp [hlen]
  step as ⟨v, hv⟩
  step as ⟨i, hi⟩
  step as ⟨i1, hi1⟩
  step as ⟨i2, hi2⟩
  have hv' : v = levels.val[height.val]! := by
    rw [hv, getElem!_pos levels.val _ (by omega)]
  have hi2v : i2.val = leaf.val / 2 ^ height.val ^^^ 1 := by
    have h3 : i1.val < 2 ^ 32 := by scalar_tac
    have hsz : (2 : Nat) ^ 32 ≤ 2 ^ UScalarTy.Usize.numBits :=
      Nat.pow_le_pow_right (by decide) (by
        have := System.Platform.numBits_eq
        simp only [UScalarTy.Usize_numBits_eq]
        omega)
    rw [hi2, UScalar.cast_val_eq, Nat.mod_eq_of_lt (by omega), hi1, UScalar.val_xor, hi,
      Nat.shiftRight_eq_div_pow]
    rfl
  have hidx : i2.val < v.val.length ∧ node v.val[i2.val]! =
      pathNode k p built leaf.val height.val := by
    rw [hi2v, hv']
    by_cases hhb : height.val < built
    · obtain ⟨hl, hn⟩ := hlow.1 height.val hhb
      have hdiv : leaf.val / 2 ^ height.val < 2 ^ (built - height.val) := by
        apply Nat.div_lt_of_lt_mul
        rw [← Nat.pow_add]
        rwa [show height.val + (built - height.val) = built by omega]
      have hlt2 : leaf.val / 2 ^ height.val ^^^ 1 < 2 ^ (built - height.val) := by
        obtain ⟨m, hm⟩ : ∃ m, built - height.val = m + 1 := ⟨built - height.val - 1, by omega⟩
        rw [hm, Nat.pow_succ, Nat.mul_comm] at hdiv ⊢
        exact xor_one_lt _ _ hdiv
      refine ⟨by rw [hl]; exact hlt2, ?_⟩
      rw [hn _ hlt2, pathNode]
      simp only [hhb, ↓reduceIte]
    · obtain ⟨a, b, hab, ha, hbb⟩ := hlow.2 height.val (by omega) hh
      have hz : leaf.val / 2 ^ height.val = 0 :=
        Nat.div_eq_of_lt (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) (by omega)))
      rw [hz, hab, pathNode]
      simp only [hhb, ↓reduceIte]
      exact ⟨by simp, by rw [← hbb]; rfl⟩
  step as ⟨sibling, hsibling⟩
  rw [hsibling, ← hidx.2, getElem!_pos v.val _ hidx.1]

/-- `sign::root` reads the node of the top level. -/
theorem root_spec (levels : alloc.vec.Vec (alloc.vec.Vec (Std.Array U8 20#usize))) (full : Nat)
    (x : Std.Array U8 20#usize) (hlen : levels.val.length = full + 1)
    (htop : (levels.val[full]!).val = [x]) :
    sign.root levels ⦃ a => a = x ⦄ := by
  unfold sign.root
  have hll : levels.len.val = full + 1 := by simp [hlen]
  step as ⟨i1, hi1⟩
  step as ⟨v, hv⟩
  have hv' : v.val = [x] := by
    rw [hv, ← htop, getElem!_pos levels.val _ (by omega)]
    congr 2
    omega
  have hvl : v.val.length = 1 := by rw [hv']; rfl
  step as ⟨a, ha⟩
  rw [ha]
  simp [hv']

end Refinement
