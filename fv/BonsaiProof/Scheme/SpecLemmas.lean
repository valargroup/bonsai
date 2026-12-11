import BonsaiSpec.Scheme.Sign
import BonsaiProof.Generic.ChainComposition
import BonsaiProof.Generic.MerkleExtraction
import BonsaiProof.Generic.PrunedExtraction
import BonsaiProof.Scheme.Bits
import BonsaiProof.Scheme.Positions
import BonsaiProof.Scheme.Sizes
import BonsaiProof.Scheme.Codec
import Mathlib.Tactic.IntervalCases

/-!
# Lemmas about the building blocks of the specification

General-purpose facts about the definitions of `BonsaiSpec/Scheme`, with the hashes in the monad
`Id`: any deterministic hash family, no cryptographic assumption.

Source: spec sections 4 to 6; lemmas L2 and L3 of `fv/sphincs-roadmap.typ`, through
`BonsaiProof/Generic/`.

Every statement about a computation in `Id` is written with `Id.run`, so that both sides of an
equation have the plain result type.

Sections:

- counter search: `searchFrom` and `smallestCounter` return the least successful counter;
- unfolding equations in any monad: the first and the last step of `chain`, and one level of
  `subtree` and `prunedSubtree`, as equations between computations;
- Merkle trees: `subtree` computes `MerkleExtraction.node`, `rootFromPath` is
  `MerkleExtraction.fold` and `prunedSubtree` computes `PrunedExtraction.spine` (`subtree_fst`,
  `rootFromPath_run`, `prunedSubtree_fst`), and the path that each returns folds to its node;
- chains: `chain` is `ChainComposition.chain` (`chain_run`), with composition (L2) through it;
- signer components: `xmssTree`, `otsSign`, `xmssSign`, `forsSign`, `findRandomizer`,
  `signMessageWithContext`, `signDetail` and `sign`;
- verifier components: the parts of `verifySignature`.

The facts about bits and digits are in `BonsaiProof/Scheme/Bits.lean`, and those about positions,
the path of positions `pathPos` and live positions in `BonsaiProof/Scheme/Positions.lean`. The codec
of signatures and public keys and the message with its context (`Signature.decode_encode`,
`messageWithContext_inj`, `verify_eq_true_iff`) are in `BonsaiProof/Scheme/Codec.lean`, in this
namespace. This file imports the three, so a user of the lemmas about the specification imports
this file.
-/

namespace BonsaiProof.Scheme.SpecLemmas

open BonsaiSpec.Scheme BonsaiProof.Generic

/-! ## Counter search -/

section Search

variable {α : Type} (attempt : UInt32 → Id (Option α))

/-- With no fuel the search fails. -/
theorem searchFrom_zero (c : UInt32) : (searchFrom attempt 0 c).run = none := rfl

/-- One step of the search: the result at `c` if `attempt c` gives one, and otherwise the search
from `c + 1` with one counter fewer. -/
theorem searchFrom_succ (fuel : Nat) (c : UInt32) :
    (searchFrom attempt (fuel + 1) c).run =
      match (attempt c).run with
      | some result => some (c, result)
      | none => (searchFrom attempt fuel (c + 1)).run := rfl

/-- Counter arithmetic: `c + (j + 1) = (c + 1) + j`. -/
theorem add_ofNat_succ (c : UInt32) (j : Nat) :
    c + UInt32.ofNat (j + 1) = c + 1 + UInt32.ofNat j := by
  rw [UInt32.ofNat_add, UInt32.add_assoc, UInt32.add_comm (UInt32.ofNat j)]
  rfl

private theorem add_ofNat_zero (c : UInt32) : c + UInt32.ofNat 0 = c := by simp

/-- `searchFrom` returns `none` exactly when none of the `fuel` counters from `c` succeeds. -/
theorem searchFrom_eq_none (fuel : Nat) (c : UInt32) :
    (searchFrom attempt fuel c).run = none ↔
      ∀ j < fuel, (attempt (c + UInt32.ofNat j)).run = none := by
  induction fuel generalizing c with
  | zero => simp [searchFrom_zero]
  | succ fuel ih =>
    rw [searchFrom_succ]
    cases hc : (attempt c).run with
    | some r =>
      simp only [reduceCtorEq, false_iff]
      intro h
      have := h 0 (Nat.succ_pos _)
      rw [add_ofNat_zero, hc] at this
      cases this
    | none =>
      simp only
      rw [ih]
      constructor
      · intro h j hj
        cases j with
        | zero => rw [add_ofNat_zero]; exact hc
        | succ j => rw [add_ofNat_succ]; exact h j (Nat.lt_of_succ_lt_succ hj)
      · intro h j hj
        rw [← add_ofNat_succ]
        exact h (j + 1) (Nat.succ_lt_succ hj)

/-- `searchFrom` returns the first counter from `c` that succeeds, with its result: the counter
`c + j` for the least `j < fuel` at which `attempt` gives a result. -/
theorem searchFrom_eq_some (fuel : Nat) (c c' : UInt32) (r : α) :
    (searchFrom attempt fuel c).run = some (c', r) ↔
      ∃ j < fuel, c' = c + UInt32.ofNat j ∧ (attempt c').run = some r ∧
        ∀ i < j, (attempt (c + UInt32.ofNat i)).run = none := by
  induction fuel generalizing c with
  | zero => simp [searchFrom_zero]
  | succ fuel ih =>
    rw [searchFrom_succ]
    cases hc : (attempt c).run with
    | some r' =>
      simp only [Option.some.injEq, Prod.mk.injEq]
      constructor
      · rintro ⟨rfl, rfl⟩
        exact ⟨0, Nat.succ_pos _, (add_ofNat_zero c).symm, hc, by simp⟩
      · rintro ⟨j, -, rfl, hr, hlt⟩
        cases j with
        | zero =>
          rw [add_ofNat_zero] at hr ⊢
          rw [hc] at hr
          exact ⟨rfl, Option.some.inj hr⟩
        | succ j =>
          have := hlt 0 (Nat.succ_pos _)
          rw [add_ofNat_zero, hc] at this
          cases this
    | none =>
      simp only
      rw [ih]
      constructor
      · rintro ⟨j, hj, rfl, hr, hlt⟩
        refine ⟨j + 1, Nat.succ_lt_succ hj, (add_ofNat_succ c j).symm, hr, ?_⟩
        intro i hi
        cases i with
        | zero => rw [add_ofNat_zero]; exact hc
        | succ i => rw [add_ofNat_succ]; exact hlt i (Nat.lt_of_succ_lt_succ hi)
      · rintro ⟨j, hj, rfl, hr, hlt⟩
        cases j with
        | zero =>
          rw [add_ofNat_zero, hc] at hr
          cases hr
        | succ j =>
          refine ⟨j, Nat.lt_of_succ_lt_succ hj, add_ofNat_succ c j, hr, ?_⟩
          intro i hi
          rw [← add_ofNat_succ]
          exact hlt (i + 1) (Nat.succ_lt_succ hi)

private theorem zero_add_ofNat_toNat (c : UInt32) : 0 + UInt32.ofNat c.toNat = c := by simp

/-- `smallestCounter` is exhausted exactly when no counter succeeds. -/
theorem smallestCounter_eq_none :
    (smallestCounter attempt).run = none ↔ ∀ c : UInt32, (attempt c).run = none := by
  unfold smallestCounter
  rw [searchFrom_eq_none]
  constructor
  · intro h c
    have := h c.toNat c.toNat_lt
    rwa [zero_add_ofNat_toNat] at this
  · intro h j _
    exact h _

/-- `smallestCounter` returns the least counter at which `attempt` gives a result, with that
result. -/
theorem smallestCounter_eq_some (c : UInt32) (r : α) :
    (smallestCounter attempt).run = some (c, r) ↔
      (attempt c).run = some r ∧ ∀ c' < c, (attempt c').run = none := by
  unfold smallestCounter
  rw [searchFrom_eq_some]
  constructor
  · rintro ⟨j, hj, rfl, hr, hlt⟩
    refine ⟨hr, ?_⟩
    intro c' hc'
    have hlt' : c'.toNat < j := by
      have := UInt32.lt_iff_toNat_lt.mp hc'
      simpa [Nat.mod_eq_of_lt hj] using this
    have := hlt c'.toNat hlt'
    rwa [zero_add_ofNat_toNat] at this
  · rintro ⟨hr, hlt⟩
    refine ⟨c.toNat, c.toNat_lt, (zero_add_ofNat_toNat c).symm, hr, ?_⟩
    intro i hi
    apply hlt
    rw [UInt32.lt_iff_toNat_lt]
    have : i % 4294967296 = i := Nat.mod_eq_of_lt (Nat.lt_trans hi c.toNat_lt)
    simpa [this] using hi

end Search

/-! ## Unfolding equations in any monad -/

section Unfold

variable {m : Type → Type} [Monad m]

/-- A chain with at least one step is its first step followed by the rest. -/
theorem chain_succ_left (H : Hashes m) (S : Node) (p : Position) (i : Nat) (X : Node) {a b : Nat}
    (h : a < b) :
    chain H S p i X a b = H.F S (p.chainStep i a) X >>= fun v => chain H S p i v (a + 1) b := by
  simp only [chain]
  rw [show b - a = (b - (a + 1)) + 1 by omega, List.range'_succ, List.foldlM_cons]

/-- A chain to a later step is the chain to the step before, followed by its last step. -/
theorem chain_succ_right [LawfulMonad m] (H : Hashes m) (S : Node) (p : Position) (i : Nat)
    (X : Node) {a b : Nat} (hab : a ≤ b) :
    chain H S p i X a (b + 1) = chain H S p i X a b >>= fun v => H.F S (p.chainStep i b) v := by
  have h1 : b + 1 - a = (b - a) + 1 := by omega
  have h2 : a + (b - a) = b := by omega
  simp [chain, h1, List.range'_concat, h2, List.foldlM_append]

/-- A chain with no steps returns its start value. -/
theorem chain_eq_pure (H : Hashes m) (S : Node) (p : Position) (i : Nat) (X : Node) {a b : Nat}
    (hba : b ≤ a) : chain H S p i X a b = pure X := by
  simp [chain, Nat.sub_eq_zero_of_le hba]

/-- `subtree` above the leaves: the two subtrees, then the parent. The path is the path of the
child selected by bit `h` of `x`, extended by the other child. -/
theorem subtree_succ (leaf : Nat → m Node) (parent : Nat → Nat → Node → Node → m Node)
    (x h i : Nat) :
    subtree leaf parent x (h + 1) i =
      subtree leaf parent x h (2 * i) >>= fun l =>
      subtree leaf parent x h (2 * i + 1) >>= fun r =>
      parent (h + 1) i l.1 r.1 >>= fun node =>
      pure (node, if x / 2 ^ h % 2 = 0 then l.2.push r.1 else r.2.push l.1) := rfl

/-- `prunedSubtree` up to the built height is `subtree` at index 0. -/
theorem prunedSubtree_of_le (leaf : Nat → m Node) (parent : Nat → Nat → Node → Node → m Node)
    (sibling : Nat → m Node) (built x : Nat) {h : Nat} (hle : h ≤ built) :
    prunedSubtree leaf parent sibling built x h = subtree leaf parent x h 0 := by
  cases h with
  | zero => rfl
  | succ h =>
    rw [prunedSubtree]
    split
    · rfl
    · contradiction

/-- `prunedSubtree` above the built height: the leftmost node below, the sibling, then the
parent. The sibling ends the path. -/
theorem prunedSubtree_succ (leaf : Nat → m Node) (parent : Nat → Nat → Node → Node → m Node)
    (sibling : Nat → m Node) (built x : Nat) {h : Nat} (hle : built ≤ h) :
    prunedSubtree leaf parent sibling built x (h + 1) =
      prunedSubtree leaf parent sibling built x h >>= fun l =>
      sibling h >>= fun r =>
      parent (h + 1) 0 l.1 r >>= fun node => pure (node, l.2.push r) := by
  rw [prunedSubtree]
  split
  · omega
  · rfl

end Unfold

/-! ## Merkle trees -/

section Merkle

variable (leaf : Nat → Id Node) (parent : Nat → Nat → Node → Node → Id Node)

/-- At height 0, `subtree` returns the leaf and the empty path. -/
theorem subtree_zero (x i : Nat) : (subtree leaf parent x 0 i).run = ((leaf i).run, #v[]) := rfl

/-- The node that `subtree` returns is the node of the full tree of L3 at height `h` and index
`i`. It does not depend on the selected leaf `x`. -/
theorem subtree_fst (x h i : Nat) :
    (subtree leaf parent x h i).run.1 =
      MerkleExtraction.node (fun i => (leaf i).run) (fun h i L R => (parent h i L R).run) h i := by
  induction h generalizing i with
  | zero => rfl
  | succ h ih =>
    simp only [subtree, MerkleExtraction.node, ← ih]
    rfl

/-- The node that `subtree` returns does not depend on the selected leaf. -/
theorem subtree_fst_congr (x y h i : Nat) :
    (subtree leaf parent x h i).run.1 = (subtree leaf parent y h i).run.1 := by
  rw [subtree_fst, subtree_fst]

/-- Folding the empty path returns the node. -/
theorem rootFromPath_nil (height index : Nat) (node : Node) :
    (rootFromPath parent height index node []).run = node := rfl

/-- One step of `rootFromPath`: the low bit of the index orders the node and its sibling. -/
theorem rootFromPath_cons (height index : Nat) (node sibling : Node) (rest : List Node) :
    (rootFromPath parent height index node (sibling :: rest)).run =
      (rootFromPath parent (height + 1) (index / 2)
        (if index % 2 = 0 then (parent (height + 1) (index / 2) node sibling).run
          else (parent (height + 1) (index / 2) sibling node).run) rest).run := by
  by_cases h : index % 2 = 0 <;> simp [rootFromPath, h]

/-- `rootFromPath` is the fold of MerkleExtraction. -/
theorem rootFromPath_run (height index : Nat) (node : Node) (path : List Node) :
    (rootFromPath parent height index node path).run =
      MerkleExtraction.fold (fun h i L R => (parent h i L R).run) height index node path := by
  induction path generalizing height index node with
  | nil => rfl
  | cons s rest ih =>
    simp only [rootFromPath, MerkleExtraction.fold_cons, MerkleExtraction.children]
    split <;> exact ih _ _ _

/-- Folding a path in two parts. -/
theorem rootFromPath_append (height index : Nat) (node : Node) (l₁ l₂ : List Node) :
    (rootFromPath parent height index node (l₁ ++ l₂)).run =
      (rootFromPath parent (height + l₁.length) (index / 2 ^ l₁.length)
        (rootFromPath parent height index node l₁).run l₂).run := by
  simp only [rootFromPath_run, MerkleExtraction.fold_append]

/-- The authentication path that `subtree` returns for the leaf selected by `x` folds to the node
that it returns. The leaf has index `2^h · i + x mod 2^h`. -/
theorem rootFromPath_subtree (x h i : Nat) :
    (rootFromPath parent 0 (2 ^ h * i + x % 2 ^ h) (leaf (2 ^ h * i + x % 2 ^ h)).run
      (subtree leaf parent x h i).run.2.toList).run =
      MerkleExtraction.node (fun i => (leaf i).run) (fun h i L R => (parent h i L R).run) h i := by
  induction h generalizing i with
  | zero => simp [subtree_zero, rootFromPath_nil, Nat.mod_one]
  | succ h ih =>
    have hpos : 0 < 2 ^ h := Nat.two_pow_pos h
    have hmod : x % 2 ^ (h + 1) = x % 2 ^ h + 2 ^ h * (x / 2 ^ h % 2) := Nat.mod_pow_succ
    have hlt : x % 2 ^ h < 2 ^ h := Nat.mod_lt _ hpos
    rw [subtree_succ, MerkleExtraction.node_succ]
    by_cases hb : x / 2 ^ h % 2 = 0
    · have hidx : 2 ^ (h + 1) * i + x % 2 ^ (h + 1) = 2 ^ h * (2 * i) + x % 2 ^ h := by
        rw [hmod, hb, Nat.pow_succ, Nat.mul_assoc]; simp
      have hdiv : (2 ^ h * (2 * i) + x % 2 ^ h) / 2 ^ h = 2 * i := by
        rw [Nat.mul_add_div hpos, Nat.div_eq_of_lt hlt, Nat.add_zero]
      simp only [Id.run_bind, Id.run_pure, hb, ite_true, Vector.toList_push, hidx]
      rw [rootFromPath_append, ih, Vector.length_toList, hdiv, rootFromPath_cons, rootFromPath_nil,
        subtree_fst]
      simp
    · have hb1 : x / 2 ^ h % 2 = 1 := by omega
      have hidx : 2 ^ (h + 1) * i + x % 2 ^ (h + 1) = 2 ^ h * (2 * i + 1) + x % 2 ^ h := by
        rw [hmod, hb1, Nat.pow_succ, Nat.mul_assoc, Nat.mul_add, Nat.mul_one]; omega
      have hdiv : (2 ^ h * (2 * i + 1) + x % 2 ^ h) / 2 ^ h = 2 * i + 1 := by
        rw [Nat.mul_add_div hpos, Nat.div_eq_of_lt hlt, Nat.add_zero]
      simp only [Id.run_bind, Id.run_pure, hb, ite_false, Vector.toList_push, hidx]
      rw [rootFromPath_append, ih, Vector.length_toList, hdiv, rootFromPath_cons, rootFromPath_nil,
        subtree_fst]
      have h2 : (2 * i + 1) % 2 = 1 := by omega
      have h3 : (2 * i + 1) / 2 = i := by omega
      simp [h2, h3]

variable (sibling : Nat → Id Node) (built : Nat)

/-- At height 0, `prunedSubtree` is `subtree` at index 0. -/
theorem prunedSubtree_zero (x : Nat) :
    (prunedSubtree leaf parent sibling built x 0).run = (subtree leaf parent x 0 0).run := rfl

/-- The node that `prunedSubtree` returns is the leftmost node of the pruned tree of L3P: the
node of the full tree up to the built height, and above it the parent of the leftmost node below
and the sibling. It does not depend on the selected leaf `x`. -/
theorem prunedSubtree_fst (x h : Nat) :
    (prunedSubtree leaf parent sibling built x h).run.1 =
      PrunedExtraction.spine (fun i => (leaf i).run) (fun h i L R => (parent h i L R).run)
        (fun h => (sibling h).run) built h := by
  induction h with
  | zero => rfl
  | succ h ih =>
    simp only [prunedSubtree, PrunedExtraction.spine]
    split
    · exact subtree_fst leaf parent x (h + 1) 0
    · simp only [← ih]
      rfl

/-- The node that `prunedSubtree` returns does not depend on the selected leaf. -/
theorem prunedSubtree_fst_congr (x y h : Nat) :
    (prunedSubtree leaf parent sibling built x h).run.1 =
      (prunedSubtree leaf parent sibling built y h).run.1 := by
  rw [prunedSubtree_fst, prunedSubtree_fst]

/-- The authentication path that `prunedSubtree` returns for a built leaf `x` folds to the node
that it returns. A leaf is built when `x < 2^built`. -/
theorem rootFromPath_prunedSubtree (x h : Nat) (hx : x < 2 ^ h) (hbuilt : x < 2 ^ built) :
    (rootFromPath parent 0 x (leaf x).run
      (prunedSubtree leaf parent sibling built x h).run.2.toList).run =
      PrunedExtraction.spine (fun i => (leaf i).run) (fun h i L R => (parent h i L R).run)
        (fun h => (sibling h).run) built h := by
  induction h with
  | zero =>
    have hx0 : x = 0 := by simpa using hx
    subst hx0
    rfl
  | succ h ih =>
    by_cases hb : h + 1 ≤ built
    · rw [prunedSubtree_of_le _ _ _ _ _ hb, PrunedExtraction.spine_of_le _ _ _ _ hb]
      have := rootFromPath_subtree leaf parent x (h + 1) 0
      rwa [Nat.mul_zero, Nat.zero_add, Nat.mod_eq_of_lt hx] at this
    · have hge : built ≤ h := by omega
      have hxh : x < 2 ^ h := Nat.lt_of_lt_of_le hbuilt (Nat.pow_le_pow_right (by decide) hge)
      rw [prunedSubtree_succ _ _ _ _ _ hge, PrunedExtraction.spine_succ_of_le _ _ _ _ hge]
      simp only [Id.run_bind, Id.run_pure, Vector.toList_push]
      rw [rootFromPath_append, ih hxh, Vector.length_toList, Nat.div_eq_of_lt hxh,
        rootFromPath_cons, rootFromPath_nil]
      simp

end Merkle

/-! ## Chains -/

section Chain

variable (H : Hashes Id) (S : Node) (p : Position) (index : Nat)

/-- `chain` is the chain of L2 whose step `s` is F at the address of step `s`. -/
theorem chain_run (X : Node) (a b : Nat) :
    (chain H S p index X a b).run =
      ChainComposition.chain (fun s value => (H.F S (p.chainStep index s) value).run) X a b := by
  simp [chain, ChainComposition.chain, List.idRun_foldlM]

/-- A chain from a step to an earlier or equal step is the identity. -/
theorem chain_of_le (X : Node) {start stop : Nat} (h : stop ≤ start) :
    (chain H S p index X start stop).run = X := by
  rw [chain_run, ChainComposition.chain_of_le _ _ h]

/-- L2, chain composition: advancing from step `a` to step `b` and then from `b` to `c` is
advancing from `a` to `c`. -/
theorem chain_chain (X : Node) {a b c : Nat} (hab : a ≤ b) (hbc : b ≤ c) :
    (chain H S p index (chain H S p index X a b).run b c).run =
      (chain H S p index X a c).run := by
  rw [chain_run, chain_run, chain_run, ChainComposition.chain_chain _ _ hab hbc]

/-- One more chain step: step `stop` applies F with type 0 and words (leaf, index, stop). -/
theorem chain_succ (X : Node) {start stop : Nat} (h : start ≤ stop) :
    (chain H S p index X start (stop + 1)).run =
      (H.F S (p.chainStep index stop) (chain H S p index X start stop).run).run := by
  rw [chain_run, chain_run, ChainComposition.chain_succ _ _ h]

end Chain

/-! ## Signer components -/

section Signer

variable (H : Hashes Id)

/-! ### One-time keys and trees -/

/-- The one-time public key at `p` is T of the 53 chain ends. -/
theorem otsLeaf_run (k : Seeds) (p : Position) :
    (otsLeaf H k p).run =
      (otsPublicKey H k.S p
        (Vector.ofFn fun i : Fin 53 => (otsChainValue H k p i chainSteps).run)).run := by
  unfold otsLeaf
  rw [Id.run_bind, Vector.idRun_ofFnM]

/-- The value at step `step` of a chain of a one-time key is its secret advanced from step 0. -/
theorem otsChainValue_run (k : Seeds) (p : Position) (index step : Nat) :
    (otsChainValue H k p index step).run =
      (chain H k.S p index (otsSecret H k p index).run 0 step).run := rfl

/-- The leaf of the tree of `p` with index `i` is the one-time public key at that leaf. -/
def xmssLeaf (k : Seeds) (p : Position) (i : Nat) : Id Node :=
  otsLeaf H k { p with leaf := i.toUInt32 }

/-- `xmssTree` is `prunedSubtree` with the one-time public keys as leaves, H at type 2 as parent
and the derived siblings above the built height. -/
theorem xmssTree_run (k : Seeds) (p : Position) :
    (xmssTree H k p).run =
      (prunedSubtree (xmssLeaf H k p) (treeParent H k.S p) (derivedSibling H k.S k.skPrf p)
        (builtHeight k.mode p.layer) p.leaf.toNat (height p.layer)).run := rfl

/-- The root of the tree of `p`, as a pure node: it depends on the layer and the tree of `p`
only. -/
theorem xmssTree_fst (k : Seeds) (p : Position) :
    (xmssTree H k p).run.1 = (xmssRoot H k p.layer p.tree).run :=
  prunedSubtree_fst_congr _ _ _ _ _ _ _

/-- `xmssRoot` is the root that `xmssTree` returns for leaf 0. -/
theorem xmssRoot_run (k : Seeds) (layer : Fin 3) (tree : UInt32) :
    (xmssRoot H k layer tree).run = (xmssTree H k { layer, tree, leaf := 0 }).run.1 := rfl

/-- The authentication path that `xmssTree` returns for a built leaf folds, from the one-time
public key at `p`, to the root that it returns. -/
theorem rootFromPath_xmssTree (k : Seeds) (p : Position) (hleaf : p.leaf.toNat < 2 ^ height p.layer)
    (hbuilt : p.leaf.toNat < 2 ^ builtHeight k.mode p.layer) :
    (rootFromPath (treeParent H k.S p) 0 p.leaf.toNat (otsLeaf H k p).run
      (xmssTree H k p).run.2.toList).run = (xmssTree H k p).run.1 := by
  have h := rootFromPath_prunedSubtree (xmssLeaf H k p) (treeParent H k.S p)
    (derivedSibling H k.S k.skPrf p) (builtHeight k.mode p.layer) p.leaf.toNat (height p.layer)
    hleaf hbuilt
  have hl : (xmssLeaf H k p p.leaf.toNat).run = (otsLeaf H k p).run := by
    simp [xmssLeaf]
  rw [hl] at h
  rw [xmssTree_run, prunedSubtree_fst]
  exact h

/-! ### One-time signatures -/

/-- An attempt gives the digits of the digit hash if the digit hash qualifies. -/
theorem otsAttempt_run (S : Node) (p : Position) (V : Node) (c : UInt32) :
    (otsAttempt H S p V c).run =
      if qualifies (digitHash H S p V c).run then some (digits (digitHash H S p V c).run)
      else none := rfl

/-- `otsSign` returns the counter of `otsCounter` and each chain secret advanced by its digit. -/
theorem otsSign_eq_some (k : Seeds) (p : Position) (V : Node) (c : UInt32)
    (values : Vector Node 53) :
    (otsSign H k p V).run = some (c, values) ↔
      ∃ ds : Vector Nat 53, (otsCounter H k.S p V).run = some (c, ds) ∧
        values = Vector.ofFn fun i : Fin 53 => (otsChainValue H k p i ds[i]).run := by
  unfold otsSign
  rw [Id.run_bind]
  cases hc : (otsCounter H k.S p V).run with
  | none => simp
  | some r =>
    obtain ⟨c', ds⟩ := r
    simp only [Id.run_bind, Id.run_pure, Vector.idRun_ofFnM, Option.some.injEq, Prod.mk.injEq]
    constructor
    · rintro ⟨rfl, rfl⟩
      exact ⟨ds, ⟨rfl, rfl⟩, rfl⟩
    · rintro ⟨ds', ⟨rfl, rfl⟩, rfl⟩
      exact ⟨rfl, rfl⟩

/-- `otsSign` is exhausted exactly when `otsCounter` is. -/
theorem otsSign_eq_none (k : Seeds) (p : Position) (V : Node) :
    (otsSign H k p V).run = none ↔ (otsCounter H k.S p V).run = none := by
  unfold otsSign
  rw [Id.run_bind]
  cases hc : (otsCounter H k.S p V).run with
  | none => simp
  | some r =>
    obtain ⟨c', ds⟩ := r
    simp

/-- `xmssSign` returns the one-time signature of `otsSign` with the path and the root of
`xmssTree`. -/
theorem xmssSign_eq_some (k : Seeds) (p : Position) (V : Node) (sig : XmssSig (height p.layer))
    (root : Node) :
    (xmssSign H k p V).run = some (sig, root) ↔
      (otsSign H k p V).run = some (sig.counter, sig.chains) ∧
        sig.path = (xmssTree H k p).run.2 ∧ root = (xmssTree H k p).run.1 := by
  unfold xmssSign
  rw [Id.run_bind]
  cases hc : (otsSign H k p V).run with
  | none => simp
  | some r =>
    obtain ⟨c, values⟩ := r
    obtain ⟨c', values', path'⟩ := sig
    simp only [Id.run_bind, Id.run_pure, Option.some.injEq, Prod.mk.injEq, XmssSig.mk.injEq]
    constructor
    · rintro ⟨⟨rfl, rfl, rfl⟩, rfl⟩
      exact ⟨⟨rfl, rfl⟩, rfl, rfl⟩
    · rintro ⟨⟨rfl, rfl⟩, rfl, rfl⟩
      exact ⟨⟨rfl, rfl, rfl⟩, rfl⟩

/-! ### FORS -/

/-- The leaf with absolute index `x` of the FORS instance at `p`: F of its secret. -/
def forsLeafNode (k : Seeds) (p : Position) (x : Nat) : Id Node :=
  forsLeaf H k.S p x (forsSecret H k p x).run

/-- `forsTree` is `subtree` of height 10 at index `t`, with the FORS leaves and H at type 3. -/
theorem forsTree_run (k : Seeds) (p : Position) (t index : Nat) :
    (forsTree H k p t index).run =
      (subtree (forsLeafNode H k p) (forsParent H k.S p) index forsHeight t).run := rfl

/-- The root of a FORS tree does not depend on the opened leaf. -/
theorem forsTree_fst_congr (k : Seeds) (p : Position) (t index index' : Nat) :
    (forsTree H k p t index).run.1 = (forsTree H k p t index').run.1 :=
  subtree_fst_congr _ _ _ _ _ _

/-- `forsSign` returns T of the eighteen roots, and for each tree `t` the secret at absolute index
`1024·t + indices[t]` with its ten siblings. -/
theorem forsSign_run (k : Seeds) (p : Position) (indices : Vector Nat 18) :
    (forsSign H k p indices).run =
      ((forsPublicKey H k.S p
          (Vector.ofFn fun t : Fin 18 => (forsTree H k p t indices[t]).run.1)).run,
        Vector.ofFn fun t : Fin 18 =>
          ({ secret := (forsSecret H k p (2 ^ forsHeight * t + indices[t])).run
             path := (forsTree H k p t indices[t]).run.2 } : ForsProof)) := by
  unfold forsSign
  generalize forsTree H k p = tree
  rw [Id.run_bind, Vector.idRun_ofFnM]
  simp only [Id.run_bind, Id.run_pure, Vector.map_ofFn]
  rfl

/-- The FORS public key that `forsSign` returns is T of the eighteen roots. -/
theorem forsSign_fst (k : Seeds) (p : Position) (indices : Vector Nat 18) :
    (forsSign H k p indices).run.1 =
      (forsPublicKey H k.S p
        (Vector.ofFn fun t : Fin 18 => (forsTree H k p t indices[t]).run.1)).run := by
  rw [forsSign_run]

/-- Proof `t` of `forsSign`: the secret at absolute index `1024·t + indices[t]` and its ten
siblings. -/
theorem forsSign_snd_getElem (k : Seeds) (p : Position) (indices : Vector Nat 18) (t : Nat)
    (ht : t < 18) :
    (forsSign H k p indices).run.2[t] =
      { secret := (forsSecret H k p (2 ^ forsHeight * t + indices[t])).run
        path := (forsTree H k p t indices[t]).run.2 } := by
  rw [forsSign_run, Vector.getElem_ofFn]
  rfl

/-- The FORS public key that `forsSign` returns does not depend on the opened indices. -/
theorem forsSign_fst_congr (k : Seeds) (p : Position) (indices indices' : Vector Nat 18) :
    (forsSign H k p indices).run.1 = (forsSign H k p indices').run.1 := by
  rw [forsSign_fst, forsSign_fst]
  have h : (Vector.ofFn fun t : Fin 18 => (forsTree H k p t indices[t]).run.1) =
      Vector.ofFn fun t : Fin 18 => (forsTree H k p t indices'[t]).run.1 := by
    apply Vector.ext
    intro t ht
    rw [Vector.getElem_ofFn, Vector.getElem_ofFn]
    exact forsTree_fst_congr H k p t _ _
  rw [h]

/-! ### The randomizer -/

/-- The accepted randomizer is the candidate of its counter, its digest is the message digest
under it, and the key accepts the position of the digest. -/
theorem findRandomizer_eq_some (sk : SecretKey) (M' : Bytes) (c : UInt32) (R : Node)
    (D : Vector UInt8 64) (h : (findRandomizer H sk M').run = some (c, R, D)) :
    R = (H.randomizer sk.skPrf sk.S M' c).run ∧ D = (messageDigest H R sk.publicKey M').run ∧
      acceptsPosition sk.mode (positionJ D) = true := by
  have h1 := ((smallestCounter_eq_some _ c (R, D)).mp h).1
  unfold randomizerCandidate at h1
  simp only [Id.run_bind, Id.run_pure] at h1
  split at h1
  · rename_i hacc
    simp only [Option.some.injEq, Prod.mk.injEq] at h1
    obtain ⟨rfl, rfl⟩ := h1
    exact ⟨rfl, rfl, hacc⟩
  · cases h1

/-! ### Signing -/

/-- The components of an honest signature of the message with its context `M'`: the accepted
randomizer and its digest `D`, the FORS signature at the position of `D`, and one XMSS signature
per layer along the path of positions, each signing the root that the layer below returned. -/
theorem signMessageWithContext_eq_some (sk : SecretKey) (M' : Bytes) (d : SignDetail)
    (h : (signMessageWithContext H sk M').run = some d) :
    ∃ D : Vector UInt8 64,
      (findRandomizer H sk M').run = some (d.randomizerCounter, d.signature.R, D) ∧
      d.J = positionJ D ∧ d.forsIndices = forsIndices D ∧
      (forsSign H sk.toSeeds (pathPos d.J 0) d.forsIndices).run =
        (d.forsPublicKey, d.signature.fors) ∧
      (xmssSign H sk.toSeeds (pathPos d.J 0) d.forsPublicKey).run =
        some (d.signature.layer0, d.layerRoots[0]) ∧
      (xmssSign H sk.toSeeds (pathPos d.J 1) d.layerRoots[0]).run =
        some (d.signature.layer1, d.layerRoots[1]) ∧
      (xmssSign H sk.toSeeds (pathPos d.J 2) d.layerRoots[1]).run =
        some (d.signature.layer2, d.layerRoots[2]) := by
  unfold signMessageWithContext at h
  simp only [bind, pure, Id.run] at h
  split at h
  · rename_i rc R D hfr
    split at h
    rename_i V0 fors hfs
    split at h
    · rename_i layer0 V1 h0
      split at h
      · rename_i layer1 V2 h1
        split at h
        · rename_i layer2 V3 h2
          cases h
          exact ⟨D, hfr, rfl, rfl, hfs, h0, h1, h2⟩
        · cases h
      · cases h
    · cases h
  · cases h

/-- The converse of `signMessageWithContext_eq_some`: the components determine the result of
`signMessageWithContext`. -/
theorem signMessageWithContext_of_components (sk : SecretKey) (M' : Bytes) (d : SignDetail)
    (D : Vector UInt8 64)
    (hfr : (findRandomizer H sk M').run = some (d.randomizerCounter, d.signature.R, D))
    (hJ : d.J = positionJ D) (hfi : d.forsIndices = forsIndices D)
    (hfs : (forsSign H sk.toSeeds (pathPos d.J 0) d.forsIndices).run =
      (d.forsPublicKey, d.signature.fors))
    (h0 : (xmssSign H sk.toSeeds (pathPos d.J 0) d.forsPublicKey).run =
      some (d.signature.layer0, d.layerRoots[0]))
    (h1 : (xmssSign H sk.toSeeds (pathPos d.J 1) d.layerRoots[0]).run =
      some (d.signature.layer1, d.layerRoots[1]))
    (h2 : (xmssSign H sk.toSeeds (pathPos d.J 2) d.layerRoots[1]).run =
      some (d.signature.layer2, d.layerRoots[2])) :
    (signMessageWithContext H sk M').run = some d := by
  obtain ⟨rc, fi, J, fpk, roots, ⟨R, fors, l0, l1, l2⟩⟩ := d
  dsimp only at hfr hJ hfi hfs h0 h1 h2
  subst hJ hfi
  have hfr' : findRandomizer H sk M' = some (rc, R, D) := hfr
  have hfs' : forsSign H sk.toSeeds (position 0 (positionJ D)) (forsIndices D) = (fpk, fors) := hfs
  have h0' : xmssSign H sk.toSeeds (position 0 (positionJ D)) fpk = some (l0, roots[0]) := h0
  have h1' : xmssSign H sk.toSeeds (position 1 (position 0 (positionJ D)).tree) roots[0] =
      some (l1, roots[1]) := h1
  have h2' : xmssSign H sk.toSeeds (position 2 (position 1 (position 0 (positionJ D)).tree).tree)
      roots[1] = some (l2, roots[2]) := h2
  have hroots : #v[roots[0], roots[1], roots[2]] = roots := by
    apply Vector.ext
    intro i hi
    interval_cases i <;> rfl
  unfold signMessageWithContext
  simp only [bind, pure, Id.run, hfr', hfs', h0', h1', h2', hroots]

/-- `signDetail` under a context that has an encoding `M'` with the message is
`signMessageWithContext` on `M'`, with an exhausted counter search as the error. -/
theorem signDetail_run (sk : SecretKey) (ctx M M' : Bytes)
    (hM' : messageWithContext ctx M = some M') :
    (signDetail H sk ctx M).run =
      match (signMessageWithContext H sk M').run with
      | none => .error .counterExhausted
      | some d => .ok d := by
  unfold signDetail
  rw [hM']
  simp only [bind, pure, Id.run]
  cases signMessageWithContext H sk M' <;> rfl

/-- `signDetail` returns a signature with its intermediate values exactly when the context has
an encoding `M'` with the message and `signMessageWithContext` returns them on `M'`. -/
theorem signDetail_eq_ok (sk : SecretKey) (ctx M : Bytes) (d : SignDetail) :
    (signDetail H sk ctx M).run = .ok d ↔
      ∃ M' : Bytes, messageWithContext ctx M = some M' ∧
        (signMessageWithContext H sk M').run = some d := by
  cases hM' : messageWithContext ctx M with
  | none => simp [signDetail, hM', Id.run]
  | some M' =>
    rw [signDetail_run H sk ctx M M' hM']
    cases h : (signMessageWithContext H sk M').run <;> simp [h]

/-- `signDetail` refuses exactly the contexts of more than 255 bytes. -/
theorem signDetail_eq_contextTooLong (sk : SecretKey) (ctx M : Bytes) :
    (signDetail H sk ctx M).run = .error .contextTooLong ↔ 255 < ctx.size := by
  by_cases h : ctx.size ≤ 255
  · rw [signDetail_run H sk ctx M _ (messageWithContext_of_le M h)]
    cases (signMessageWithContext H sk _).run <;> simp <;> omega
  · have h' : 255 < ctx.size := by omega
    simp only [signDetail, messageWithContext_of_lt M h', h', iff_true]
    rfl

/-- `sign` is the signature of `signDetail`. -/
theorem sign_eq_ok (sk : SecretKey) (ctx M : Bytes) (sig : Signature) :
    (sign H sk ctx M).run = .ok sig ↔
      ∃ d : SignDetail, (signDetail H sk ctx M).run = .ok d ∧ d.signature = sig := by
  unfold sign
  simp only [bind, pure, Id.run]
  cases signDetail H sk ctx M <;> simp [Except.map]

/-- `sign` refuses exactly the contexts of more than 255 bytes (spec section 5). -/
theorem sign_eq_contextTooLong (sk : SecretKey) (ctx M : Bytes) :
    (sign H sk ctx M).run = .error .contextTooLong ↔ 255 < ctx.size := by
  rw [← signDetail_eq_contextTooLong H sk ctx M]
  unfold sign
  simp only [bind, pure, Id.run]
  cases signDetail H sk ctx M <;> simp [Except.map]

end Signer

/-! ## Verifier components -/

section Verifier

variable (H : Hashes Id)

/-- The root of a FORS tree that the verifier recovers from a proof. -/
theorem forsRootFromProof_run (S : Node) (p : Position) (t index : Nat) (proof : ForsProof) :
    (forsRootFromProof H S p t index proof).run =
      (rootFromPath (forsParent H S p) 0 (2 ^ forsHeight * t + index)
        (forsLeaf H S p (2 ^ forsHeight * t + index) proof.secret).run proof.path.toList).run :=
  rfl

/-- The FORS public key that the verifier recovers: T of the eighteen recovered roots. -/
theorem forsPublicKeyFromSig_run (S : Node) (p : Position) (indices : Vector Nat 18)
    (proofs : Vector ForsProof 18) :
    (forsPublicKeyFromSig H S p indices proofs).run =
      (forsPublicKey H S p (Vector.ofFn fun t : Fin 18 =>
        (forsRootFromProof H S p t indices[t] proofs[t]).run)).run := by
  unfold forsPublicKeyFromSig
  rw [Id.run_bind, Vector.idRun_ofFnM]

/-- The one-time public key that the verifier recovers: if the digit hash qualifies, T of the 53
chain values each advanced from its digit to step 7. -/
theorem otsPublicKeyFromSig_run (S : Node) (p : Position) (V : Node) (counter : UInt32)
    (values : Vector Node 53) :
    (otsPublicKeyFromSig H S p V counter values).run =
      if qualifies (digitHash H S p V counter).run then
        some (otsPublicKey H S p (Vector.ofFn fun i : Fin 53 =>
          (chain H S p i values[i] (digit (digitHash H S p V counter).run i) chainSteps).run)).run
      else none := by
  unfold otsPublicKeyFromSig
  rw [Id.run_bind]
  by_cases hq : qualifies (digitHash H S p V counter).run = true
  · simp only [hq, ite_true]
    rw [Id.run_bind, Vector.idRun_ofFnM]
    rfl
  · simp only [hq]
    rfl

/-- The root that the verifier recovers from one layer: the path folded from the recovered
one-time public key. -/
theorem xmssRootFromSig_run (S : Node) (p : Position) (V : Node)
    (layer : XmssSig (height p.layer)) :
    (xmssRootFromSig H S p V layer).run =
      (otsPublicKeyFromSig H S p V layer.counter layer.chains).run.map fun leaf =>
        (rootFromPath (treeParent H S p) 0 p.leaf.toNat leaf layer.path.toList).run := by
  unfold xmssRootFromSig
  rw [Id.run_bind]
  cases (otsPublicKeyFromSig H S p V layer.counter layer.chains).run <;> rfl

/-- `verifySignature` accepts exactly when the three layers recover roots along the path of
positions of the digest, each layer signing the root of the layer below, and the last root is
`PK.root`. -/
theorem verifySignature_eq_true_iff (pk : PublicKey) (M' : Bytes) (sig : Signature) :
    (verifySignature H pk M' sig).run = true ↔
      ∃ V1 V2 : Node,
        (xmssRootFromSig H pk.S (pathPos (positionJ (messageDigest H sig.R pk M').run) 0)
          (forsPublicKeyFromSig H pk.S
            (pathPos (positionJ (messageDigest H sig.R pk M').run) 0)
            (forsIndices (messageDigest H sig.R pk M').run) sig.fors).run sig.layer0).run =
          some V1 ∧
        (xmssRootFromSig H pk.S (pathPos (positionJ (messageDigest H sig.R pk M').run) 1)
          V1 sig.layer1).run = some V2 ∧
        (xmssRootFromSig H pk.S (pathPos (positionJ (messageDigest H sig.R pk M').run) 2)
          V2 sig.layer2).run = some pk.root := by
  unfold verifySignature
  simp only [bind, pure, Id.run]
  generalize messageDigest H sig.R pk M' = D
  split
  · rename_i V1 h0
    split
    · rename_i V2 h1
      split
      · rename_i V3 h2
        constructor
        · intro h
          have h3 : V3 = pk.root := by simpa using h
          exact ⟨V1, V2, h0, h1, h3 ▸ h2⟩
        · rintro ⟨V1', V2', h0', h1', h2'⟩
          obtain rfl : V1 = V1' := Option.some.inj (h0.symm.trans h0')
          obtain rfl : V2 = V2' := Option.some.inj (h1.symm.trans h1')
          obtain rfl : V3 = pk.root := Option.some.inj (h2.symm.trans h2')
          simp
      · rename_i hne
        constructor
        · intro h; cases h
        · rintro ⟨V1', V2', h0', h1', h2'⟩
          obtain rfl : V1 = V1' := Option.some.inj (h0.symm.trans h0')
          obtain rfl : V2 = V2' := Option.some.inj (h1.symm.trans h1')
          exact absurd h2' (hne _)
    · rename_i hne
      constructor
      · intro h; cases h
      · rintro ⟨V1', V2', h0', h1', h2'⟩
        obtain rfl : V1 = V1' := Option.some.inj (h0.symm.trans h0')
        exact absurd h1' (hne _)
  · rename_i hne
    constructor
    · intro h; cases h
    · rintro ⟨V1', V2', h0', h1', h2'⟩
      exact absurd h0' (hne _)

end Verifier

end BonsaiProof.Scheme.SpecLemmas
