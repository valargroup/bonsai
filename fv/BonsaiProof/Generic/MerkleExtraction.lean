import Mathlib.Data.Nat.Init

/-!
# Merkle path extraction (L3)

Equal roots give equal leaves or an H collision on the path.

Source: lemma L3 of `fv/sphincs-roadmap.typ`, with the tree positions (height, index) that the
tweaks of the hash name.
The lemmas are parametric: they hold for every node type `α`, every parent function
`parent h i L R` (the node at height `h` and index `i` from its children) and every height.

- `node leaf parent h i` is the node at height `h` and index `i` of the full binary tree over the
  leaves `leaf`.
- `fold parent h i x path` is the node that an authentication path computes, and
  `nodeAt parent h i x path j` is the node it computes `j` levels up.
- `PathCollision` is the event of L3: at one tree position, the computed children differ from the
  honest children and the parent function gives the honest parent.
- `fold_cases_above` is the extraction against any assignment `v` of values to tree positions
  (a *virtual tree*), needing only that the positions above some level of the path are parents of
  their children in `v`. `BonsaiProof/Generic/PrunedExtraction.lean` uses it for pruned trees.
- `fold_eq_node_cases` is L3 against the full tree `node leaf parent`.
- `fold_eq_fold_cases` is L3 as the notes state it, for two paths with one index.

`BonsaiSpec.Scheme.subtree` and `BonsaiSpec.Scheme.rootFromPath` in the monad `Id` are `node` and
`fold` (`subtree_fst` and `rootFromPath_run` in `BonsaiProof/Scheme/SpecLemmas.lean`).
-/

namespace BonsaiProof.Generic.MerkleExtraction

variable {α : Type*}

/-! ## Trees and paths -/

/-- The node at height `h` and index `i` of the full binary tree with leaves `leaf`: the children
of the node at height `h + 1` and index `i` are the nodes at height `h` with indices `2i` and
`2i + 1`. -/
def node (leaf : ℕ → α) (parent : ℕ → ℕ → α → α → α) : ℕ → ℕ → α
  | 0, i => leaf i
  | h + 1, i => parent (h + 1) i (node leaf parent h (2 * i)) (node leaf parent h (2 * i + 1))

/-- A node with index `index` and its sibling, in the order (left child, right child): a node
with an even index is the left child. -/
def children (index : ℕ) (x sibling : α) : α × α :=
  if index % 2 = 0 then (x, sibling) else (sibling, x)

/-- The node reached from the node `x` at height `height` and index `index` through the siblings
`path`, lowest first. -/
def fold (parent : ℕ → ℕ → α → α → α) : (height index : ℕ) → α → List α → α
  | _, _, x, [] => x
  | height, index, x, sibling :: rest =>
    fold parent (height + 1) (index / 2)
      (parent (height + 1) (index / 2) (children index x sibling).1 (children index x sibling).2)
      rest

/-- The node that the path computes `j` levels above its start: at height `height + j` and index
`index / 2^j`. -/
def nodeAt (parent : ℕ → ℕ → α → α → α) (height index : ℕ) (x : α) (path : List α) (j : ℕ) : α :=
  fold parent height index x (path.take j)

variable (leaf : ℕ → α) (parent : ℕ → ℕ → α → α → α)

@[simp]
theorem node_zero (i : ℕ) : node leaf parent 0 i = leaf i := rfl

/-- A node above the leaves is the parent of its two children. -/
theorem node_succ (h i : ℕ) :
    node leaf parent (h + 1) i =
      parent (h + 1) i (node leaf parent h (2 * i)) (node leaf parent h (2 * i + 1)) := rfl

@[simp]
theorem fold_nil (h i : ℕ) (x : α) : fold parent h i x [] = x := rfl

theorem fold_cons (h i : ℕ) (x s : α) (rest : List α) :
    fold parent h i x (s :: rest) =
      fold parent (h + 1) (i / 2)
        (parent (h + 1) (i / 2) (children i x s).1 (children i x s).2) rest := rfl

/-- If a node and its sibling, in order, are the pair `(a, b)`, the node is `a` for an even index
and `b` for an odd index. -/
theorem eq_of_children_eq {i : ℕ} {x s a b : α} (h : children i x s = (a, b)) :
    x = if i % 2 = 0 then a else b := by
  unfold children at h
  split at h <;> rename_i hi <;> simp only [Prod.mk.injEq] at h <;> simp [hi, h.1, h.2]

/-- A path in two parts: the second part continues from the node that the first part computes. -/
theorem fold_append (h i : ℕ) (x : α) (p q : List α) :
    fold parent h i x (p ++ q) =
      fold parent (h + p.length) (i / 2 ^ p.length) (fold parent h i x p) q := by
  induction p generalizing h i x with
  | nil => simp
  | cons s rest ih =>
    rw [List.cons_append, fold_cons, fold_cons, ih, List.length_cons, Nat.div_div_eq_div_mul,
      ← Nat.pow_succ', Nat.add_assoc, Nat.add_comm 1]

@[simp]
theorem nodeAt_zero (h i : ℕ) (x : α) (path : List α) : nodeAt parent h i x path 0 = x := rfl

/-- The node computed at the top of the path is the result of the fold. -/
theorem nodeAt_length (h i : ℕ) (x : α) (path : List α) :
    nodeAt parent h i x path path.length = fold parent h i x path := by
  simp [nodeAt]

/-- One level of a path: the node computed `j + 1` levels up is the parent, at height
`h + j + 1` and index `i / 2^(j+1)`, of the node computed `j` levels up and sibling `j`. -/
theorem nodeAt_succ (h i : ℕ) (x : α) (path : List α) (j : ℕ) (hj : j < path.length) :
    nodeAt parent h i x path (j + 1) =
      parent (h + j + 1) (i / 2 ^ (j + 1))
        (children (i / 2 ^ j) (nodeAt parent h i x path j) path[j]).1
        (children (i / 2 ^ j) (nodeAt parent h i x path j) path[j]).2 := by
  have hlen : (path.take j).length = j := by simp; omega
  simp only [nodeAt, List.take_add_one, List.getElem?_eq_getElem hj, Option.toList_some,
    fold_append, fold_cons, fold_nil, hlen, Nat.div_div_eq_div_mul, ← Nat.pow_succ]

/-! ## Extraction -/

/-- The position at height `h + 1` and index `i` of the virtual tree `v` holds the parent of the
values at its two child positions. -/
def IsParent (v : ℕ → ℕ → α) (h i : ℕ) : Prop :=
  v (h + 1) i = parent (h + 1) i (v h (2 * i)) (v h (2 * i + 1))

/-- The event of L3 at level `j` of a path against the virtual tree `v`. The path starts from `x`
at height `h` and index `idx`. At the position at height `h + j + 1` and index `idx / 2^(j+1)`,
the pair `(L, R)` of the computed node and sibling `j` differs from the pair of values of `v` at
the two child positions, and `parent` maps both pairs to the value of `v` at the position. -/
structure PathCollision (v : ℕ → ℕ → α) (h idx : ℕ) (x : α) (path : List α) (j : ℕ) (L R : α) :
    Prop where
  /-- The level is on the path. -/
  lt : j < path.length
  /-- `(L, R)` is the node computed `j` levels up and sibling `j`, in order. -/
  computed : (L, R) = children (idx / 2 ^ j) (nodeAt parent h idx x path j) path[j]
  /-- The computed pair is not the pair of `v`. -/
  ne : (L, R) ≠ (v (h + j) (2 * (idx / 2 ^ (j + 1))), v (h + j) (2 * (idx / 2 ^ (j + 1)) + 1))
  /-- Both pairs have the same parent. -/
  eq : parent (h + j + 1) (idx / 2 ^ (j + 1)) L R =
    parent (h + j + 1) (idx / 2 ^ (j + 1))
      (v (h + j) (2 * (idx / 2 ^ (j + 1)))) (v (h + j) (2 * (idx / 2 ^ (j + 1)) + 1))
  /-- The value of `v` at the position is that parent. -/
  honest : IsParent parent v (h + j) (idx / 2 ^ (j + 1))

/-- One level of the extraction: if the node computed `j + 1` levels up is the value of `v` at
its position, and that position is a parent in `v`, then the node computed `j` levels up is the
value of `v` at its position, or level `j` is a collision. -/
theorem nodeAt_step (v : ℕ → ℕ → α) (h idx : ℕ) (x : α) (path : List α) (j : ℕ)
    (hj : j < path.length) (hpar : IsParent parent v (h + j) (idx / 2 ^ (j + 1)))
    (heq : nodeAt parent h idx x path (j + 1) = v (h + j + 1) (idx / 2 ^ (j + 1))) :
    nodeAt parent h idx x path j = v (h + j) (idx / 2 ^ j) ∨
      ∃ L R, PathCollision parent v h idx x path j L R := by
  by_cases hc : children (idx / 2 ^ j) (nodeAt parent h idx x path j) path[j] =
      (v (h + j) (2 * (idx / 2 ^ (j + 1))), v (h + j) (2 * (idx / 2 ^ (j + 1)) + 1))
  · left
    have hx := eq_of_children_eq hc
    have hdiv : idx / 2 ^ (j + 1) = idx / 2 ^ j / 2 := by
      rw [Nat.pow_succ, Nat.div_div_eq_div_mul]
    rw [hx, hdiv]
    split
    · congr 1; omega
    · congr 1; omega
  · right
    refine ⟨(children (idx / 2 ^ j) (nodeAt parent h idx x path j) path[j]).1,
      (children (idx / 2 ^ j) (nodeAt parent h idx x path j) path[j]).2, ⟨hj, rfl, hc, ?_, hpar⟩⟩
    rw [← nodeAt_succ parent h idx x path j hj, heq]
    exact hpar

/-- **L3** against a virtual tree. A path from `x` at height `h` and index `idx` computes the
value of `v` at its top position, and the positions of the path above level `m` are parents in
`v`. Then the node computed `m` levels up is the value of `v` at its position, or some level
`j ≥ m` of the path is a collision. -/
theorem fold_cases_above (v : ℕ → ℕ → α) (h idx : ℕ) (x : α) (path : List α) (m : ℕ)
    (hm : m ≤ path.length)
    (hpar : ∀ j, m ≤ j → j < path.length → IsParent parent v (h + j) (idx / 2 ^ (j + 1)))
    (hfold : fold parent h idx x path = v (h + path.length) (idx / 2 ^ path.length)) :
    nodeAt parent h idx x path m = v (h + m) (idx / 2 ^ m) ∨
      ∃ j L R, m ≤ j ∧ PathCollision parent v h idx x path j L R := by
  obtain ⟨d, hd⟩ : ∃ d, m + d = path.length := ⟨path.length - m, by omega⟩
  induction d generalizing m with
  | zero =>
    left
    have : m = path.length := by omega
    rw [this, nodeAt_length, hfold]
  | succ d ih =>
    have hm' : m < path.length := by omega
    rcases ih (m + 1) hm' (fun j hmj hj => hpar j (by omega) hj) (by omega) with
      heq | ⟨j, L, R, hmj, hc⟩
    · rcases nodeAt_step parent v h idx x path m hm' (hpar m (Nat.le_refl m) hm') heq with
        hx | ⟨L, R, hc⟩
      · exact Or.inl hx
      · exact Or.inr ⟨m, L, R, Nat.le_refl m, hc⟩
    · exact Or.inr ⟨j, L, R, by omega, hc⟩

/-- **L3** against a virtual tree whose positions on the whole path are parents: the start node
is the value of `v` at the start position, or some level of the path is a collision. -/
theorem fold_cases (v : ℕ → ℕ → α) (h idx : ℕ) (x : α) (path : List α)
    (hpar : ∀ j, j < path.length → IsParent parent v (h + j) (idx / 2 ^ (j + 1)))
    (hfold : fold parent h idx x path = v (h + path.length) (idx / 2 ^ path.length)) :
    x = v h idx ∨ ∃ j L R, PathCollision parent v h idx x path j L R := by
  rcases fold_cases_above parent v h idx x path 0 (Nat.zero_le _) (fun j _ hj => hpar j hj)
    hfold with hx | ⟨j, L, R, -, hc⟩
  · exact Or.inl (by simpa using hx)
  · exact Or.inr ⟨j, L, R, hc⟩

/-- Every position above the leaves of the full tree is a parent. -/
theorem isParent_node (h i : ℕ) : IsParent parent (node leaf parent) h i := rfl

/-- **L3** (Merkle path extraction) against the full tree over `leaf`. A path from the leaf `x`
with index `idx` computes the node of the tree at height `path.length` above that index. Then
`x` is the leaf of the tree with index `idx`, or at some level of the path the computed children
differ from the children in the tree and have the same parent: a collision of `parent` at one
tree position. -/
theorem fold_eq_node_cases (idx : ℕ) (x : α) (path : List α)
    (hfold : fold parent 0 idx x path = node leaf parent path.length (idx / 2 ^ path.length)) :
    x = leaf idx ∨ ∃ j L R, PathCollision parent (node leaf parent) 0 idx x path j L R := by
  have := fold_cases parent (node leaf parent) 0 idx x path
    (fun j _ => isParent_node leaf parent (0 + j) _) (by simpa using hfold)
  simpa using this

/-- **L3** for two paths (the statement of the notes). Two paths of one length with one start
height and index compute the same node. Then the start nodes and the paths are equal, or at some
level `j` the two computed pairs of children differ and have the same parent at height
`h + j + 1` and index `idx / 2^(j+1)`. -/
theorem fold_eq_fold_cases (h idx : ℕ) (x y : α) (p q : List α) (hlen : p.length = q.length)
    (hfold : fold parent h idx x p = fold parent h idx y q) :
    (x = y ∧ p = q) ∨ ∃ (j : ℕ) (hp : j < p.length) (hq : j < q.length),
      children (idx / 2 ^ j) (nodeAt parent h idx x p j) p[j] ≠
        children (idx / 2 ^ j) (nodeAt parent h idx y q j) q[j] ∧
      nodeAt parent h idx x p (j + 1) = nodeAt parent h idx y q (j + 1) := by
  suffices hsuff : ∀ d m, m + d = p.length →
      (nodeAt parent h idx x p m = nodeAt parent h idx y q m ∧ p.drop m = q.drop m) ∨
      ∃ (j : ℕ) (hp : j < p.length) (hq : j < q.length),
        children (idx / 2 ^ j) (nodeAt parent h idx x p j) p[j] ≠
          children (idx / 2 ^ j) (nodeAt parent h idx y q j) q[j] ∧
        nodeAt parent h idx x p (j + 1) = nodeAt parent h idx y q (j + 1) by
    rcases hsuff p.length 0 (by omega) with ⟨hx, hpq⟩ | hc
    · exact Or.inl ⟨by simpa using hx, by simpa using hpq⟩
    · exact Or.inr hc
  intro d
  induction d with
  | zero =>
    intro m hm
    left
    have hmp : m = p.length := by omega
    have hmq : m = q.length := by omega
    refine ⟨?_, by simp [hmp, hlen]⟩
    rw [hmp, nodeAt_length]
    rw [hlen, nodeAt_length]
    exact hfold
  | succ d ih =>
    intro m hm
    have hp : m < p.length := by omega
    have hq : m < q.length := by omega
    rcases ih (m + 1) (by omega) with ⟨hnode, hdrop⟩ | hc
    · by_cases hc : children (idx / 2 ^ m) (nodeAt parent h idx x p m) p[m] =
          children (idx / 2 ^ m) (nodeAt parent h idx y q m) q[m]
      · left
        have hc' := hc
        unfold children at hc'
        split at hc' <;> simp only [Prod.mk.injEq] at hc'
        · exact ⟨hc'.1, by rw [List.drop_eq_getElem_cons hp, List.drop_eq_getElem_cons hq,
            hc'.2, hdrop]⟩
        · exact ⟨hc'.2, by rw [List.drop_eq_getElem_cons hp, List.drop_eq_getElem_cons hq,
            hc'.1, hdrop]⟩
      · exact Or.inr ⟨m, hp, hq, hc, hnode⟩
    · exact Or.inr hc

end BonsaiProof.Generic.MerkleExtraction
