import BonsaiProof.Compression.ProfileVisits

/-!
# Every parent on the verifier's path has a paid execution interval

Use the same child ordering as the generic Merkle extraction, including
when the forged path ascends from a pruned subtree.
-/

open OracleSpec OracleComp

namespace BonsaiProof.Compression.ProfileVisits

open BonsaiSpec.Scheme BonsaiSpec.Security.Compression SchemeGame ProfileTables
  Scheme.ProfileNatural Generic.MerkleExtraction

variable (p : Profile) (g : Table) (S : p.Value) (a : ℕ → ℕ → Address)

theorem parent_at (h i : ℕ) (L R : p.Value) :
    simulateQ (tableImpl g) (p.parent hashes S a h i L R) =
      pure (p.parent (atHash g) S a h i L R).run := by
  rw [← simulateQ'_apply, parent, map_at, ← parent]
  rfl

def combine (h i : ℕ) (L R : p.Value) := (p.parent (atHash g) S a h i L R).run

theorem path_step {s : Cache} (h i : ℕ) (x : p.Value) (path : List p.Value)
    (hw : Saw g s (rootFromPath (p.parent hashes S a) h i x path))
    (j : ℕ) (hj : j < path.length) :
    let kids := children (i / 2 ^ j) (nodeAt (combine p g S a) h i x path j) path[j]
    Saw g s (p.parent hashes S a (h + j + 1) (i / 2 ^ (j + 1)) kids.1 kids.2) := by
  induction path generalizing h i x j with
  | nil => simp at hj
  | cons y ys ih =>
    have he : rootFromPath (p.parent hashes S a) h i x (y :: ys) =
        (do let z ← p.parent (hashes (m := OracleComp gameSpec)) S a (h + 1) (i / 2)
              (children i x y).1 (children i x y).2
            rootFromPath (p.parent hashes S a) (h+1) (i/2) z ys) := by
      by_cases ht : i % 2 = 0 <;> simp [rootFromPath, children, ht]
    rw [he] at hw
    obtain ⟨hp, ht⟩ := hw.cut _ (parent_at p g S a _ _ _ _)
    cases j with
    | zero => simpa using hp
    | succ j =>
      have h' := ih _ _ _ ht j (by simpa using hj)
      simp only [Generic.MerkleExtraction.nodeAt, List.take_succ_cons, fold_cons, List.getElem_cons_succ,
        Nat.div_div_eq_div_mul, ← Nat.pow_succ', Nat.add_assoc, Nat.add_comm 1] at h' ⊢
      exact h'

theorem collision_step {s : Cache} {i j : ℕ} {x L R : p.Value} {path : List p.Value}
    (hw : Saw g s (rootFromPath (p.parent hashes S a) 0 i x path))
    {w : ℕ → ℕ → p.Value} (hc : PathCollision (combine p g S a) w 0 i x path j L R) :
    Saw g s (p.parent hashes S a (j + 1) (i / 2 ^ (j + 1)) L R) := by
  have h := path_step p g S a _ _ _ _ hw j hc.lt
  simp only [← hc.computed, Nat.zero_add] at h
  exact h

end BonsaiProof.Compression.ProfileVisits
