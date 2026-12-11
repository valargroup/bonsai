import BonsaiProof.Generic.MerkleExtraction

/-!
# FORS extraction (L5)

The cases of a forged FORS public key equal to the honest one.

Source: lemma L5 of `fv/sphincs-roadmap.typ`: if the FORS public key computed from a forgery is
the honest one, then the roots collide under the compression (a), a tree shows a collision of L3
(b), a leaf collides (c), or every forged secret is the honest secret at its index (d). Whether
the secrets of case (d) were revealed is not part of this lemma.

The lemma is parametric: `k` trees of height `a`, leaf hash `leafHash x secret` at absolute leaf
index `x`, parent function `parent h i L R` at absolute node index `i`, and compression
`compress` of the `k` roots. The leaf with index `x` of tree `t` has absolute index `2^a·t + x`,
and the root of tree `t` is the node at height `a` and index `t`.
-/

namespace BonsaiProof.Generic.ForsExtraction

open MerkleExtraction

variable {α σ β : Type*} {k : ℕ}

/-- The honest root of tree `t`: the node at height `a` and index `t` of the tree over the leaves
of the honest secrets. -/
def honestRoot (leafHash : ℕ → σ → α) (parent : ℕ → ℕ → α → α → α) (a : ℕ) (secret : ℕ → σ)
    (t : ℕ) : α :=
  node (fun x => leafHash x (secret x)) parent a t

/-- The root that a secret and a path compute for the leaf with index `index` of tree `t`. -/
def forgedRoot (leafHash : ℕ → σ → α) (parent : ℕ → ℕ → α → α → α) (a t index : ℕ) (secret' : σ)
    (path : List α) : α :=
  fold parent 0 (2 ^ a * t + index) (leafHash (2 ^ a * t + index) secret') path

/-- **L5** (FORS extraction). The honest secrets are `secret`, by absolute leaf index. The forgery
gives, for each tree `t`, a leaf index `index t < 2^a`, a secret `secret' t` and a path of `a`
siblings. If the compression of the `k` forged roots equals the compression of the `k` honest
roots, then one of:

* (a) the forged roots differ from the honest roots: a collision of `compress`;
* (b) some tree shows the collision of L3 at one of its positions;
* (c) some forged secret differs from the honest secret at its index and both have the same leaf;
* (d) every forged secret is the honest secret at its index. -/
theorem fors_extraction (leafHash : ℕ → σ → α) (parent : ℕ → ℕ → α → α → α)
    (compress : (Fin k → α) → β) (a : ℕ) (secret : ℕ → σ)
    (index : Fin k → ℕ) (secret' : Fin k → σ) (path : Fin k → List α)
    (hindex : ∀ t, index t < 2 ^ a) (hlen : ∀ t, (path t).length = a)
    (heq : compress (fun t => forgedRoot leafHash parent a t (index t) (secret' t) (path t)) =
      compress (fun t => honestRoot leafHash parent a secret t)) :
    ((fun t : Fin k => forgedRoot leafHash parent a t (index t) (secret' t) (path t)) ≠
        (fun t : Fin k => honestRoot leafHash parent a secret t) ∧
      compress (fun t => forgedRoot leafHash parent a t (index t) (secret' t) (path t)) =
        compress (fun t => honestRoot leafHash parent a secret t)) ∨
    (∃ (t : Fin k) (j : ℕ) (L R : α), PathCollision parent
      (node (fun x => leafHash x (secret x)) parent) 0 (2 ^ a * t + index t)
      (leafHash (2 ^ a * t + index t) (secret' t)) (path t) j L R) ∨
    (∃ t : Fin k, secret' t ≠ secret (2 ^ a * t + index t) ∧
      leafHash (2 ^ a * t + index t) (secret' t) =
        leafHash (2 ^ a * t + index t) (secret (2 ^ a * t + index t))) ∨
    ∀ t : Fin k, secret' t = secret (2 ^ a * t + index t) := by
  by_cases hroots : (fun t : Fin k => forgedRoot leafHash parent a t (index t) (secret' t)
      (path t)) = fun t : Fin k => honestRoot leafHash parent a secret t
  · right
    by_cases hall : ∀ t : Fin k, secret' t = secret (2 ^ a * t + index t)
    · exact Or.inr (Or.inr hall)
    · obtain ⟨t, ht⟩ := Classical.not_forall.mp hall
      have hroot := congrFun hroots t
      have hdiv : (2 ^ a * t + index t) / 2 ^ (path t).length = t := by
        rw [hlen t, Nat.mul_add_div (Nat.two_pow_pos a), Nat.div_eq_of_lt (hindex t),
          Nat.add_zero]
      have hfold : fold parent 0 (2 ^ a * t + index t)
          (leafHash (2 ^ a * t + index t) (secret' t)) (path t) =
          node (fun x => leafHash x (secret x)) parent (path t).length
            ((2 ^ a * t + index t) / 2 ^ (path t).length) := by
        rw [hdiv, hlen t]
        exact hroot
      rcases fold_eq_node_cases _ parent _ _ _ hfold with hleaf | ⟨j, L, R, hc⟩
      · exact Or.inr (Or.inl ⟨t, ht, hleaf⟩)
      · exact Or.inl ⟨t, j, L, R, hc⟩
  · exact Or.inl ⟨hroots, heq⟩

end BonsaiProof.Generic.ForsExtraction
