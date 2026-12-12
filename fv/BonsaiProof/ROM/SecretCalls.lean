import BonsaiProof.Scheme.HonestTrace

/-!
# The secret derivations are evaluated by the honest structure

For an arbitrary hash family `H : Hashes Id`, the honest structure at a position `J` evaluates the
derivation `F(S, A, SK.seed)` of every one-time secret of each live one-time key on the path of
`J`, and of every FORS secret of the FORS instance at `J`. There is no oracle and no probability.

- `SecretCalls.SecretCall k J c`: `c` is the derivation of a FORS secret of the instance at `J`
  or of a one-time secret of the built slice of a tree on the path of `J`, and
  `SecretCalls.runs_structureAt_secret`: the logged honest structure at `J` evaluates these calls.
- `otsSecret_evaluated` and `forsSecret_evaluated` are the two statements for one secret.

The bound on the queries whose input is a hidden value uses them: a secret derivation that the
honest structure evaluates is sampled by an honest owner.
-/

namespace BonsaiProof.ROM

open BonsaiSpec.Scheme BonsaiProof.Scheme

namespace SecretCalls

open HonestTrace

section Secrets

variable (H : Hashes Id) (k : Seeds)

/-! ## One-time keys -/

/-- `otsChainValue` under logging evaluates the derivation of the secret of its chain. -/
theorem runs_otsChainValue_secret (p : Position) (i n : ℕ) :
    Runs (otsChainValue H.logging k p i n) (otsChainValue H k p i n).run
      (fun c => c = .F k.S (p.otsSecret i) k.skSeed) :=
  ((runs_F H k.S (p.otsSecret i) k.skSeed).bind (runs_chain H k.S p i _ 0 n)).mono
    (fun _ hc => Or.inl hc)

/-- `otsLeaf` under logging evaluates the derivation of every secret of the one-time key. -/
theorem runs_otsLeaf_secret (p : Position) :
    Runs (BonsaiSpec.Scheme.otsLeaf H.logging k p) (BonsaiSpec.Scheme.otsLeaf H k p).run
      (fun c => ∃ i : Fin 53, c = .F k.S (p.otsSecret i) k.skSeed) := by
  refine ((Runs.ofFnM_run fun i : Fin 53 => runs_otsChainValue_secret H k p i chainSteps).bind
    (runs_T H k.S p.otsPublicKey _)).mono ?_
  rintro c ⟨i, rfl⟩
  exact Or.inl ⟨i, rfl⟩

/-- `xmssTree` under logging evaluates the derivation of every secret of the one-time keys of the
built slice, in either mode. -/
theorem runs_xmssTree_secret (p : Position) :
    Runs (xmssTree H.logging k p) (xmssTree H k p).run
      (fun c => ∃ j, j < 2 ^ builtHeight k.mode p.layer ∧ ∃ i : Fin 53,
        c = .F k.S (({ p with leaf := j.toUInt32 } : Position).otsSecret i) k.skSeed) := by
  have h := runs_prunedSubtree
    (PL := fun j c => ∃ i : Fin 53,
      c = .F k.S (({ p with leaf := j.toUInt32 } : Position).otsSecret i) k.skSeed)
    (PP := fun h i L R c => c = .H k.S (p.treeNode h i) L R)
    (fun j => runs_otsLeaf_secret H k { p with leaf := j.toUInt32 })
    (fun h i L R => runs_H H k.S (p.treeNode h i) L R)
    (fun h => runs_sibling H k.skPrf k.S (p.treeNode h 1))
    (builtHeight k.mode p.layer) p.leaf.toNat (height p.layer)
  rw [Nat.min_eq_right (builtHeight_le k.mode p.layer)] at h
  exact h.mono (fun _ hc => Or.inl hc)

/-! ## FORS -/

/-- A FORS leaf under logging evaluates the derivation of its secret. -/
theorem runs_forsLeaf_secret (p : Position) (x : ℕ) :
    Runs (forsSecret H.logging k p x >>= fun secret => forsLeaf H.logging k.S p x secret)
      (forsSecret H k p x >>= fun secret => forsLeaf H k.S p x secret).run
      (fun c => c = .F k.S (p.forsSecret x) k.skSeed) :=
  ((runs_F H k.S (p.forsSecret x) k.skSeed).bind (runs_F H k.S (p.forsNode 0 x) _)).mono
    (fun _ hc => Or.inl hc)

/-- `forsTree` under logging evaluates the derivation of the secret of every leaf of tree `t`. -/
theorem runs_forsTree_secret (p : Position) (t index : ℕ) :
    Runs (forsTree H.logging k p t index) (forsTree H k p t index).run
      (fun c => ∃ x, x / 2 ^ forsHeight = t ∧ c = .F k.S (p.forsSecret x) k.skSeed) :=
  (runs_subtree
    (PL := fun x c => c = .F k.S (p.forsSecret x) k.skSeed)
    (PP := fun h i L R c => c = .H k.S (p.forsNode h i) L R)
    (fun x => runs_forsLeaf_secret H k p x) (fun h i L R => runs_H H k.S (p.forsNode h i) L R)
    index forsHeight t).mono (fun _ hc => Or.inl hc)

/-- `forsSign` under logging evaluates the derivation of every secret of the FORS instance,
whatever the indices. -/
theorem runs_forsSign_secret (p : Position) (indices : Vector ℕ 18) :
    Runs (forsSign H.logging k p indices) (forsSign H k p indices).run
      (fun c => ∃ x, x < 18 * 2 ^ forsHeight ∧ c = .F k.S (p.forsSecret x) k.skSeed) := by
  have htree : ∀ t : Fin 18, Runs
      (forsTree H.logging k p t indices[t] >>= fun tree =>
        forsSecret H.logging k p (2 ^ forsHeight * t + indices[t]) >>= fun secret =>
        pure (tree.1, ({ secret, path := tree.2 } : ForsProof)))
      (forsTree H k p t indices[t] >>= fun tree =>
        forsSecret H k p (2 ^ forsHeight * t + indices[t]) >>= fun secret =>
        pure (tree.1, ({ secret, path := tree.2 } : ForsProof)) :
          Id (Node × ForsProof)).run
      (fun c => ∃ x, x / 2 ^ forsHeight = t.val ∧ c = .F k.S (p.forsSecret x) k.skSeed) :=
    fun t =>
    ((runs_forsTree_secret H k p t indices[t]).bind
      (runs_F H k.S (p.forsSecret (2 ^ forsHeight * t + indices[t])) k.skSeed).bind_pure).mono
      (fun _ hc => Or.inl hc)
  rw [forsSign_eq, forsSign_eq]
  refine ((Runs.ofFnM_run htree).bind (runs_T H k.S p.forsRoots _).bind_pure).mono ?_
  rintro c ⟨x, hx, rfl⟩
  exact Or.inl ⟨⟨x / 2 ^ forsHeight, Nat.div_lt_of_lt_mul (Nat.mul_comm _ _ ▸ hx)⟩, x, rfl, rfl⟩

/-! ## The honest structure -/

/-- The secret derivations of the honest structure on the path of `J`: those of the FORS instance
at `J` and, at each layer, those of the one-time keys of the built slice of the tree. -/
def SecretCall (J : UInt32) (c : Call) : Prop :=
  (∃ x, x < 18 * 2 ^ forsHeight ∧ c = .F k.S ((pathPos J 0).forsSecret x) k.skSeed) ∨
  ∃ ℓ : Fin 3, ∃ j, j < 2 ^ builtHeight k.mode (pathPos J ℓ).layer ∧ ∃ i : Fin 53,
    c = .F k.S (({ pathPos J ℓ with leaf := j.toUInt32 } : Position).otsSecret i) k.skSeed

/-- `structureAt` under logging evaluates the secret derivations on the path of `J`, in either
mode. -/
theorem runs_structureAt_secret (J : UInt32) :
    Runs (structureAt H.logging k J) () (SecretCall k J) := by
  refine ((runs_forsSign_secret H k (pathPos J 0) _).bind
    ((runs_xmssTree_secret H k (pathPos J 0)).bind ((runs_signedNode H k (pathPos J 0)).bind
    ((runs_otsCounter H k.S (pathPos J 0) _).bind
    ((runs_xmssTree_secret H k (pathPos J 1)).bind ((runs_signedNode H k (pathPos J 1)).bind
    ((runs_otsCounter H k.S (pathPos J 1) _).bind
    ((runs_xmssTree_secret H k (pathPos J 2)).bind ((runs_signedNode H k (pathPos J 2)).bind
    (runs_otsCounter H k.S (pathPos J 2) _).bind_pure))))))))).mono ?_
  rintro c (hc | ⟨ℓ, hc⟩)
  · exact Or.inl hc
  · match ℓ with
    | 0 => exact Or.inr (Or.inl hc)
    | 1 => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hc))))
    | 2 => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hc)))))))

end Secrets

end SecretCalls

/-! ## The secret derivations are evaluated -/

open SecretCalls HonestTrace

/-- The honest structure at `J` evaluates the derivation of every one-time secret of each live
one-time key on the path of `J`. -/
theorem otsSecret_evaluated (H : Hashes Id) (k : Seeds) (J : UInt32) (ℓ : Fin 3)
    (live : Live k (pathPos J ℓ)) (i : Fin 53) :
    Evaluated (trace (structureAt H.logging k J))
      (.F k.S ((pathPos J ℓ).otsSecret i) k.skSeed) := by
  apply (runs_structureAt_secret H k J).evaluated
  refine Or.inr ⟨ℓ, (pathPos J ℓ).leaf.toNat, live, i, ?_⟩
  rw [position_with_leaf]

/-- The honest structure at `J` evaluates the derivation of every FORS secret of the FORS
instance at `J`. -/
theorem forsSecret_evaluated (H : Hashes Id) (k : Seeds) (J : UInt32) {x : ℕ}
    (hx : x < 18 * 2 ^ forsHeight) :
    Evaluated (trace (structureAt H.logging k J))
      (.F k.S ((pathPos J 0).forsSecret x) k.skSeed) :=
  (runs_structureAt_secret H k J).evaluated (Or.inl ⟨x, hx, rfl⟩)

end BonsaiProof.ROM
