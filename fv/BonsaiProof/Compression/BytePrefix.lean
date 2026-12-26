import BonsaiProof.Compression.KeyedHop

/-!
# Truncating a uniform digest

Split a byte vector into the retained node and its unused suffix. The split is bijective,
so the node is uniform even when its width differs from that of the standard scheme.
-/

open OracleComp ENNReal

namespace BonsaiProof.Compression.BytePrefix

variable {n m : ℕ}

def take (h : n ≤ m) (v : Vector UInt8 m) : Vector UInt8 n :=
  Vector.ofFn fun i => v[i.val]'(Nat.lt_of_lt_of_le i.isLt h)

private def join (h : n ≤ m) (v : Vector UInt8 n) (w : Vector UInt8 (m - n)) : Vector UInt8 m :=
  (v ++ w).cast (Nat.add_sub_of_le h)

private theorem join_bijective (h : n ≤ m) :
    Function.Bijective (Function.uncurry (join h)) := by
  refine Function.Injective.bijective_of_nat_card_le (fun r t e => ?_) (le_of_eq ?_)
  · obtain ⟨v, w⟩ := r
    obtain ⟨v', w'⟩ := t
    have he := congrArg Vector.toArray e
    simp only [Function.uncurry_apply_pair, join, Vector.toArray_cast, Vector.toArray_append] at he
    obtain ⟨e₁, e₂⟩ := Array.append_inj he (by simp)
    rw [Vector.toArray_inj.mp e₁, Vector.toArray_inj.mp e₂]
  · rw [Nat.card_prod, Nat.card_arrayVector, Nat.card_arrayVector, Nat.card_arrayVector,
      ← pow_add, Nat.add_sub_of_le h]

private theorem take_join (h : n ≤ m) (v : Vector UInt8 n) (w : Vector UInt8 (m - n)) :
    take h (join h v w) = v := by
  ext i hi
  simp [take, join]

theorem uniform (h : n ≤ m) :
    take h <$> ($ᵗ Vector UInt8 m : ProbComp _) =ᵈ ($ᵗ Vector UInt8 n : ProbComp _) := by
  refine ((SampleableType.evalDistEq_uniformSample_pair_of_bijective
    (join_bijective h)).symm.map (take h)).trans ?_
  simp only [map_bind, map_pure, take_join]
  refine (EvalDistEq.bind_right _ fun _ => OracleComp.EvalDistEq.bind_const _ _).trans ?_
  rw [bind_pure]

theorem point (v : Vector UInt8 n) :
    Pr{let u ← ($ᵗ Vector UInt8 n : ProbComp _)}[u = v] = 1 / 2 ^ (8 * n) := by
  have h8 : Nat.card UInt8 = 2 ^ 8 := by
    rw [Nat.card_eq_fintype_card, ← FinEnum.card_eq_fintypeCard, FinEnum.card_UInt8]
  rw [SampleableType.prEvent_uniformSample_eq_singleton_natCard, Nat.card_arrayVector,
    h8, ← pow_mul, one_div, Nat.cast_pow, Nat.cast_ofNat]

theorem target (h : n ≤ m) (v : Vector UInt8 n) :
    Pr{let u ← ($ᵗ Vector UInt8 m : ProbComp _)}[take h u = v] = 1 / 2 ^ (8 * n) := by
  have he := (uniform h).prEvent_eq (· = v)
  rw [prEvent_map] at he
  exact he.trans (point v)

end BonsaiProof.Compression.BytePrefix
