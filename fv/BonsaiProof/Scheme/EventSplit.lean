import BonsaiProof.Scheme.Calls
import Mathlib.Data.Fintype.Basic

/-!
# The events of the extraction theorem, by kind

Every event of `Event` is a collision of F, H or T (`CollisionEvent`) or a residual
event of one of five kinds (`ResidualEvent kind`).

The security proofs bound the collisions of F, H and T as one class of events and each residual
event on its own: the digit-hash collision, the exhausted counter search, the hidden chain
value, the FORS secrets that are all honest, and, for a regular key, the preimage of a derived
sibling.
-/

namespace BonsaiProof.Scheme

open BonsaiSpec.Scheme

/-- The kinds of event of `Event` other than the collisions of F, H and T. -/
inductive ResidualKind where
  /-- H preimage of a derived sibling (regular keys; L3P). -/
  | siblingPreimage
  /-- The honest counter search of a one-time key on the path is exhausted. -/
  | searchExhausted
  /-- Digit-hash collision with the accepted honest digit-hash call. -/
  | digitCollision
  /-- A chain value of the signature is a hidden honest chain value. -/
  | hiddenChainValue
  /-- Every FORS secret of the signature is the honest secret at the selected leaf. -/
  | secretsHonest
  deriving DecidableEq

instance : Fintype ResidualKind where
  elems := {.siblingPreimage, .searchExhausted, .digitCollision, .hiddenChainValue,
    .secretsHonest}
  complete := by intro x; cases x <;> simp

/-- The events of `Event` that are not collisions of F, H or T, by kind, with the position
`J` and the FORS `indices` of the digest. The layer events are at the position of the path of `J`
in the layer `ℓ`, for the node that verification makes the layer sign. -/
inductive ResidualEvent (H : Hashes Id) (k : Seeds) (J : UInt32) (indices : Vector ℕ 18)
    (σ : Signature) : ResidualKind → Prop
  /-- H preimage of a derived sibling (regular keys). The leaves of the path in the layers above
  are in the built slice (`live`), so the tree of the sibling is a tree that the key builds. -/
  | siblingPreimage (ℓ : Fin 3) (j : Fin (height ℓ)) (regular : k.mode = .regular)
    (above : liveHeight (pathPos J ℓ).layer ≤ j + 1) (below : j + 1 < height ℓ)
    (index : (pathPos J ℓ).leaf.toNat / 2 ^ (j.val + 1) = 1)
    (preimage : H.H k.S ((pathPos J ℓ).treeNode (j + 1) 1)
        (Forged.treeChildren H k.S (pathPos J ℓ) (Forged.signed H k.S J indices σ ℓ)
          (sigLayer σ ℓ) j).1
        (Forged.treeChildren H k.S (pathPos J ℓ) (Forged.signed H k.S J indices σ ℓ)
          (sigLayer σ ℓ) j).2 =
      derivedSibling H k.S k.skPrf (pathPos J ℓ) (j + 1))
    (live : ∀ ℓ' : Fin 3, ℓ < ℓ' → Live k (pathPos J ℓ')) :
    ResidualEvent H k J indices σ .siblingPreimage
  /-- The honest counter search of a one-time key on the path is exhausted. -/
  | searchExhausted (ℓ : Fin 3) (live : Live k (pathPos J ℓ))
    (exhausted : Honest.counter H k (pathPos J ℓ) = none) :
    ResidualEvent H k J indices σ .searchExhausted
  /-- Digit-hash collision with the accepted honest digit-hash call. -/
  | digitCollision (ℓ : Fin 3) (live : Live k (pathPos J ℓ)) (c : UInt32) (d : Vector ℕ 53)
    (counter : Honest.counter H k (pathPos J ℓ) = some (c, d))
    (collision : Collision H
      (.G k.S (pathPos J ℓ).digitHash (Honest.signedNode H k (pathPos J ℓ)) c)
      (.G k.S (pathPos J ℓ).digitHash (Forged.signed H k.S J indices σ ℓ)
        (sigLayer σ ℓ).counter)) :
    ResidualEvent H k J indices σ .digitCollision
  /-- A chain value of the signature is a hidden honest chain value. -/
  | hiddenChainValue (ℓ : Fin 3) (live : Live k (pathPos J ℓ)) (c : UInt32) (d : Vector ℕ 53)
    (counter : Honest.counter H k (pathPos J ℓ) = some (c, d)) (i : Fin 53)
    (below : Forged.digit H k.S (pathPos J ℓ) (Forged.signed H k.S J indices σ ℓ)
      (sigLayer σ ℓ) i < d[i])
    (value : (sigLayer σ ℓ).chains[i] = Honest.chainValue H k (pathPos J ℓ) i
      (Forged.digit H k.S (pathPos J ℓ) (Forged.signed H k.S J indices σ ℓ) (sigLayer σ ℓ) i)) :
    ResidualEvent H k J indices σ .hiddenChainValue
  /-- Every FORS secret of the signature is the honest secret at the selected leaf. -/
  | secretsHonest (live : ∀ ℓ : Fin 3, Live k (pathPos J ℓ))
    (secrets : ∀ t : Fin 18,
      σ.fors[t].secret = Honest.forsSecret H k (pathPos J 0) (forsIndex indices t)) :
    ResidualEvent H k J indices σ .secretsHonest

/-- The absolute index of a selected FORS leaf is below `18 · 2^10`. -/
theorem forsIndex_lt {indices : Vector ℕ 18} (hidx : ∀ t : Fin 18, indices[t] < 2 ^ forsHeight)
    (t : Fin 18) : forsIndex indices t < 18 * 2 ^ forsHeight := by
  have h := hidx t
  have ht := t.isLt
  unfold forsIndex
  have : 2 ^ forsHeight * (t : ℕ) ≤ 2 ^ forsHeight * 17 := Nat.mul_le_mul_left _ (by omega)
  omega

/-- **Every event is a collision of F, H or T, or a residual event.** -/
theorem Event.collision_or_residual {H : Hashes Id} {k : Seeds} {J : UInt32}
    {indices : Vector ℕ 18} {σ : Signature} (hidx : ∀ t : Fin 18, indices[t] < 2 ^ forsHeight)
    (h : Event H k J indices σ) :
    CollisionEvent H k J indices σ ∨ ∃ kind, ResidualEvent H k J indices σ kind := by
  cases h with
  | xmss ℓ above root event =>
    cases event with
    | treeCollision j slice honest collision =>
      exact .inl ⟨_, _, collision, .tree ℓ j j.isLt slice, .tree ℓ j⟩
    | siblingPreimage j regular above' below index preimage =>
      exact .inr ⟨_, .siblingPreimage ℓ j regular above' below index preimage above⟩
    | otsKeyCollision live collision => exact .inl ⟨_, _, collision, .otsKey ℓ live, .otsKey ℓ⟩
    | searchExhausted live exhausted => exact .inr ⟨_, .searchExhausted ℓ live exhausted⟩
    | digitCollision live c d counter collision =>
      exact .inr ⟨_, .digitCollision ℓ live c d counter collision⟩
    | chainCollision live c d counter i below s ge lt collision =>
      exact .inl ⟨_, _, collision, .chain ℓ i s lt live, .chain ℓ i s ge lt⟩
    | hiddenChainValue live c d counter i below value =>
      exact .inr ⟨_, .hiddenChainValue ℓ live c d counter i below value⟩
  | fors live publicKey event =>
    cases event with
    | rootsCollision collision => exact .inl ⟨_, _, collision, .forsRoots, .forsRoots⟩
    | treeCollision t j collision =>
      refine .inl ⟨_, _, collision, .forsTree j _ j.isLt ?_, .forsTree t j⟩
      rw [Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide)), mul_assoc, ← pow_add,
        Nat.sub_add_cancel j.isLt]
      exact forsIndex_lt hidx t
    | leafCollision t collision =>
      exact .inl ⟨_, _, collision, .forsLeaf _ (forsIndex_lt hidx t), .forsLeaf t⟩
    | secretsHonest secrets => exact .inr ⟨_, .secretsHonest live secrets⟩

/-- A custody key has no derived siblings. -/
theorem ResidualEvent.not_siblingPreimage_of_custody {H : Hashes Id} {k : Seeds} {J : UInt32}
    {indices : Vector ℕ 18} {σ : Signature} (hmode : k.mode = .custody) :
    ¬ ResidualEvent H k J indices σ .siblingPreimage := by
  rintro ⟨⟩
  simp_all

/-- The honest calls that the collision events name are calls of F, H or T. -/
theorem PathCall.isTweaked {H : Hashes Id} {k : Seeds} {J : UInt32} {c : Call}
    (h : PathCall H k J c) : IsTweaked c := by
  cases h <;> simp [IsTweaked, Encodings.role]

/-- The honest calls that the collision events name are calls of the key. -/
theorem PathCall.ofSeed {H : Hashes Id} {k : Seeds} {J : UInt32} {c : Call}
    (h : PathCall H k J c) : Encodings.OfSeed k.S c := by
  cases h <;> rfl

end BonsaiProof.Scheme
