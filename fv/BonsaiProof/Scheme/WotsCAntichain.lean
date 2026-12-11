import BonsaiProof.Scheme.Bits
import BonsaiProof.Generic.EncodingAntichain
import BonsaiProof.Numerics.WotsCAcceptance
import Mathlib.Data.FinEnum
import Mathlib.SetTheory.Cardinal.Finite

/-!
# L1 for WOTS+C

The fixed-sum slice (53, 8, 232) with leading bit zero is an antichain.

Source: lemma L1 of `fv/sphincs-roadmap.typ`; spec section 5, step 3 (a digit hash qualifies when
its leading bit is zero and its 53 digits sum to 232).

L1 on the specification's own digit function `digits`, from the facts about bits and digits of
`BonsaiProof/Scheme/Bits.lean`:

* every digit is below 8 (`digit_lt`, `digits_lt`);
* the leading bit and the 53 digits determine the node (`eq_of_bit0_digits`), so qualifying
  nodes with one digit vector are equal (`eq_of_digits_eq`);
* for qualifying `G ≠ G'`, `G'` has a strictly smaller digit than `G` somewhere
  (`exists_digit_lt`, `l1Property`);
* `nodeEquiv` is a bijection between nodes and `Fin 2 × (Fin 53 → Fin 8)` (leading bit and
  digits), under which `qualifies` is membership in `WotsCAcceptance.accept 53 8 232` of
  `BonsaiProof/Numerics/WotsCAcceptance.lean`; the number of qualifying nodes is
  `|S_{53,8,232}|` (`card_qualifies`, the count behind the acceptance probability PROB4 of the
  counter search).
-/

namespace BonsaiProof.Scheme.WotsCAntichain

open BonsaiSpec.Scheme BonsaiProof.Generic BonsaiProof.Numerics

/-! ## Digits -/

/-- Every entry of the digit vector is below `w = 8`. -/
theorem digits_lt (G : Node) (i : Fin 53) : (digits G)[i] < 8 := by
  simpa [digits] using digit_lt G i

/-! ## L1 for qualifying digit hashes -/

theorem qualifies_iff (G : Node) :
    qualifies G = true ↔ bit G.toArray 0 = 0 ∧ (digits G).sum = 232 := by
  simp [qualifies, isLeadingBitZero_iff, digitSum]

/-- **L1 (WOTS+C)**: qualifying digit hashes with one digit vector are equal. -/
theorem eq_of_digits_eq {G G' : Node} (hG : qualifies G = true) (hG' : qualifies G' = true)
    (h : digits G = digits G') : G = G' :=
  BonsaiProof.Scheme.eq_of_digits_eq G G' (isLeadingBitZero_of_qualifies hG)
    (isLeadingBitZero_of_qualifies hG') h

/-- **L1 (WOTS+C)**: for qualifying digit hashes with different digit vectors, the second has a
strictly smaller digit than the first somewhere. -/
theorem exists_digit_lt_of_digits_ne {G G' : Node} (hG : qualifies G = true)
    (hG' : qualifies G' = true) (h : digits G ≠ digits G') :
    ∃ i : Fin 53, (digits G')[i] < (digits G)[i] := by
  refine EncodingAntichain.Vector.exists_lt_of_sum_eq ?_ h
  rw [Vector.sum_toList, Vector.sum_toList, ((qualifies_iff G).mp hG).2,
    ((qualifies_iff G').mp hG').2]

/-- **L1 (WOTS+C)**: for distinct qualifying digit hashes `G ≠ G'`, `G'` has a strictly smaller
digit than `G` somewhere. -/
theorem exists_digit_lt {G G' : Node} (hG : qualifies G = true) (hG' : qualifies G' = true)
    (h : G ≠ G') : ∃ i : Fin 53, (digits G')[i] < (digits G)[i] :=
  exists_digit_lt_of_digits_ne hG hG' fun hd => h (eq_of_digits_eq hG hG' hd)

/-- **L1 (WOTS+C)**: the digit vector, on qualifying digit hashes, has the property `L1Property`
of `BonsaiProof/Generic/EncodingAntichain.lean`. -/
theorem l1Property :
    EncodingAntichain.L1Property (fun (G : {G : Node // qualifies G = true}) (i : Fin 53) =>
      (digits G.1)[i]) := by
  intro G G' h
  exact exists_digit_lt G.2 G'.2 fun h' => h (Subtype.ext h')

/-! ## Counting qualifying nodes (PROB4) -/

/-- A node read as its leading bit and its 53 digits. -/
def toBitDigits (G : Node) : Fin 2 × (Fin 53 → Fin 8) :=
  (⟨bit G.toArray 0, bit_lt _ _⟩, fun i => ⟨digit G i, digit_lt G i⟩)

theorem toBitDigits_injective : Function.Injective toBitDigits := by
  intro G G' h
  simp only [toBitDigits, Prod.mk.injEq, Fin.mk.injEq, funext_iff] at h
  refine eq_of_bit0_digits h.1 (Vector.ext fun i hi => ?_)
  simpa [digits] using h.2 ⟨i, hi⟩

/-- Nodes as functions from `Fin 20` to bytes. -/
def nodeEquivFun : Node ≃ (Fin 20 → UInt8) where
  toFun v i := v[i]
  invFun f := Vector.ofFn f
  left_inv v := by ext i hi; simp
  right_inv f := by funext i; simp

/-- There are `2^160` nodes. -/
theorem natCard_node : Nat.card Node = 2 ^ 160 := by
  rw [Nat.card_congr nodeEquivFun, Nat.card_eq_fintype_card, Fintype.card_fun,
    ← FinEnum.card_eq_fintypeCard, FinEnum.card_UInt8, Fintype.card_fin, ← pow_mul]

instance : Finite Node := Finite.of_equiv _ nodeEquivFun.symm

theorem toBitDigits_bijective : Function.Bijective toBitDigits := by
  refine toBitDigits_injective.bijective_of_nat_card_le ?_
  rw [natCard_node, Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fun]
  simp only [Fintype.card_fin]
  norm_num

/-- **PROB4**: the bijection between nodes and their leading bit and 53 digits. -/
noncomputable def nodeEquiv : Node ≃ Fin 2 × (Fin 53 → Fin 8) :=
  Equiv.ofBijective toBitDigits toBitDigits_bijective

/-- **PROB4**: a node qualifies exactly when its leading bit and digits are accepted: leading bit
zero and digit vector in the slice `S_{53,8,232}`. -/
theorem qualifies_iff_mem_accept (G : Node) :
    qualifies G = true ↔ nodeEquiv G ∈ WotsCAcceptance.accept 53 8 232 := by
  rw [qualifies_iff, digits_sum]
  show _ ↔ toBitDigits G ∈ WotsCAcceptance.accept 53 8 232
  simp only [WotsCAcceptance.accept, Finset.mem_filter, Finset.mem_univ, true_and, toBitDigits,
    Fin.ext_iff, Fin.val_zero]

/-- **PROB4**: the number of qualifying nodes is `|S_{53,8,232}|`. -/
theorem card_qualifies :
    Nat.card {G : Node // qualifies G = true} = (WotsCAcceptance.slice 53 8 232).card := by
  rw [Nat.card_congr (nodeEquiv.subtypeEquiv qualifies_iff_mem_accept)]
  refine (Nat.card_eq_finsetCard _).trans ?_
  rw [WotsCAcceptance.accept_eq, Finset.card_product, Finset.card_singleton, Nat.one_mul]

end BonsaiProof.Scheme.WotsCAntichain
