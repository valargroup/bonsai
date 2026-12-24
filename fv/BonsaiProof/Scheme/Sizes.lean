import BonsaiProof.Scheme.Positions
import Mathlib.Data.FinEnum
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FinCases

/-!
# Sizes, layout and the number of live positions

Functional theorems on sizes, the signature layout and pruning.

Source: spec sections 1.4, 2 and 7.

* Sizes: `signatureBytes_eq` (`7812 = 20 + 18·220 + 3·1064 + 32·20`), the sizes of a FORS proof
  and a one-time signature, `chainSteps_layer` (`139 = 53·7 − 232`). `BonsaiSpec/Scheme/Params.lean`
  defines each size and offset as an expression in the parameters; the lemmas named `_val` give
  the numbers.
* Layout: `offset_table` (the values of the table of spec section 7) and the tiling equations
  `offsetFors_eq` to `offsetPath_end`: each field starts where the previous one ends, the first
  at 0 and the last ending at 7,812.
* Pruning: `card_isLive` (`2^23` live positions), by the bijection `livePosition` from the live
  leaves of the three layers. The mask `0xFE008080` as arithmetic and `isLive_iff` are in
  `BonsaiProof/Scheme/Positions.lean`.
-/

namespace BonsaiProof.Scheme.Sizes

open BonsaiSpec.Scheme

/-! ## Sizes (spec sections 2 and 7) -/

/-- A FORS proof is 220 bytes. -/
theorem forsProofBytes_val : forsProofBytes = 220 := rfl

/-- A one-time signature is 1,064 bytes. -/
theorem otsBytes_val : otsBytes = 1064 := rfl

/-- A public key is 40 bytes. -/
theorem publicKeyBytes_val : publicKeyBytes = 40 := rfl

/-- A signature is 7,812 bytes. -/
theorem signatureBytes_val : signatureBytes = 7812 := rfl

/-- A FORS proof is a secret and ten siblings: `220 = 20·(1 + 10)`. -/
theorem forsProofBytes_eq : forsProofBytes = nodeBytes * (1 + forsHeight) := rfl

/-- A one-time signature is a counter and 53 chain values: `1064 = 4 + 53·20`. -/
theorem otsBytes_eq : otsBytes = counterBytes + chains * nodeBytes := rfl

/-- A public key is `S || PK.root`: `40 = 2·20`. -/
theorem publicKeyBytes_eq : publicKeyBytes = 2 * nodeBytes := rfl

/-- The signature size: `7812 = 20 + 18·220 + 3·1064 + 32·20`. -/
theorem signatureBytes_eq : signatureBytes = 20 + 18 * 220 + 3 * 1064 + 32 * 20 := rfl

/-- The signature size from the parameters: R, the FORS proofs, the one-time signatures and the
32 authentication path nodes. -/
theorem signatureBytes_eq_params :
    signatureBytes = nodeBytes + forsTrees * forsProofBytes + numLayers * otsBytes
      + (height 0 + height 1 + height 2) * nodeBytes := rfl

/-- The hypertree has 32 levels. -/
theorem height_sum : height 0 + height 1 + height 2 = 32 := rfl

/-- `139 = 53·7 − 232` chain steps per layer between the digits and the chain ends. -/
theorem chainSteps_layer : chains * chainSteps - digitSum = 139 := rfl

/-- The digit hash has `1 + 53·3 = 160` bits: the leading bit and the digits. -/
theorem digitHash_bits : leadingZeroBits + chains * digitBits = 8 * nodeBytes := rfl

/-! ## The offset table (spec section 7) -/

/-- The offsets of spec section 7. -/
theorem offset_table :
    offsetR = 0 ∧ offsetFors = 20 ∧ offsetOts 0 = 3980 ∧ offsetPath 0 = 5044 ∧
      offsetOts 1 = 5204 ∧ offsetPath 1 = 6268 ∧ offsetOts 2 = 6428 ∧ offsetPath 2 = 7492 ∧
      signatureBytes = 7812 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The FORS proofs start at byte 20. -/
theorem offsetFors_val : offsetFors = 20 := rfl

/-- The counters of the three layers are at bytes 3,980, 5,204 and 6,428. -/
theorem offsetOts_val :
    offsetOts 0 = 3980 ∧ offsetOts 1 = 5204 ∧ offsetOts 2 = 6428 := ⟨rfl, rfl, rfl⟩

/-- The paths of the three layers start at bytes 5,044, 6,268 and 7,492. -/
theorem offsetPath_val :
    offsetPath 0 = 5044 ∧ offsetPath 1 = 6268 ∧ offsetPath 2 = 7492 := ⟨rfl, rfl, rfl⟩

/-- The randomizer R is the first field. -/
theorem offsetR_eq : offsetR = 0 := rfl

/-- The FORS proofs follow R. -/
theorem offsetFors_eq : offsetFors = offsetR + nodeBytes := rfl

/-- The counter of layer 0 follows the FORS proofs. -/
theorem offsetOts_zero : offsetOts 0 = offsetFors + forsTrees * forsProofBytes := rfl

/-- In each layer, the path follows the counter and chain values. -/
theorem offsetPath_eq (layer : Fin 3) : offsetPath layer = offsetOts layer + otsBytes := by
  fin_cases layer <;> rfl

/-- The counter of layer 1 follows the path of layer 0. -/
theorem offsetOts_one : offsetOts 1 = offsetPath 0 + height 0 * nodeBytes := rfl

/-- The counter of layer 2 follows the path of layer 1. -/
theorem offsetOts_two : offsetOts 2 = offsetPath 1 + height 1 * nodeBytes := rfl

/-- The path of layer 2 ends the signature. -/
theorem offsetPath_end : offsetPath 2 + height 2 * nodeBytes = signatureBytes := rfl

/-! ## Live positions (spec section 1.4) -/

/-- The live position with leaf `a` at layer 0, `b` at layer 1 and `c` at layer 2. -/
def livePosition (abc : Fin 128 × Fin 128 × Fin 512) : UInt32 :=
  (abc.1.val + 256 * abc.2.1.val + 65536 * abc.2.2.val).toUInt32

theorem livePosition_toNat (abc : Fin 128 × Fin 128 × Fin 512) :
    (livePosition abc).toNat = abc.1.val + 256 * abc.2.1.val + 65536 * abc.2.2.val := by
  have := abc.1.isLt
  have := abc.2.1.isLt
  have := abc.2.2.isLt
  simp only [livePosition, Nat.toUInt32_eq, UInt32.toNat_ofNat']
  apply Nat.mod_eq_of_lt
  omega

theorem livePosition_injective : Function.Injective livePosition := by
  rintro ⟨a, b, c⟩ ⟨a', b', c'⟩ h
  have h1 := congrArg UInt32.toNat h
  rw [livePosition_toNat, livePosition_toNat] at h1
  have := a.isLt
  have := b.isLt
  have := c.isLt
  have := a'.isLt
  have := b'.isLt
  have := c'.isLt
  dsimp only at h1
  simp only [Prod.mk.injEq, Fin.ext_iff]
  omega

theorem isLive_iff_mem_range (J : UInt32) :
    isLive J = true ↔ ∃ abc, livePosition abc = J := by
  have hlt := J.toNat_lt
  rw [isLive_iff_toNat, and_prunedMask_eq_zero_iff]
  constructor
  · rintro ⟨h0, h1, h2⟩
    refine ⟨(⟨J.toNat % 256, h0⟩, ⟨J.toNat / 256 % 256, h1⟩, ⟨J.toNat / 65536 % 65536, h2⟩), ?_⟩
    apply UInt32.toNat_inj.mp
    rw [livePosition_toNat]
    dsimp only
    omega
  · rintro ⟨⟨a, b, c⟩, rfl⟩
    rw [livePosition_toNat]
    have := a.isLt
    have := b.isLt
    have := c.isLt
    omega

/-- **Pruning**: exactly `2^23` positions are live. -/
theorem card_isLive : (Finset.univ.filter fun J : UInt32 => isLive J = true).card = 2 ^ 23 := by
  have h : (Finset.univ.filter fun J : UInt32 => isLive J = true)
      = Finset.univ.image livePosition := by
    ext J
    simp [isLive_iff_mem_range]
  rw [h, Finset.card_image_of_injective _ livePosition_injective, Finset.card_univ,
    Fintype.card_prod, Fintype.card_prod]
  simp only [Fintype.card_fin]
  rfl

end BonsaiProof.Scheme.Sizes
