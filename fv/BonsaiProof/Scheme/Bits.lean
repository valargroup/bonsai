import BonsaiSpec.Scheme.Wots
import BonsaiSpec.Scheme.Digest
import Mathlib.Algebra.BigOperators.Fin

/-!
# Bits and digits

The facts about `bit`, `bits`, `digit`, `digits`, `isLeadingBitZero` and `forsIndices` of
`BonsaiSpec/Scheme`. Every other file takes them from here.

Source: spec section 3 (the bit order of the digest D and of the digit hash G); spec section 1.2.

Sections:

- bits: a bit is below 2, `bits` reads most significant first (`bits_succ`, `bits_add`), `count`
  bits are below `2^count`, and eight bits at a byte boundary are the byte (`bits_byte`);
- digits and FORS indices: a digit is three bits and at most 7, the entries of `digits` are the
  digits, the FORS indices are below `2^10`;
- the bits determine the node: a node is determined by its 160 bits (`node_eq_of_bits`), so by
  its leading bit and its 53 digits (`eq_of_bit0_digits`, `eq_of_digits_eq`);
- qualifying digit hashes: the leading bit is zero and the digits sum to 232.

Everything here is arithmetic on bytes. There is no hash and no monad.
-/

namespace BonsaiProof.Scheme

open BonsaiSpec.Scheme

/-! ## Bits -/

/-- A bit is 0 or 1. -/
theorem bit_lt (data : Bytes) (i : ℕ) : bit data i < 2 := Nat.mod_lt _ (by decide)

/-- Reading no bits gives 0. -/
theorem bits_zero (data : Bytes) (start : ℕ) : bits data start 0 = 0 := rfl

/-- Reading one more bit doubles the value and adds the bit. -/
theorem bits_succ (data : Bytes) (start count : ℕ) :
    bits data start (count + 1) = 2 * bits data start count + bit data (start + count) := by
  simp [bits, List.range_succ, List.foldl_append]

/-- `count` bits give a number below `2^count`. -/
theorem bits_lt (data : Bytes) (start count : ℕ) : bits data start count < 2 ^ count := by
  induction count with
  | zero => simp [bits_zero]
  | succ count ih =>
    have := bit_lt data (start + count)
    rw [bits_succ, Nat.pow_succ]
    omega

/-- Reading `a + b` bits is reading `a` bits and then `b` bits. -/
theorem bits_add (data : Bytes) (start a b : ℕ) :
    bits data start (a + b) = bits data start a * 2 ^ b + bits data (start + a) b := by
  induction b with
  | zero => simp [bits_zero]
  | succ b ih =>
    rw [← Nat.add_assoc, bits_succ, bits_succ, ih, Nat.pow_succ, Nat.add_assoc start a b]
    have e : bits data start a * (2 ^ b * 2) = 2 * (bits data start a * 2 ^ b) := by
      rw [Nat.mul_comm (2 ^ b) 2, Nat.mul_left_comm]
    rw [e]
    omega

/-- The eight bits of byte `k` are the byte. -/
theorem bits_byte (data : Bytes) (k : ℕ) : bits data (8 * k) 8 = (data.getD k 0).toNat := by
  have hlt := (data.getD k 0).toNat_lt
  have e : ∀ j, j < 8 → (8 * k + j) / 8 = k ∧ (8 * k + j) % 8 = j := by intro j hj; omega
  show bits data (8 * k) (0 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) = _
  simp only [bits_succ, bits_zero, bit, e 0, e 1, e 2, e 3, e 4, e 5, e 6, e 7, Nat.reduceLT,
    Nat.zero_add, Nat.reduceAdd, Nat.reduceSub, Nat.reducePow]
  generalize (data.getD k 0).toNat = b at hlt ⊢
  have h1 := Nat.div_add_mod b 2
  have h2 := Nat.div_add_mod (b / 2) 2
  have h3 := Nat.div_add_mod (b / 4) 2
  have h4 := Nat.div_add_mod (b / 8) 2
  have h5 := Nat.div_add_mod (b / 16) 2
  have h6 := Nat.div_add_mod (b / 32) 2
  have h7 := Nat.div_add_mod (b / 64) 2
  have h8 := Nat.div_add_mod (b / 128) 2
  simp only [Nat.div_div_eq_div_mul, Nat.reduceMul] at h1 h2 h3 h4 h5 h6 h7 h8
  have h9 : b / 256 = 0 := by omega
  rw [h9] at h8
  omega

/-! ## Digits and FORS indices -/

/-- A digit is below `w = 8`: three bits. -/
theorem digit_lt (G : Node) (i : ℕ) : digit G i < 8 := bits_lt _ _ 3

/-- A digit is at most 7, the number of steps of a chain. -/
theorem digit_le (G : Node) (i : ℕ) : digit G i ≤ chainSteps :=
  Nat.le_of_lt_succ (digit_lt G i)

/-- Digit `i` in terms of its three bits, the bits `1 + 3i`, `2 + 3i` and `3 + 3i` of the
node. -/
theorem digit_eq_bits (G : Node) (i : ℕ) :
    digit G i = 4 * bit G.toArray (1 + 3 * i) + 2 * bit G.toArray (1 + 3 * i + 1) +
      bit G.toArray (1 + 3 * i + 2) := by
  show bits G.toArray (1 + 3 * i) 3 = _
  simp only [bits, List.range_succ, List.range_zero, List.nil_append, List.cons_append,
    List.foldl_cons, List.foldl_nil, Nat.add_zero]
  omega

/-- Entry `i` of `digits` is `digit i`, for an index that is a number. -/
theorem getElem_digits (G : Node) (i : ℕ) (h : i < 53) : (digits G)[i] = digit G i := by
  simp [digits]

/-- Entry `i` of `digits` is `digit i`, for an index in `Fin 53`. -/
@[simp]
theorem digits_getElem (G : Node) (i : Fin 53) : (digits G)[i] = digit G i :=
  getElem_digits G i i.isLt

/-- The sum of the digit vector as a sum over `Fin 53`. -/
theorem digits_sum (G : Node) : (digits G).sum = ∑ i : Fin 53, digit G i := by
  rw [← Vector.sum_toList, digits, Vector.toList_ofFn, List.sum_ofFn]

/-- The leading bit is zero exactly when bit 0 of the node is 0. -/
theorem isLeadingBitZero_iff (G : Node) : isLeadingBitZero G = true ↔ bit G.toArray 0 = 0 := by
  simp [isLeadingBitZero, leadingZeroBits, bits_succ, bits_zero]

/-- Each FORS index is below `2^10`: it selects a leaf of its FORS tree. -/
theorem forsIndices_lt (D : Vector UInt8 64) (t : Fin 18) :
    (forsIndices D)[t] < 2 ^ forsHeight := by
  simp only [forsIndices, Fin.getElem_fin, Vector.getElem_ofFn]
  exact bits_lt _ _ _

/-! ## The bits determine the node -/

/-- A byte is determined by its eight bits. -/
theorem byte_eq_of_bits (x y : UInt8)
    (h : ∀ b, b < 8 → x.toNat / 2 ^ (7 - b) % 2 = y.toNat / 2 ^ (7 - b) % 2) : x = y := by
  apply UInt8.toNat_inj.mp
  have hx := x.toNat_lt
  have hy := y.toNat_lt
  have h0 := h 0 (by decide)
  have h1 := h 1 (by decide)
  have h2 := h 2 (by decide)
  have h3 := h 3 (by decide)
  have h4 := h 4 (by decide)
  have h5 := h 5 (by decide)
  have h6 := h 6 (by decide)
  have h7 := h 7 (by decide)
  simp only [Nat.reduceSub, Nat.reducePow] at h0 h1 h2 h3 h4 h5 h6 h7
  omega

/-- Bit `8j + b` of a node is bit `b` of its byte `j`, most significant first. -/
theorem bit_node (G : Node) (j b : ℕ) (hj : j < 20) (hb : b < 8) :
    bit G.toArray (8 * j + b) = G[j].toNat / 2 ^ (7 - b) % 2 := by
  have h1 : (8 * j + b) / 8 = j := by omega
  have h2 : (8 * j + b) % 8 = b := by omega
  simp [bit, h1, h2, hj]

/-- A node is determined by its 160 bits. -/
theorem node_eq_of_bits (G G' : Node) (h : ∀ n, n < 160 → bit G.toArray n = bit G'.toArray n) :
    G = G' := by
  apply Vector.ext
  intro j hj
  apply byte_eq_of_bits
  intro b hb
  rw [← bit_node G j b hj hb, ← bit_node G' j b hj hb]
  exact h _ (by omega)

/-- The leading bit and the 53 digits determine the node: they are all 160 bits of it. -/
theorem eq_of_bit0_digits {G G' : Node} (h0 : bit G.toArray 0 = bit G'.toArray 0)
    (h : digits G = digits G') : G = G' := by
  apply node_eq_of_bits
  intro n hn
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · exact h0
  · have hi : (n - 1) / 3 < 53 := by omega
    have hdi : digit G ((n - 1) / 3) = digit G' ((n - 1) / 3) := by
      rw [← getElem_digits G _ hi, ← getElem_digits G' _ hi, h]
    rw [digit_eq_bits, digit_eq_bits] at hdi
    have a1 := bit_lt G.toArray (1 + 3 * ((n - 1) / 3))
    have a2 := bit_lt G.toArray (1 + 3 * ((n - 1) / 3) + 1)
    have a3 := bit_lt G.toArray (1 + 3 * ((n - 1) / 3) + 2)
    have b1 := bit_lt G'.toArray (1 + 3 * ((n - 1) / 3))
    have b2 := bit_lt G'.toArray (1 + 3 * ((n - 1) / 3) + 1)
    have b3 := bit_lt G'.toArray (1 + 3 * ((n - 1) / 3) + 2)
    have hcases : n = 1 + 3 * ((n - 1) / 3) ∨ n = 1 + 3 * ((n - 1) / 3) + 1 ∨
        n = 1 + 3 * ((n - 1) / 3) + 2 := by omega
    rcases hcases with hn | hn | hn <;> rw [hn] <;> omega

/-- Two digit hashes with a zero leading bit and the same 53 digits are equal. -/
theorem eq_of_digits_eq (G G' : Node) (hG : isLeadingBitZero G = true)
    (hG' : isLeadingBitZero G' = true) (hd : digits G = digits G') : G = G' :=
  eq_of_bit0_digits
    (((isLeadingBitZero_iff G).mp hG).trans ((isLeadingBitZero_iff G').mp hG').symm) hd

/-! ## Qualifying digit hashes -/

/-- The leading-bit condition of a qualifying digit hash. -/
theorem isLeadingBitZero_of_qualifies {G : Node} (h : qualifies G = true) :
    isLeadingBitZero G = true := by
  simp only [qualifies, Bool.and_eq_true] at h
  exact h.1

/-- The digit-sum condition of a qualifying digit hash. -/
theorem sum_digits_of_qualifies {G : Node} (h : qualifies G = true) :
    (digits G).toList.sum = digitSum := by
  simp only [qualifies, Bool.and_eq_true, beq_iff_eq] at h
  rw [Vector.sum_toList]
  exact h.2

end BonsaiProof.Scheme
