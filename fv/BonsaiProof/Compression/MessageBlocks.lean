import BonsaiSpec.Concrete.Blake2
import Mathlib

/-!
# blocks determine the message

The padded blocks of RFC 7693 section 3.3 and the message length determine the message. This is
the injectivity of the map from an input to its compressions that the per-role lemmas of B6-C use
(ENC3: the map from input to block is injective).

- `LEWord`: the word reading `wordLE` of section 2.4 reads exactly the `w / 8` bytes from its
  offset, and the byte extraction of the digest (`Blake2.hash`) reads each of them back. Both
  word types are instances.
- `block_congr`, `getD_of_block_eq`: a block depends on exactly the `bb` bytes from its offset.
- `block_append_left`, `block_append_right`: the block of a concatenation inside one part.
- `blocks_unkeyed`, `eq_of_blocks_eq`: the unkeyed blocks of two messages of one length are equal
  only if the messages are.
-/

namespace BonsaiProof.Compression

open BonsaiSpec.Concrete.Blake2

open BonsaiSpec.Concrete.Blake2.Word (w ofNat toUInt8 wordLE)

/-! ## Little-endian words -/

/-- `a ||| b <<< i` is `a + 2 ^ i * b` when `a < 2 ^ i`. -/
theorem lor_shiftLeft_eq_add {a b i : ℕ} (ha : a < 2 ^ i) : a ||| b <<< i = a + 2 ^ i * b := by
  rw [Nat.lor_comm, Nat.shiftLeft_eq, mul_comm, ← Nat.two_pow_add_eq_or_of_lt ha]
  ring

/-- `x <<< i` is below `2 ^ n` for a byte `x` and `i + 8 ≤ n`. -/
theorem byte_shiftLeft_lt {x i n : ℕ} (hx : x < 2 ^ 8) (hi : i + 8 ≤ n) : x <<< i < 2 ^ n := by
  rw [Nat.shiftLeft_eq]
  calc x * 2 ^ i < 2 ^ 8 * 2 ^ i := Nat.mul_lt_mul_of_pos_right hx (by positivity)
    _ = 2 ^ (8 + i) := by rw [pow_add]
    _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) (by omega)

/-- The value of four little-endian bytes. -/
theorem toNat_le32 (b0 b1 b2 b3 : UInt8) :
    (b0.toUInt32 ||| b1.toUInt32 <<< 8 ||| b2.toUInt32 <<< 16 ||| b3.toUInt32 <<< 24).toNat =
      b0.toNat + 2 ^ 8 * b1.toNat + 2 ^ 16 * b2.toNat + 2 ^ 24 * b3.toNat := by
  have h0 := b0.toNat_lt
  have h1 := b1.toNat_lt
  have h2 := b2.toNat_lt
  have h3 := b3.toNat_lt
  simp only [UInt32.toNat_or, UInt32.toNat_shiftLeft, UInt8.toNat_toUInt32,
    show (8 : UInt32).toNat % 32 = 8 from rfl, show (16 : UInt32).toNat % 32 = 16 from rfl,
    show (24 : UInt32).toNat % 32 = 24 from rfl]
  rw [Nat.mod_eq_of_lt (byte_shiftLeft_lt h1 (by norm_num)),
    Nat.mod_eq_of_lt (byte_shiftLeft_lt h2 (by norm_num)),
    Nat.mod_eq_of_lt (byte_shiftLeft_lt h3 (by norm_num))]
  rw [lor_shiftLeft_eq_add (a := b0.toNat) (i := 8) (by omega)]
  rw [lor_shiftLeft_eq_add (a := b0.toNat + 2 ^ 8 * b1.toNat) (i := 16) (by omega)]
  rw [lor_shiftLeft_eq_add (a := b0.toNat + 2 ^ 8 * b1.toNat + 2 ^ 16 * b2.toNat) (i := 24)
    (by omega)]

/-- The value of eight little-endian bytes. -/
theorem toNat_le64 (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8) :
    (b0.toUInt64 ||| b1.toUInt64 <<< 8 ||| b2.toUInt64 <<< 16 ||| b3.toUInt64 <<< 24 |||
      b4.toUInt64 <<< 32 ||| b5.toUInt64 <<< 40 ||| b6.toUInt64 <<< 48 |||
      b7.toUInt64 <<< 56).toNat =
      b0.toNat + 2 ^ 8 * b1.toNat + 2 ^ 16 * b2.toNat + 2 ^ 24 * b3.toNat +
        2 ^ 32 * b4.toNat + 2 ^ 40 * b5.toNat + 2 ^ 48 * b6.toNat + 2 ^ 56 * b7.toNat := by
  have h0 := b0.toNat_lt
  have h1 := b1.toNat_lt
  have h2 := b2.toNat_lt
  have h3 := b3.toNat_lt
  have h4 := b4.toNat_lt
  have h5 := b5.toNat_lt
  have h6 := b6.toNat_lt
  have h7 := b7.toNat_lt
  simp only [UInt64.toNat_or, UInt64.toNat_shiftLeft, UInt8.toNat_toUInt64,
    show (8 : UInt64).toNat % 64 = 8 from rfl, show (16 : UInt64).toNat % 64 = 16 from rfl,
    show (24 : UInt64).toNat % 64 = 24 from rfl, show (32 : UInt64).toNat % 64 = 32 from rfl,
    show (40 : UInt64).toNat % 64 = 40 from rfl, show (48 : UInt64).toNat % 64 = 48 from rfl,
    show (56 : UInt64).toNat % 64 = 56 from rfl]
  rw [Nat.mod_eq_of_lt (byte_shiftLeft_lt h1 (by norm_num)),
    Nat.mod_eq_of_lt (byte_shiftLeft_lt h2 (by norm_num)),
    Nat.mod_eq_of_lt (byte_shiftLeft_lt h3 (by norm_num)),
    Nat.mod_eq_of_lt (byte_shiftLeft_lt h4 (by norm_num)),
    Nat.mod_eq_of_lt (byte_shiftLeft_lt h5 (by norm_num)),
    Nat.mod_eq_of_lt (byte_shiftLeft_lt h6 (by norm_num)),
    Nat.mod_eq_of_lt (byte_shiftLeft_lt h7 (by norm_num))]
  rw [lor_shiftLeft_eq_add (a := b0.toNat) (i := 8) (by omega)]
  rw [lor_shiftLeft_eq_add (a := b0.toNat + 2 ^ 8 * b1.toNat) (i := 16) (by omega)]
  rw [lor_shiftLeft_eq_add (a := b0.toNat + 2 ^ 8 * b1.toNat + 2 ^ 16 * b2.toNat) (i := 24)
    (by omega)]
  rw [lor_shiftLeft_eq_add
    (a := b0.toNat + 2 ^ 8 * b1.toNat + 2 ^ 16 * b2.toNat + 2 ^ 24 * b3.toNat) (i := 32)
    (by omega)]
  rw [lor_shiftLeft_eq_add
    (a := b0.toNat + 2 ^ 8 * b1.toNat + 2 ^ 16 * b2.toNat + 2 ^ 24 * b3.toNat +
      2 ^ 32 * b4.toNat) (i := 40) (by omega)]
  rw [lor_shiftLeft_eq_add
    (a := b0.toNat + 2 ^ 8 * b1.toNat + 2 ^ 16 * b2.toNat + 2 ^ 24 * b3.toNat +
      2 ^ 32 * b4.toNat + 2 ^ 40 * b5.toNat) (i := 48) (by omega)]
  rw [lor_shiftLeft_eq_add
    (a := b0.toNat + 2 ^ 8 * b1.toNat + 2 ^ 16 * b2.toNat + 2 ^ 24 * b3.toNat +
      2 ^ 32 * b4.toNat + 2 ^ 40 * b5.toNat + 2 ^ 48 * b6.toNat) (i := 56) (by omega)]

/-- Byte `j` of four little-endian bytes. -/
theorem byte_le32 (b0 b1 b2 b3 : UInt8) {j : ℕ} (hj : j < 4) :
    UInt32.toUInt8 ((b0.toUInt32 ||| b1.toUInt32 <<< 8 ||| b2.toUInt32 <<< 16 |||
      b3.toUInt32 <<< 24) >>> UInt32.ofNat (8 * j)) = [b0, b1, b2, b3].getD j 0 := by
  apply UInt8.toNat_inj.mp
  have h0 := b0.toNat_lt
  have h1 := b1.toNat_lt
  have h2 := b2.toNat_lt
  have h3 := b3.toNat_lt
  simp only [UInt32.toNat_toUInt8, UInt32.toNat_shiftRight, toNat_le32]
  interval_cases j <;> simp <;> omega

/-- Byte `j` of eight little-endian bytes. -/
theorem byte_le64 (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8) {j : ℕ} (hj : j < 8) :
    UInt64.toUInt8 ((b0.toUInt64 ||| b1.toUInt64 <<< 8 ||| b2.toUInt64 <<< 16 |||
      b3.toUInt64 <<< 24 ||| b4.toUInt64 <<< 32 ||| b5.toUInt64 <<< 40 |||
      b6.toUInt64 <<< 48 ||| b7.toUInt64 <<< 56) >>> UInt64.ofNat (8 * j)) =
      [b0, b1, b2, b3, b4, b5, b6, b7].getD j 0 := by
  apply UInt8.toNat_inj.mp
  have h0 := b0.toNat_lt
  have h1 := b1.toNat_lt
  have h2 := b2.toNat_lt
  have h3 := b3.toNat_lt
  have h4 := b4.toNat_lt
  have h5 := b5.toNat_lt
  have h6 := b6.toNat_lt
  have h7 := b7.toNat_lt
  simp only [UInt64.toNat_toUInt8, UInt64.toNat_shiftRight, toNat_le64]
  interval_cases j <;> simp <;> omega

/-- A word type whose word reading `wordLE` (section 2.4) reads exactly the `w / 8` bytes from its
offset, each of which the byte extraction of `Blake2.hash` reads back. -/
class LEWord (W : Type) [Word W] : Prop where
  /-- A word has at least one byte. -/
  pos : 0 < wb W
  /-- `wordLE` reads only the bytes `o .. o + w / 8 - 1`. -/
  congr : ∀ (x y : Array UInt8) (o o' : ℕ),
    (∀ j < wb W, x.getD (o + j) 0 = y.getD (o' + j) 0) → (wordLE x o : W) = wordLE y o'
  /-- Byte `j` of the word is byte `o + j` of the input. -/
  byte : ∀ (x : Array UInt8) (o j : ℕ), j < wb W →
    toUInt8 ((wordLE x o : W) >>> ofNat (8 * j)) = x.getD (o + j) 0

instance : LEWord UInt32 where
  pos := by decide
  congr x y o o' h := by
    simp only [Word.wordLE]
    rw [h 0 (by decide), h 1 (by decide), h 2 (by decide), h 3 (by decide)]
  byte x o j hj := by
    change j < 4 at hj
    simp only [Word.wordLE, Word.toUInt8, Word.ofNat]
    rw [byte_le32 _ _ _ _ hj]
    interval_cases j <;> rfl

instance : LEWord UInt64 where
  pos := by decide
  congr x y o o' h := by
    simp only [Word.wordLE]
    rw [h 0 (by decide), h 1 (by decide), h 2 (by decide), h 3 (by decide), h 4 (by decide),
      h 5 (by decide), h 6 (by decide), h 7 (by decide)]
  byte x o j hj := by
    change j < 8 at hj
    simp only [Word.wordLE, Word.toUInt8, Word.ofNat]
    rw [byte_le64 _ _ _ _ _ _ _ _ hj]
    interval_cases j <;> rfl

/-! ## Blocks -/

variable {W : Type} [Word W] [LEWord W]

/-- A block depends only on the `bb` bytes from its offset. -/
theorem block_congr {x y : Array UInt8} {o o' : ℕ}
    (h : ∀ k < bb W, x.getD (o + k) 0 = y.getD (o' + k) 0) :
    (block x o : Vector W 16) = block y o' := by
  unfold block
  ext i hi
  simp only [Vector.getElem_map, Vector.getElem_range]
  apply LEWord.congr
  intro j hj
  have hk : i * wb W + j < bb W := by
    show i * wb W + j < 16 * wb W
    nlinarith
  simpa [Nat.add_assoc] using h (i * wb W + j) hk

/-- Equal blocks have equal bytes: the bytes of a block are read back from its words. -/
theorem getD_of_block_eq {x y : Array UInt8} {o : ℕ} (h : (block x o : Vector W 16) = block y o)
    {k : ℕ} (hk : k < bb W) : x.getD (o + k) 0 = y.getD (o + k) 0 := by
  have hw : 0 < wb W := LEWord.pos
  have hi : k / wb W < 16 := by
    rw [Nat.div_lt_iff_lt_mul hw]
    simpa [bb, mul_comm] using hk
  have hj : k % wb W < wb W := Nat.mod_lt _ hw
  have hc := congrArg (fun v : Vector W 16 => toUInt8 (v[k / wb W] >>> ofNat (8 * (k % wb W)))) h
  simp only [block, Vector.getElem_map, Vector.getElem_range] at hc
  rw [LEWord.byte _ _ _ hj, LEWord.byte _ _ _ hj] at hc
  have he : o + k / wb W * wb W + k % wb W = o + k := by
    have := Nat.div_add_mod k (wb W)
    rw [mul_comm] at this
    omega
  rwa [he] at hc

/-- The block at an offset inside the left part of a concatenation. -/
theorem block_append_left (x y : Array UInt8) {o : ℕ} (h : o + bb W ≤ x.size) :
    (block (x ++ y) o : Vector W 16) = block x o :=
  block_congr (x := x ++ y) (y := x) fun k hk => by
    rw [Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?,
      Array.getElem?_append_left (by omega)]

/-- The block at an offset in the right part of a concatenation. -/
theorem block_append_right (x y : Array UInt8) (o : ℕ) :
    (block (x ++ y) (x.size + o) : Vector W 16) = block y o :=
  block_congr (x := x ++ y) (y := y) fun k _ => by
    have e : (x ++ y)[x.size + o + k]? = y[o + k]? := by
      rw [Array.getElem?_append_right (by omega)]
      congr 1
      omega
    rw [Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?, e]

omit [LEWord W] in
/-- The unkeyed blocks of a nonempty message: the blocks at the offsets `i * bb`, for
`i < ceil(ll / bb)`. -/
theorem blocks_unkeyed {msg : Array UInt8} (h : msg.size ≠ 0) :
    (blocks #[] msg : List (Vector W 16)) =
      (List.range ((msg.size + bb W - 1) / bb W)).map fun i => block msg (i * bb W) := by
  simp [blocks, h]

/-- **Blocks determine the message.** Two messages of one length with the same unkeyed blocks are
equal. -/
theorem eq_of_blocks_eq {x y : Array UInt8} (hs : x.size = y.size)
    (h : (blocks #[] x : List (Vector W 16)) = blocks #[] y) : x = y := by
  have hb : 0 < bb W := by
    have := (LEWord.pos : 0 < wb W)
    show 0 < 16 * wb W
    omega
  by_cases h0 : x.size = 0
  · rw [Array.eq_empty_of_size_eq_zero (xs := x) h0,
      Array.eq_empty_of_size_eq_zero (xs := y) (hs ▸ h0)]
  rw [blocks_unkeyed h0, blocks_unkeyed (hs ▸ h0), hs] at h
  apply Array.ext hs
  intro k hk _
  have hi : k / bb W < (y.size + bb W - 1) / bb W := by
    rw [Nat.lt_div_iff_mul_lt hb]
    have := Nat.div_mul_le_self k (bb W)
    omega
  have hblk : (block x (k / bb W * bb W) : Vector W 16) = block y (k / bb W * bb W) := by
    have := congrArg (fun l => l[k / bb W]?) h
    simpa [hi] using this
  have := getD_of_block_eq hblk (Nat.mod_lt k hb)
  have he : k / bb W * bb W + k % bb W = k := by
    have := Nat.div_add_mod k (bb W)
    rw [mul_comm] at this
    omega
  rw [he] at this
  simpa [Array.getD_eq_getD_getElem?, hk, hs ▸ hk] using this

end BonsaiProof.Compression
