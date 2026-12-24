import BonsaiProof.Compression.ProofGames

/-!
# The blocks of an input and the initial chaining values

Deterministic facts about the blocks of an input of BLAKE2 and about the initial chaining values
of the scheme.

- `bb_lt_b`: a block of BLAKE2b is shorter than the range of the counter.
- `blocks_keyed`, `length_blocks_unkeyed`: the blocks of a keyed input, and the number of blocks
  of an unkeyed one.
- `blocks_inj`: a key of at most `bb` bytes and its message are determined by the key length,
  the blocks and the final counter.
- `initB_injOn`, `initS_injOn`: the six initial chaining values of BLAKE2b-512 and the two of
  BLAKE2s-256 in the scheme are distinct.
-/

open OracleSpec OracleComp ENNReal

namespace BonsaiProof.Compression

open BonsaiSpec BonsaiSpec.Scheme BonsaiSpec.Concrete.Blake2 BonsaiSpec.Security
  BonsaiSpec.Security.Compression
open BonsaiSpec.Concrete.Blake2.Word (w ofNat toUInt8 wordLE)

/-- A BLAKE2b block is shorter than the range of the BLAKE2b counter. -/
theorem bb_lt_b : bb UInt64 < 2 ^ (2 * w UInt64) := by decide

section A
variable {W : Type} [Word W] [LEWord W] [DecidableEq W]

/-- Two numbers within `N < M` of each other with one residue modulo `M` are equal. -/
theorem eq_of_mod_eq_of_le {a b N M : ℕ} (hab : a ≤ b + N) (hba : b ≤ a + N) (hN : N < M)
    (h : a % M = b % M) : a = b := by
  rcases le_total a b with hle | hle
  · have hd : M ∣ b - a := Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq h.symm)
    have := Nat.eq_zero_of_dvd_of_lt hd (by omega)
    omega
  · have hd : M ∣ a - b := Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq h)
    have := Nat.eq_zero_of_dvd_of_lt hd (by omega)
    omega

/-- Two numbers with one ceiling of their quotient by `b > 0` differ by at most `b`. -/
theorem le_of_ceil_eq {x y b : ℕ} (hb : 0 < b) (h : (x + b - 1) / b = (y + b - 1) / b) :
    x ≤ y + b := by
  have hx := Nat.div_add_mod (x + b - 1) b
  have hy := Nat.div_add_mod (y + b - 1) b
  have := Nat.mod_lt (x + b - 1) hb
  have := Nat.mod_lt (y + b - 1) hb
  rw [h] at hx
  omega

omit [LEWord W] [DecidableEq W] in
/-- The counters of two byte offsets are equal only if the offsets agree modulo `2 ^ (2w)`. -/
theorem mod_eq_of_counter_eq {a b : ℕ} (h : counter (W := W) a = counter b) :
    a % 2 ^ (2 * w W) = b % 2 ^ (2 * w W) := by
  simpa [counter] using congrArg Fin.val h

omit [LEWord W] [DecidableEq W] in
/-- The blocks of a keyed input: the key block and the message blocks. -/
theorem blocks_keyed {key msg : Array UInt8} (hk : key.size ≠ 0) :
    (blocks key msg : List (Vector W 16)) = block key 0 ::
      (List.range ((msg.size + bb W - 1) / bb W)).map fun i => block msg (i * bb W) := by
  simp [blocks, hk]

omit [LEWord W] [DecidableEq W] in
/-- The number of unkeyed blocks. -/
theorem length_blocks_unkeyed (msg : Array UInt8) :
    (blocks #[] msg : List (Vector W 16)).length =
      if msg.size = 0 then 1 else (msg.size + bb W - 1) / bb W := by
  by_cases h : msg.size = 0 <;> simp [blocks, h]

omit [DecidableEq W] in
/-- Two messages with one sequence of unkeyed blocks differ in length by at most `bb`. -/
theorem size_le_of_blocks_eq {x y : Array UInt8}
    (h : (blocks #[] x : List (Vector W 16)) = blocks #[] y) : x.size ≤ y.size + bb W := by
  have hl := congrArg List.length h
  rw [length_blocks_unkeyed, length_blocks_unkeyed] at hl
  have hb : 0 < bb W := by
    have := (LEWord.pos : 0 < wb W)
    show 0 < 16 * wb W
    omega
  by_cases hx : x.size = 0
  · omega
  by_cases hy : y.size = 0
  · simp only [hx, hy, ↓reduceIte] at hl
    have := Nat.lt_div_mul_add (a := x.size + bb W - 1) hb
    rw [show (x.size + bb W - 1) / bb W = 1 from hl] at this
    omega
  · simp only [hx, hy, ↓reduceIte] at hl
    exact le_of_ceil_eq hb hl

omit [DecidableEq W] in
/-- A key of at most `bb` bytes and its message are determined by the key length, the blocks and
the final counter, for a word type whose block is shorter than the counter's range. -/
theorem blocks_inj (hbb : bb W < 2 ^ (2 * w W)) {key key' msg msg' : Array UInt8}
    (hk : key.size = key'.size) (hkb : key.size ≤ bb W)
    (hb : (blocks key msg : List (Vector W 16)) = blocks key' msg')
    (hc : counter (W := W) (if key.size = 0 then msg.size else msg.size + bb W) =
      counter (if key.size = 0 then msg'.size else msg'.size + bb W)) :
    key = key' ∧ msg = msg' := by
  have hc := mod_eq_of_counter_eq hc
  by_cases hk0 : key.size = 0
  · have e : key = #[] := Array.eq_empty_of_size_eq_zero hk0
    have e' : key' = #[] := Array.eq_empty_of_size_eq_zero (hk ▸ hk0)
    subst e e'
    simp only [hk0, ↓reduceIte] at hc
    have h1 := size_le_of_blocks_eq hb
    have h2 := size_le_of_blocks_eq hb.symm
    exact ⟨rfl, eq_of_blocks_eq (eq_of_mod_eq_of_le h1 h2 hbb hc) hb⟩
  simp only [hk0, ↓reduceIte] at hc
  rw [blocks_keyed hk0, blocks_keyed (hk ▸ hk0), List.cons.injEq] at hb
  obtain ⟨hkey, hmsg⟩ := hb
  refine ⟨Array.ext hk fun k hk1 hk2 => ?_, ?_⟩
  · have := getD_of_block_eq (o := 0) hkey (k := k) (by omega)
    simpa [Array.getD_eq_getD_getElem?, hk1, hk2] using this
  have hl := congrArg List.length hmsg
  simp only [List.length_map, List.length_range] at hl
  have hpos : 0 < bb W := by
    have := (LEWord.pos : 0 < wb W)
    show 0 < 16 * wb W
    omega
  have hs := eq_of_mod_eq_of_le (by have := le_of_ceil_eq hpos hl; omega)
    (by have := le_of_ceil_eq hpos hl.symm; omega) hbb hc
  have hs : msg.size = msg'.size := by omega
  refine eq_of_blocks_eq (W := W) hs ?_
  by_cases h0 : msg.size = 0
  · rw [Array.eq_empty_of_size_eq_zero h0,
      Array.eq_empty_of_size_eq_zero (xs := msg') (hs ▸ h0)]
  rw [blocks_unkeyed h0, blocks_unkeyed (hs ▸ h0)]
  exact hmsg

end A

/-- The six initial chaining values of BLAKE2b-512 in the scheme are distinct. -/
theorem initB_injOn {s s' : StartB} (hs : s ∈ startsB) (hs' : s' ∈ startsB)
    (h : initB s = initB s') : s = s' := by
  have hn : (startsB.map initB).Nodup := by decide
  exact List.inj_on_of_nodup_map hn hs hs' h

/-- The two initial chaining values of BLAKE2s-256 in the scheme are distinct. -/
theorem initS_injOn {p p' : StartS} (hp : p ∈ startsS) (hp' : p' ∈ startsS)
    (h : initS p = initS p') : p = p' := by
  have hn : (startsS.map initS).Nodup := by decide
  exact List.inj_on_of_nodup_map hn hp hp' h

end BonsaiProof.Compression
