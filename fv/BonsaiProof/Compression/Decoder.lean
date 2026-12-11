import BonsaiProof.Compression.ProofGames

/-!
# The decoder of the simulator

Deterministic facts about the decoder `decodeFinal` of the simulator, about `pointB`, and about
the initial chaining values of the scheme.

- `bb_lt_s`, `bb_lt_b`: a block of either word type is shorter than the range of the counter.
- `decodeFinal_sound`: a decoded key and message have the key length, the blocks and the final
  counter of the query.
- `blocks_inj`: a key of at most `bb` bytes and its message are determined by the key length,
  the blocks and the final counter.
- `decodeFinal_complete`: the decoder reads back every key of at most `bb` bytes and its message
  from their blocks and final counter.
- `keyMsg`, `pointB_keyMsg`, `pointB_eq_some`: `pointB` is the inverse of `keyMsg` and `startOf`
  on the points of BLAKE2b.
- `initB_injOn`, `initS_injOn`: the six initial chaining values of BLAKE2b-512 and the two of
  BLAKE2s-256 in the scheme are distinct.
-/

open OracleSpec OracleComp ENNReal

namespace BonsaiProof.Compression

open BonsaiSpec BonsaiSpec.Scheme BonsaiSpec.Concrete.Blake2 BonsaiSpec.Security
  BonsaiSpec.Security.Compression
open BonsaiSpec.Concrete.Blake2.Word (w ofNat toUInt8 wordLE)

/-- A BLAKE2s block is shorter than the range of the BLAKE2s counter. -/
theorem bb_lt_s : bb UInt32 < 2 ^ (2 * w UInt32) := by decide

/-- A BLAKE2b block is shorter than the range of the BLAKE2b counter. -/
theorem bb_lt_b : bb UInt64 < 2 ^ (2 * w UInt64) := by decide

section A
variable {W : Type} [Word W] [LEWord W] [DecidableEq W]

omit [LEWord W] in
/-- A key and a message that `decodeFinal` decodes have the key length `kk`, the blocks `P`
followed by `m`, and the final counter `t`. -/
theorem decodeFinal_sound {kk : ℕ} {P : List (Vector W 16)} {m : Vector W 16}
    {t : Fin (2 ^ (2 * w W))} {key msg : Array UInt8}
    (h : decodeFinal kk P m t = some (key, msg)) :
    key.size = kk ∧ (blocks key msg : List (Vector W 16)) = P ++ [m] ∧
      counter (W := W) (if kk = 0 then msg.size else msg.size + bb W) = t := by
  simp only [decodeFinal] at h
  obtain ⟨r, -, hr⟩ := List.exists_of_findSome?_eq_some h
  rw [Option.ite_none_right_eq_some, Option.some.injEq, Prod.mk.injEq] at hr
  obtain ⟨hc, rfl, rfl⟩ := hr
  exact hc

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

/-- The first candidate that a search finds is the unique one it accepts. -/
theorem findSome?_eq_some_of {α β : Type} {l : List α} {f : α → Option β} {a : α} {b : β}
    (ha : a ∈ l) (hfa : f a = some b) (hu : ∀ a ∈ l, ∀ c, f a = some c → c = b) :
    l.findSome? f = some b := by
  induction l with
  | nil => simp at ha
  | cons x l ih =>
    cases h : f x with
    | some c => simp only [List.findSome?_cons, h, hu x (by simp) c h]
    | none =>
      have hax : a ≠ x := by
        rintro rfl
        rw [h] at hfa
        cases hfa
      simp only [List.findSome?_cons, h]
      exact ih (List.mem_of_ne_of_mem hax ha) fun a ha' => hu a (List.mem_cons_of_mem _ ha')

/-- A fold of concatenations is its start followed by the fold from the empty array. -/
theorem foldl_append_eq {α : Type} (acc : Array α) (L : List (Array α)) :
    L.foldl (· ++ ·) acc = acc ++ L.foldl (· ++ ·) #[] := by
  induction L generalizing acc with
  | nil => simp
  | cons x L ih =>
    rw [List.foldl_cons, List.foldl_cons, ih (acc ++ x), ih (#[] ++ x), Array.empty_append,
      Array.append_assoc]

omit [DecidableEq W] in
/-- The bytes of a block are the `bb` bytes from its offset, zero past the end. -/
theorem blockBytes_block (x : Array UInt8) (o : ℕ) :
    blockBytes (block x o : Vector W 16) = Array.ofFn (n := bb W) fun j => x.getD (o + j) 0 := by
  have hw : 0 < wb W := LEWord.pos
  apply Array.ext (by simp [blockBytes])
  intro j hj _
  simp only [blockBytes, Array.size_map, Array.size_range] at hj
  have hi : j / wb W < 16 := by
    rw [Nat.div_lt_iff_lt_mul hw]
    simpa [bb, mul_comm] using hj
  have he : o + j / wb W * wb W + j % wb W = o + j := by
    have := Nat.div_add_mod j (wb W)
    rw [mul_comm] at this
    omega
  simp [blockBytes, block, Array.getD, hi, LEWord.byte _ _ _ (Nat.mod_lt j hw), he]

omit [DecidableEq W] in
/-- The bytes of the first `n` blocks of `x` are the first `n * bb` bytes of `x`, zero past the
end. -/
theorem foldl_blockBytes (x : Array UInt8) (n : ℕ) :
    (((List.range n).map fun i => (block x (i * bb W) : Vector W 16)).map blockBytes).foldl
      (· ++ ·) #[] = Array.ofFn (n := n * bb W) fun k => x.getD k 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.map_append, List.foldl_append, ih]
    simp only [List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil, blockBytes_block]
    apply Array.ext (by simp [Nat.succ_mul])
    intro k hk _
    simp only [Array.size_append, Array.size_ofFn] at hk
    by_cases hkn : k < n * bb W
    · rw [Array.getElem_append_left (by simpa using hkn)]
      simp
    · rw [Array.getElem_append_right (by simpa using hkn)]
      simp only [Array.getElem_ofFn, Array.size_ofFn]
      congr 1
      omega

/-- The bytes of `x`, padded to `N` bytes, are read back between `A` and `C`. -/
theorem extract_pad (A C x : Array UInt8) {N : ℕ} (h : x.size ≤ N) :
    (A ++ (Array.ofFn (n := N) fun k => x.getD k 0) ++ C).extract A.size (A.size + x.size) = x := by
  apply Array.ext (by simp; omega)
  intro k hk _
  simp only [Array.size_extract, Array.size_append, Array.size_ofFn] at hk
  rw [Array.getElem_extract, Array.getElem_append_left (by simp; omega),
    Array.getElem_append_right (by simp)]
  simp [Array.getD, show k < x.size by omega]

/-- `decodeFinal` reads back a key of at most `bb` bytes and its message from their blocks and
their final counter, for a word type whose block is shorter than the counter's range. The
candidate that ends at the last message byte is the key and the message, and every accepted
candidate equals them by `blocks_inj`. -/
theorem decodeFinal_complete (hbb : bb W < 2 ^ (2 * w W)) {key msg : Array UInt8}
    (hkb : key.size ≤ bb W) {P : List (Vector W 16)} {m : Vector W 16}
    (hd : (blocks key msg : List (Vector W 16)) = P ++ [m]) :
    decodeFinal key.size P m
      (counter (W := W) (if key.size = 0 then msg.size else msg.size + bb W)) =
        some (key, msg) := by
  simp only [decodeFinal]
  rw [← hd]
  have hpos : 0 < bb W := by
    have := (LEWord.pos : 0 < wb W)
    show 0 < 16 * wb W
    omega
  generalize hBase : bb W * (((blocks key msg : List (Vector W 16)).length -
    if key.size = 0 then 0 else 1) - 1) = base
  generalize hB : List.foldl (fun x1 x2 => x1 ++ x2) #[]
    (List.map blockBytes (blocks key msg : List (Vector W 16))) = B
  generalize hS : (if key.size = 0 then 0 else bb W) = start
  -- the number of message blocks
  have hdm := Nat.div_add_mod (msg.size + bb W - 1) (bb W)
  have hmod := Nat.mod_lt (msg.size + bb W - 1) hpos
  generalize hn : (msg.size + bb W - 1) / bb W = n at hdm
  have hsub : bb W * (n - 1) = bb W * n - bb W := Nat.mul_sub_one _ _
  have hfacts : B.extract 0 key.size = key ∧ B.extract start (start + msg.size) = msg ∧
      base ≤ msg.size ∧ msg.size - base ≤ bb W := by
    by_cases hk0 : key.size = 0
    · obtain rfl : key = #[] := Array.eq_empty_of_size_eq_zero hk0
      simp only [Array.size_empty, ↓reduceIte] at hS hBase
      subst hS
      by_cases hm0 : msg.size = 0
      · obtain rfl : msg = #[] := Array.eq_empty_of_size_eq_zero hm0
        simp [blocks] at hBase
        subst hBase
        simp
      rw [blocks_unkeyed hm0, hn, foldl_blockBytes] at hB
      rw [blocks_unkeyed hm0, hn] at hBase
      simp only [List.length_map, List.length_range, Nat.sub_zero] at hBase
      subst hB hBase
      refine ⟨by simp, ?_, ?_, ?_⟩
      · simpa using extract_pad #[] #[] msg (N := n * bb W) (by rw [Nat.mul_comm]; omega)
      · rw [hsub]
        omega
      · rw [hsub]
        omega
    · simp only [hk0, ↓reduceIte] at hS hBase
      subst hS
      rw [blocks_keyed hk0, hn] at hB hBase
      simp only [List.length_cons, List.length_map, List.length_range, Nat.add_sub_cancel]
        at hBase
      subst hBase
      rw [List.map_cons, List.foldl_cons, foldl_append_eq, foldl_blockBytes, Array.empty_append,
        blockBytes_block] at hB
      subst hB
      refine ⟨?_, ?_, ?_, ?_⟩
      · simpa using extract_pad #[] (Array.ofFn (n := n * bb W) fun k => msg.getD k 0) key
          (N := bb W) hkb
      · simpa using extract_pad (Array.ofFn (n := bb W) fun j => key.getD (0 + j) 0) #[] msg
          (N := n * bb W) (by rw [Nat.mul_comm]; omega)
      · rw [hsub]
        omega
      · rw [hsub]
        omega
  obtain ⟨hK, hM, hb1, hb2⟩ := hfacts
  refine findSome?_eq_some_of (a := msg.size - base) (List.mem_range.2 (by omega)) ?_ ?_
  · rw [show start + base + (msg.size - base) = start + msg.size by omega, hK, hM]
    simp
  · intro r _ c hc
    rw [Option.ite_none_right_eq_some, Option.some.injEq] at hc
    obtain ⟨⟨-, hbl, hct⟩, rfl⟩ := hc
    rw [hK] at hbl
    rw [hK, (blocks_inj hbb rfl hkb hbl.symm hct.symm).2]

end A

/-- The key and the message of a point. -/
def keyMsg : Point → Array UInt8 × Array UInt8
  | .blake2s _ msg => (#[], msg)
  | .blake2b _ msg => (#[], msg)
  | .blake2bKey40 key _ msg => (key.toArray, msg)
  | .blake2bKey20 key _ msg => (key.toArray, msg)

/-- `pointB` maps the personalization, the key and the message of a BLAKE2b point back to the
point. -/
theorem pointB_keyMsg {p : Point} (hp : ∀ person msg, p ≠ .blake2s person msg) :
    pointB (startOf p).2 (keyMsg p).1 (keyMsg p).2 = some p := by
  cases p with
  | blake2s person msg => exact absurd rfl (hp person msg)
  | blake2b person msg => simp [keyMsg, pointB, startOf]
  | blake2bKey40 key person msg => simp [keyMsg, pointB, startOf]
  | blake2bKey20 key person msg => simp [keyMsg, pointB, startOf]

/-- The key length of the start of a point is the length of its key. -/
theorem startOf_fst (p : Point) : (startOf p).1 = (keyMsg p).1.size := by
  cases p <;> simp [startOf, keyMsg]

/-- A point that `pointB` returns is a BLAKE2b point with the given personalization, key and
message, and the key has 0, 20 or 40 bytes. -/
theorem pointB_eq_some {person : Vector UInt8 16} {key msg : Array UInt8} {p : Point}
    (h : pointB person key msg = some p) :
    keyMsg p = (key, msg) ∧ (∀ person' m, p ≠ .blake2s person' m) ∧
      startOf p = (key.size, person) := by
  unfold pointB at h
  split_ifs at h with h0 h40 h20 <;> cases h
  · simp [keyMsg, startOf, Array.eq_empty_of_size_eq_zero h0]
  · simp [keyMsg, startOf, h40]
  · simp [keyMsg, startOf, h20]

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
