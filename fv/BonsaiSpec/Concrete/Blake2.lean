/-!
# BLAKE2

RFC 7693 BLAKE2s and BLAKE2b with a personalization, executable.

The scheme's hash primitives are BLAKE2s-256 and BLAKE2b-512, unkeyed or keyed, each with the
default all-zero personalization or with a personalization of its own (spec section 3). This file
defines them, and three parts of the development rest on that definition:

- `Hashes.blake2` (`BonsaiSpec/Concrete/Scheme.lean`) evaluates the primitives of the specification
  with `blake2s` and `blake2b`, so the test vectors and `BonsaiSpec.Concrete` are computed with
  this file;
- the Rust verifier calls BLAKE2 through methods of `src/hash.rs` and `src/wots.rs` that Aeneas
  leaves opaque, and `fv/Extracted/FunsExternal.lean` defines each of them by this file: the
  trusted statement that those methods compute RFC 7693;
- the compression model of `BonsaiSpec/Security/Compression.lean` keeps everything here except the
  compression function `F`, which it replaces by an ideal one.

The definitions follow RFC 7693 and are generic in the word type `W`: `UInt32` gives BLAKE2s and
`UInt64` gives BLAKE2b. Each definition names the RFC section it implements.

**The personalization.** BLAKE2 XORs a parameter block of eight words into the IV before the
first compression. RFC 7693 (section 2.5) fills its first word with the digest length, the key
length and the constants of sequential hashing, and leaves the other seven words zero. The BLAKE2
specification (https://www.blake2.net/blake2.pdf, "Parameter block") names the fields of those
words; the last two words are the personalization: bytes 48 to 63 of the 64-byte block of
BLAKE2b, and bytes 24 to 31 of the 32-byte block of BLAKE2s. The functions here take the
personalization as a byte string `person`, read as those two little-endian words with zero bytes
past its end. The empty string is the all-zero personalization, and with it every function is
the function of RFC 7693. Python's `hashlib.blake2b(person=...)` and `hashlib.blake2s(person=...)`
compute the same digests. The other fields of the BLAKE2 specification (salt and tree hashing)
stay zero, as spec section 3 requires.

- `Word`: the parameters of section 2.1, the word operations of sections 2.3 and 2.4, and the IV
  of section 2.6, with one instance per variant.
- `SIGMA`: the message schedule of section 2.7.
- `G`, `round`, `F`: the mixing function (section 3.1) and the compression function
  (section 3.2). `F` is a function of the chaining value, the 16 message words, the byte counter
  `t` and the final block flag `f`, and nothing else.
- `initState`: the IV with the parameter block of section 2.5 folded in (section 3.3): the
  lengths into `h[0]` and the personalization into `h[6]` and `h[7]`.
- `blocks`: the key block and the zero-padded message as blocks of 16 words (section 3.3).
- `compressBlocks`, `BLAKE2`: the chain of compressions over the blocks (section 3.3).
- `hash`, `blake2s`, `blake2b`: the digest bytes (sections 3.3 and 2.4).

The section "Tests" at the end checks the examples of Appendices A and B and further digests
computed with Python's `hashlib`, with and without a personalization.
-/

namespace BonsaiSpec.Concrete.Blake2

/-! ## Parameters and word operations (sections 2.1, 2.3, 2.4, 2.6) -/

/-- A BLAKE2 word type: the parameters of RFC 7693 section 2.1, the initialization vector of
section 2.6, and the word operations of sections 2.3 and 2.4. Addition is modulo `2 ^ w`; `>>>`
and `<<<` on `W` are shifts by an amount below `w`. -/
class Word (W : Type) extends Add W, XorOp W, OrOp W, Complement W, ShiftLeft W, ShiftRight W where
  /-- Bits in a word. -/
  w : Nat
  /-- Rounds in `F`. -/
  r : Nat
  /-- Rotation constants of `G`. -/
  R1 : Nat
  R2 : Nat
  R3 : Nat
  R4 : Nat
  /-- Initialization vector (section 2.6). -/
  IV : Vector W 8
  /-- `x mod 2 ^ w` as a word. -/
  ofNat : Nat → W
  /-- The low 8 bits of a word. -/
  toUInt8 : W → UInt8
  /-- Section 2.4: the word whose little-endian encoding is the `w / 8` bytes of `bytes` from
  offset `o`. Bytes past the end of `bytes` read as zero. -/
  wordLE : Array UInt8 → Nat → W

/-- BLAKE2s (section 2.1): `w = 32`, `r = 10`, `(R1, R2, R3, R4) = (16, 12, 8, 7)`. The IV is
the first 32 bits of the fractional parts of the square roots of the first eight primes. -/
instance : Word UInt32 where
  w := 32
  r := 10
  R1 := 16
  R2 := 12
  R3 := 8
  R4 := 7
  IV := #v[0x6A09E667, 0xBB67AE85, 0x3C6EF372, 0xA54FF53A,
           0x510E527F, 0x9B05688C, 0x1F83D9AB, 0x5BE0CD19]
  ofNat := UInt32.ofNat
  toUInt8 := UInt32.toUInt8
  wordLE bytes o :=
    let b (k : Nat) : UInt32 := (bytes.getD (o + k) 0).toUInt32
    b 0 ||| b 1 <<< 8 ||| b 2 <<< 16 ||| b 3 <<< 24

/-- BLAKE2b (section 2.1): `w = 64`, `r = 12`, `(R1, R2, R3, R4) = (32, 24, 16, 63)`. The IV is
the first 64 bits of the fractional parts of the square roots of the first eight primes. -/
instance : Word UInt64 where
  w := 64
  r := 12
  R1 := 32
  R2 := 24
  R3 := 16
  R4 := 63
  IV := #v[0x6A09E667F3BCC908, 0xBB67AE8584CAA73B, 0x3C6EF372FE94F82B, 0xA54FF53A5F1D36F1,
           0x510E527FADE682D1, 0x9B05688C2B3E6C1F, 0x1F83D9ABFB41BD6B, 0x5BE0CD19137E2179]
  ofNat := UInt64.ofNat
  toUInt8 := UInt64.toUInt8
  wordLE bytes o :=
    let b (k : Nat) : UInt64 := (bytes.getD (o + k) 0).toUInt64
    b 0 ||| b 1 <<< 8 ||| b 2 <<< 16 ||| b 3 <<< 24 |||
      b 4 <<< 32 ||| b 5 <<< 40 ||| b 6 <<< 48 ||| b 7 <<< 56

variable {W : Type} [Word W]

open Word (w r R1 R2 R3 R4 IV ofNat toUInt8 wordLE)

/-- Bytes in a word, `w / 8`. -/
abbrev wb (W : Type) [Word W] : Nat := w W / 8

/-- Block bytes `bb` (section 2.1): 16 words, 64 for BLAKE2s and 128 for BLAKE2b. -/
abbrev bb (W : Type) [Word W] : Nat := 16 * wb W

/-- `x >>> n` of section 2.3: rotation right by `n` bits, `0 < n < w`. -/
@[inline] def rotr (x : W) (n : Nat) : W :=
  (x >>> ofNat n) ||| (x <<< ofNat (w W - n))

/-! ## Message schedule (section 2.7) -/

/-- The message word permutations `SIGMA[0..9]` of section 2.7. Round `i` uses
`SIGMA[i mod 10]`. -/
def SIGMA : Vector (Vector (Fin 16) 16) 10 := #v[
  #v[ 0,  1,  2,  3,  4,  5,  6,  7,  8,  9, 10, 11, 12, 13, 14, 15],
  #v[14, 10,  4,  8,  9, 15, 13,  6,  1, 12,  0,  2, 11,  7,  5,  3],
  #v[11,  8, 12,  0,  5,  2, 15, 13, 10, 14,  3,  6,  7,  1,  9,  4],
  #v[ 7,  9,  3,  1, 13, 12, 11, 14,  2,  6,  5, 10,  4,  0, 15,  8],
  #v[ 9,  0,  5,  7,  2,  4, 10, 15, 14,  1, 11, 12,  6,  8,  3, 13],
  #v[ 2, 12,  6, 10,  0, 11,  8,  3,  4, 13,  7,  5, 15, 14,  1,  9],
  #v[12,  5,  1, 15, 14, 13,  4, 10,  0,  7,  6,  3,  9,  2,  8, 11],
  #v[13, 11,  7, 14, 12,  1,  3,  9,  5,  0, 15,  4,  8,  6,  2, 10],
  #v[ 6, 15, 14,  9, 11,  3,  0,  8, 12,  2, 13,  7,  1,  4, 10,  5],
  #v[10,  2,  8,  4,  7,  6,  1,  5, 15, 11,  9, 14,  3, 12, 13,  0]]

/-! ## Mixing and compression (sections 3.1, 3.2) -/

/-- The mixing function `G` of section 3.1 on the four working words `v[a], v[b], v[c], v[d]`
and the two message words `x`, `y`. Returns the new `(v[a], v[b], v[c], v[d])`. -/
@[inline] def G (a b c d x y : W) : W × W × W × W :=
  let a := a + b + x
  let d := rotr (d ^^^ a) (R1 W)
  let c := c + d
  let b := rotr (b ^^^ c) (R2 W)
  let a := a + b + y
  let d := rotr (d ^^^ a) (R3 W)
  let c := c + d
  let b := rotr (b ^^^ c) (R4 W)
  (a, b, c, d)

/-- The local work vector `v[0..15]` of `F`, one field per word. -/
structure Work (W : Type) where
  v0 : W
  v1 : W
  v2 : W
  v3 : W
  v4 : W
  v5 : W
  v6 : W
  v7 : W
  v8 : W
  v9 : W
  v10 : W
  v11 : W
  v12 : W
  v13 : W
  v14 : W
  v15 : W

/-- One round of `F` (the body of the round loop in section 3.2): `G` on the four columns, then
on the four diagonals, with message words `m[s[0..15]]` for the permutation `s`. -/
@[inline] def round (m : Vector W 16) (s : Vector (Fin 16) 16) (v : Work W) : Work W :=
  let ⟨v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15⟩ := v
  let (v0, v4,  v8, v12) := G v0 v4  v8 v12 (m.get s[0])  (m.get s[1])
  let (v1, v5,  v9, v13) := G v1 v5  v9 v13 (m.get s[2])  (m.get s[3])
  let (v2, v6, v10, v14) := G v2 v6 v10 v14 (m.get s[4])  (m.get s[5])
  let (v3, v7, v11, v15) := G v3 v7 v11 v15 (m.get s[6])  (m.get s[7])
  let (v0, v5, v10, v15) := G v0 v5 v10 v15 (m.get s[8])  (m.get s[9])
  let (v1, v6, v11, v12) := G v1 v6 v11 v12 (m.get s[10]) (m.get s[11])
  let (v2, v7,  v8, v13) := G v2 v7  v8 v13 (m.get s[12]) (m.get s[13])
  let (v3, v4,  v9, v14) := G v3 v4  v9 v14 (m.get s[14]) (m.get s[15])
  ⟨v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15⟩

/-- The compression function `F` of section 3.2: chaining value `h[0..7]`, message block
`m[0..15]`, byte offset counter `t` (taken modulo `2 ^ (2 * w)`) and final block flag `f`. -/
def F (h : Vector W 8) (m : Vector W 16) (t : Nat) (f : Bool) : Vector W 8 :=
  let v : Work W := {
    v0 := h[0], v1 := h[1], v2 := h[2], v3 := h[3],
    v4 := h[4], v5 := h[5], v6 := h[6], v7 := h[7],
    v8 := IV[0], v9 := IV[1], v10 := IV[2], v11 := IV[3],
    v12 := IV[4] ^^^ ofNat t,                            -- low word of the offset
    v13 := IV[5] ^^^ ofNat (t >>> w W),                  -- high word of the offset
    v14 := if f then IV[6] ^^^ ~~~(ofNat 0) else IV[6],  -- last block flag: invert all bits
    v15 := IV[7] }
  let v := Fin.foldl (r W) (fun v i => round m (SIGMA.get (Fin.ofNat 10 i)) v) v
  #v[h[0] ^^^ v.v0 ^^^ v.v8,  h[1] ^^^ v.v1 ^^^ v.v9,
     h[2] ^^^ v.v2 ^^^ v.v10, h[3] ^^^ v.v3 ^^^ v.v11,
     h[4] ^^^ v.v4 ^^^ v.v12, h[5] ^^^ v.v5 ^^^ v.v13,
     h[6] ^^^ v.v6 ^^^ v.v14, h[7] ^^^ v.v7 ^^^ v.v15]

/-! ## Padding and the digest (sections 2.5, 3.3) -/

/-- The block of 16 little-endian words (section 2.4) of the `bb` bytes of `bytes` from byte
offset `o`. Bytes past the end of `bytes` read as zero, which is the zero padding of
section 3.3. -/
def block (bytes : Array UInt8) (o : Nat) : Vector W 16 :=
  (Vector.range 16).map fun i => wordLE bytes (o + i * wb W)

/-- The padded input `d[0..dd-1]` of section 3.3. A nonempty key, padded with zero bytes to `bb`
bytes, is `d[0]`; the message follows, padded with zero bytes to a multiple of `bb` bytes, so
`dd = ceil(kk / bb) + ceil(ll / bb)`. In the special case `kk = 0` and `ll = 0`, `dd = 1` and
`d[0]` is all zero. -/
def blocks (key msg : Array UInt8) : List (Vector W 16) :=
  let keyBlocks := if key.size = 0 then [] else [block key 0]
  let msgBlocks := (List.range ((msg.size + bb W - 1) / bb W)).map fun i => block msg (i * bb W)
  if key.size = 0 ∧ msg.size = 0 then [block #[] 0] else keyBlocks ++ msgBlocks

/-- The initial chaining value of section 3.3: the IV with the parameter block folded in. The
parameter block has digest length `nn`, key length `kk`, fanout 1, depth 1 and the
personalization `person`, and all its other fields are zero.

- Word 0 is that of section 2.5: `h[0] := h[0] ^ 0x01010000 ^ (kk << 8) ^ nn`.
- Words 6 and 7 are the personalization field of the BLAKE2 specification, `2 * (w / 8)` bytes:
  `h[6]` takes the first word of `person` and `h[7]` the second, each little-endian. Bytes of the
  field past the end of `person` are zero, so the empty `person` leaves `h[6]` and `h[7]` as in
  the IV.

A `person` longer than the field is not a personalization: only its first `2 * (w / 8)` bytes
are read. -/
def initState (kk nn : Nat) (person : Array UInt8) : Vector W 8 :=
  ((IV.set 0 (IV[0] ^^^ ofNat 0x01010000 ^^^ (ofNat kk <<< ofNat 8) ^^^ ofNat nn)).set 6
    (IV[6] ^^^ wordLE person 0)).set 7 (IV[7] ^^^ wordLE person (wb W))

/-- The compression loop of section 3.3 from chaining value `h`, for blocks `d` that start at
byte offset `t`. Every block but the last is compressed with the byte offset at its end,
`t + bb` for the first, and `f = FALSE`; the last block is compressed with counter `tLast` and
`f = TRUE`. The empty list leaves `h` unchanged. -/
def compressBlocks (h : Vector W 8) (t tLast : Nat) : List (Vector W 16) → Vector W 8
  | [] => h
  | [di] => F h di tLast true
  | di :: d => compressBlocks (F h di (t + bb W) false) (t + bb W) tLast d

/-- `BLAKE2(d[0..dd-1], ll, kk, nn)` of section 3.3, with the personalization `person`: the final
chaining value `h[0..7]` for the padded blocks `d`, message length `ll`, key length `kk` and
digest length `nn`, all in bytes. Block `i < dd - 1` is compressed with counter `(i + 1) * bb`;
the last block with `ll`, or `ll + bb` when the input is keyed. The personalization enters only
the initial chaining value. -/
def BLAKE2 (d : List (Vector W 16)) (ll kk nn : Nat) (person : Array UInt8) : Vector W 8 :=
  compressBlocks (initState kk nn person) 0 (if kk = 0 then ll else ll + bb W) d

/-- The `nn`-byte BLAKE2 digest of `msg` under `key` (empty for unkeyed hashing) and the
personalization `person` (empty for the all-zero personalization): bytes `0..nn-1` of the
little-endian encoding (section 2.4) of the final chaining value. Digest bytes past the
`8 * (w / 8)` bytes of the state are zero. -/
def hash (W : Type) [Word W] (nn : Nat) (key person msg : Array UInt8) : Vector UInt8 nn :=
  let h : Vector W 8 := BLAKE2 (blocks key msg) msg.size key.size nn person
  (Vector.range nn).map fun j =>
    toUInt8 (h.toArray.getD (j / wb W) (ofNat 0) >>> ofNat (8 * (j % wb W)))

/-- BLAKE2s: `outLen`-byte digest (1 ≤ outLen ≤ 32), `key.size ≤ 32` (empty = unkeyed),
`person.size ≤ 8` (empty = no personalization; a shorter personalization is padded with zero
bytes). With the empty `person` it is BLAKE2s of RFC 7693. Outside these ranges the function is
total but is not BLAKE2s: the lengths enter the parameter block without masking, only the first
64 key bytes and the first 8 personalization bytes are read, and digest bytes past 32 are
zero. -/
def blake2s (outLen : Nat) (key person msg : Array UInt8) : Vector UInt8 outLen :=
  hash UInt32 outLen key person msg

/-- BLAKE2b: `outLen`-byte digest (1 ≤ outLen ≤ 64), `key.size ≤ 64` (empty = unkeyed),
`person.size ≤ 16` (empty = no personalization; a shorter personalization is padded with zero
bytes). With the empty `person` it is BLAKE2b of RFC 7693. Outside these ranges the function is
total but is not BLAKE2b: the lengths enter the parameter block without masking, only the first
128 key bytes and the first 16 personalization bytes are read, and digest bytes past 64 are
zero. -/
def blake2b (outLen : Nat) (key person msg : Array UInt8) : Vector UInt8 outLen :=
  hash UInt64 outLen key person msg

/-! ## Tests

Appendix A (BLAKE2b-512 of "abc") and Appendix B (BLAKE2s-256 of "abc") of RFC 7693, and digests
computed with Python's `hashlib.blake2s` / `hashlib.blake2b`. In the `hashlib` cases the message
of length `n` has bytes `(13 * i + 7) mod 256`, the key of length `k` has bytes
`(31 * i + 1) mod 256` and the personalization of length `p` has bytes `(17 * i + 3) mod 256`,
for `i < n` (resp. `i < k`, `i < p`); the personalized cases are
`hashlib.blake2b(msg, key=key, person=person)` and its BLAKE2s counterpart. -/

namespace Test

/-- Lowercase hexadecimal of a byte vector. -/
def hex {n : Nat} (v : Vector UInt8 n) : String :=
  v.toArray.foldl (fun s b => s ++ (if b < 16 then "0" else "") ++ digits b) ""
where
  digits (b : UInt8) : String := String.ofList (Nat.toDigits 16 b.toNat)

/-- The `n` bytes `(mul * i + add) mod 256` for `i < n`. -/
def pattern (n mul add : Nat) : Array UInt8 :=
  (Array.range n).map fun i => (mul * i + add).toUInt8

/-- Test message of length `n`. -/
def msgOf (n : Nat) : Array UInt8 := pattern n 13 7

/-- Test key of length `k`. -/
def keyOf (k : Nat) : Array UInt8 := pattern k 31 1

/-- Test personalization of length `p`. -/
def personOf (p : Nat) : Array UInt8 := pattern p 17 3

-- Appendix A: BLAKE2b-512("abc").
#guard hex (blake2b 64 #[] #[] "abc".toUTF8.data) ==
  "ba80a53f981c4d0d6a2797b69f12f6e94c212f14685ac4b74b12bb6fdbffa2d1" ++
  "7d87c5392aab792dc252d5de4533cc9518d38aa8dbf1925ab92386edd4009923"

-- Appendix B: BLAKE2s-256("abc").
#guard hex (blake2s 32 #[] #[] "abc".toUTF8.data) ==
  "508c5e8c327c14e2e1a72ba34eeb452f37458b209ed63a294d999b4c86675982"

-- Unkeyed empty message: one all-zero final block.
#guard hex (blake2s 32 #[] #[] #[]) ==
  "69217a3079908094e11121d042354a7c1f55b6482ca1a51e1b250dfd1ed0eef9"
#guard hex (blake2b 64 #[] #[] #[]) ==
  "786a02f742015903c6c6fd852552d272912f4740e15847618a86e217f71f5419" ++
  "d25e1031afee585313896444934eb04b903a685b1448b755d56f701afe9be2ce"

-- Keyed empty message: the key block alone, as the final block.
#guard hex (blake2s 32 (keyOf 32) #[] #[]) ==
  "ea2164c05fe4018ce86dc34dbd2ec06749729440193df8cfb1baa7182bdc1d3b"

-- Message of exactly one block.
#guard hex (blake2s 32 #[] #[] (msgOf 64)) ==
  "d60c186279cf68a06f105ff506cff0e39527f38c4b7eefa8e978187c1527e3dd"

-- Keyed, one byte past a block boundary, 20-byte digest.
#guard hex (blake2s 20 (keyOf 20) #[] (msgOf 65)) ==
  "4734a6ba995765202c9603a4cc2bd451959bea38"

-- BLAKE2b-512 keyed with a 20-byte key, message of exactly one block.
#guard hex (blake2b 64 (keyOf 20) #[] (msgOf 128)) ==
  "497aad39203acedc0a2d5bec4f47ff287acb9491c9a34ef3f647d3c5cbb028fe" ++
  "ba7179deb64f9b02b55ca26f30ff088e53d5b45c6ccb3a6cfdb5db9b44b7ccb8"

-- BLAKE2b-512 keyed with a 40-byte key, one byte past a block boundary.
#guard hex (blake2b 64 (keyOf 40) #[] (msgOf 129)) ==
  "64e9546f4ce880096f200f16cea1a91acd1ba677d9931324b87985e751076396" ++
  "325f1c815af917ace2221a85db2874fa0d242d6bab5e856021b9e026c60b4804"

-- BLAKE2b with a 64-byte key and a 20-byte digest.
#guard hex (blake2b 20 (keyOf 64) #[] (msgOf 1)) ==
  "0da4d0e737187bf1c79e19607dcead3a1b53ffb0"

-- Unkeyed BLAKE2b-512 over ten blocks, the last one partial.
#guard hex (blake2b 64 #[] #[] (msgOf 1210)) ==
  "0d4577959da6ff3fa159a7fbcdcb2dad528ef2b1064530ac1ca9b1fe6efb180d" ++
  "b69871f49fca64e26d1e1ec295de9d390caca27cd9cce726765e63837e964a8a"

-- A full personalization field: 16 bytes for BLAKE2b, 8 bytes for BLAKE2s.
#guard hex (blake2b 64 #[] (personOf 16) "abc".toUTF8.data) ==
  "35d9081b03bd3e7c9ad5f74ce044d8666ef41df4c095b8619231ae5f6ac358b1" ++
  "177efb6533868697b9cdb298bb602f2a87e1522885942932fb5e471df7daf9cd"
#guard hex (blake2s 32 #[] (personOf 8) "abc".toUTF8.data) ==
  "97676e910a689ed2a8a5947bbbf9e2c4fb6a090bbcefe5d7e8e59b50e94278b0"

-- A personalization shorter than the field is the field with zero bytes after it.
#guard hex (blake2b 64 #[] (personOf 3) (msgOf 1)) ==
  "948315763b5be3d6bdac2ef549b8cadd0ddd2499148d6028990d78dda3961a42" ++
  "07f3e43c599538f5a0996b54100a3417f357a262b0fc3a58451705c88ee12ea4"
#guard blake2b 64 #[] (personOf 3) (msgOf 1) ==
  blake2b 64 #[] (personOf 3 ++ Array.replicate 13 0) (msgOf 1)

-- Keyed and personalized: BLAKE2b-512 with a 20-byte key, one byte past a block boundary, and
-- BLAKE2s-256 with a 32-byte key and the empty message.
#guard hex (blake2b 64 (keyOf 20) (personOf 16) (msgOf 129)) ==
  "cca249e855da8720a261ee31e504912d3b5787e2833edd964ec6b7a438df6ab2" ++
  "01a37e7d8d87752a52483848680d66f45a5540dc4b0d2bcaf88ec6f628e67c65"
#guard hex (blake2s 32 (keyOf 32) (personOf 8) #[]) ==
  "4d4f86fa7d1432973749a830efe265f7194cf61a3652ebb9af9e3f08f0f28d85"

-- Two personalizations of the scheme (spec section 2): the first digest stage `ZPQMSGv1`, eight
-- ASCII bytes and eight zero bytes, over 98 bytes, and the digit hash `ZPQWOTv1` over 66 bytes.
#guard hex (blake2b 64 #[] ("ZPQMSGv1".toUTF8.data ++ Array.replicate 8 0) (msgOf 98)) ==
  "5195f773bb28536ad16c467e1d5d609856ab45bcd23a003d59f7b829d48717a0" ++
  "279650eab955f62b5fca37d7996f4aafeeed2acb76c74de0162e9d025c9b3806"
#guard hex (blake2s 32 #[] "ZPQWOTv1".toUTF8.data (msgOf 66)) ==
  "b793e56aa5429f72b8b0cd30fcb8c78be5e9de00c9a0d30b144185c18450c574"

end Test

end BonsaiSpec.Concrete.Blake2
