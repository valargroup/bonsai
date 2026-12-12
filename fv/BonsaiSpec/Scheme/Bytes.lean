/-!
# Bytes

Byte strings, big-endian words and bit extraction.

The specification works on exact byte strings. Every hash of the scheme is a function of the
bytes that it hashes (`Point` in `Hash.lean`), the security games give the adversary bytes and
take bytes back, and `verify` (`Verify.lean`) is a function of four byte strings. This file is
the vocabulary for those bytes. Every other file of `BonsaiSpec/Scheme` but `Counter.lean`, which
names no bytes, builds on it, and `Merkle.lean` imports nothing else.

- **Types.** `Bytes` is a byte string of any length. `Node` is the 20 bytes of a tree node, a
  seed, a secret or a randomizer (spec section 2: every node is 20 bytes). `Digest512` is the 64
  bytes of a BLAKE2b-512 digest, which the first digest stage I, the digest D and the parameter
  hash keep whole.
- **The notation of spec section 3.** `||` is `++` on `Bytes`. `be32` and `first20` are the
  functions of that name. `be64` writes the tree number of an address (`Address.lean`),
  `zeros` the zero padding of F, H and T, `ascii` the names of spec section 2 (the
  personalizations and the parent hash), and `concatNodes` the nodes that T hashes.
- **Reading bytes.** `bit` and `bits` read bits most significant first within each byte, as spec
  section 3 reads D and the digit hash: the FORS indices and the position J (`Digest.lean`) and
  the digits (`Wots.lean`) are `bits` of a digest. `nodeAt` and `be32At` read the fields of a
  signature at their offsets (`Signature.lean`). All four read zero past the end of the data, so
  they are total; the decoders check the length of their input first, so an accepted input is
  never read past its end.
-/

namespace BonsaiSpec.Scheme

/-- A byte string. -/
abbrev Bytes := Array UInt8

/-- Twenty bytes: a tree node, a seed, a secret or a randomizer (spec section 2). -/
abbrev Node := Vector UInt8 20

/-- Sixty-four bytes: a BLAKE2b-512 digest. The first digest stage I, the message digest D and
the parameter hash are of this type. -/
abbrev Digest512 := Vector UInt8 64

/-- `n` zero bytes. -/
def zeros (n : Nat) : Bytes := Array.replicate n 0

/-- The bytes of an ASCII label, without a terminator (spec section 2). -/
def ascii (label : String) : Bytes := label.toUTF8.data

/-- `be32(x)`: `x` as four big-endian bytes (spec section 3). -/
def be32 (x : UInt32) : Bytes :=
  #[(x >>> 24).toUInt8, (x >>> 16).toUInt8, (x >>> 8).toUInt8, x.toUInt8]

/-- `x` as eight big-endian bytes. -/
def be64 (x : UInt64) : Bytes :=
  #[(x >>> 56).toUInt8, (x >>> 48).toUInt8, (x >>> 40).toUInt8, (x >>> 32).toUInt8,
    (x >>> 24).toUInt8, (x >>> 16).toUInt8, (x >>> 8).toUInt8, x.toUInt8]

/-- The nodes of `nodes` concatenated in order. -/
def concatNodes (nodes : Array Node) : Bytes := nodes.flatMap (·.toArray)

/-- `first20`: the first 20 bytes of a 64-byte digest (spec section 3). -/
def first20 (digest : Digest512) : Node := Vector.ofFn fun i => digest[i]

/-- Bit `i` of `data`, where bit 0 is the most significant bit of byte 0 (spec section 3). Bits
past the end of `data` are zero. -/
def bit (data : Bytes) (i : Nat) : Nat := (data.getD (i / 8) 0).toNat / 2 ^ (7 - i % 8) % 2

/-- Bits `[start, start + count)` of `data` as a number, the first bit most significant. -/
def bits (data : Bytes) (start count : Nat) : Nat :=
  (List.range count).foldl (fun value i => 2 * value + bit data (start + i)) 0

/-- The 20 bytes of `data` from byte offset `offset`. Bytes past the end of `data` are zero. -/
def nodeAt (data : Bytes) (offset : Nat) : Node := Vector.ofFn fun i => data.getD (offset + i) 0

/-- The big-endian 32-bit word in the four bytes of `data` from byte offset `offset`. -/
def be32At (data : Bytes) (offset : Nat) : UInt32 := (bits data (8 * offset) 32).toUInt32

end BonsaiSpec.Scheme
