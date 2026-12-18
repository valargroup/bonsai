import Extracted.Funs
import Refinement.Bytes
import Refinement.Readers
import BonsaiSpec.Concrete.Scheme

/-!
# Conversions between the Aeneas model and the specification

The values of the Rust verifier as values of `BonsaiSpec.Scheme`, beside `node` of
`Refinement/Readers.lean`, a Rust `[u8; 20]` as a `Node`:

- `u32`: a Rust `u32` as a `UInt32`;
- `nodes`: a list of Rust nodes as an `Array Node`;
- `addrType`: a Rust `Kind` as an `AddrType`;
- `PosRel`: a Rust `Position` and a `Position` of the specification name the same leaf;
- `HashesRel`: a Rust `Hashes` holds the public seed `S` and the two BLAKE2 states after the
  seed block;
- `pkOf`: the public key in a Rust `[u8; 40]`;
- `digitDigest`: the 32-byte BLAKE2s digest that the digit hash truncates.

The lemmas of this file are about these conversions and about the functions of
`BonsaiSpec.Scheme` with BLAKE2: bytes and bits, big-endian words, reads at an offset,
`rootFromPath`, `chain` and the digit sum. None of them mentions an extracted function of the
crate.
-/

namespace Refinement

open Aeneas Aeneas.Std
open Refinement.Bytes
open BonsaiSpec.Scheme
open zpq_blake2_160

/-! ## Definitions -/

/-- A Rust `u32` as a `UInt32`. -/
def u32 (x : U32) : UInt32 := UInt32.ofBitVec x.bv

/-- A list of Rust nodes as an array of specification nodes. -/
def nodes (l : List (Std.Array U8 20#usize)) : Array Node := (l.map node).toArray

/-- A Rust address kind as an address type. -/
def addrType : hash.Kind → AddrType
  | .WotsChain => .chain
  | .WotsPublicKey => .otsPublicKey
  | .Tree => .tree
  | .Fors => .fors
  | .ForsRoots => .forsRoots
  | .WotsSecret => .otsSecret
  | .ForsSecret => .forsSecret

/-- The Rust position `k` and the specification position `p` have the same layer, tree and
leaf. -/
structure PosRel (k : hash.Position) (p : Position) : Prop where
  layer : k.layer.val = p.layer.val
  tree : u32 k.tree = p.tree
  leaf : u32 k.leaf = p.leaf

/-- The Rust `Hashes` holds the public seed `S`, and its two BLAKE2 states have no key, the empty
personalization (the all-zero one, `blake2s_empty_person` and `blake2b_empty_person`), and have
compressed the block of F, H and T: `S` and 44 zero bytes for BLAKE2s, `S` and 108 zero bytes for
BLAKE2b, with nothing written after it. -/
structure HashesRel (hashes : hash.Hashes) (S : Node) : Prop where
  pk_seed : node hashes.pk_seed = S
  short_person : hashes.short.person = #[]
  short_input : hashes.short.input = S.toArray ++ zeros 44
  long_keyLen : hashes.long.keyLen = 0
  long_person : hashes.long.person = #[]
  long_input : hashes.long.input = S.toArray ++ zeros 108
  long_buffer : hashes.long.buffer = #[]
  long_finalized : hashes.long.finalized = false

/-! ## The empty personalization

The Rust code passes the empty personalization where the specification has the all-zero one,
`noPersonalization`. BLAKE2 reads the personalization with zero bytes past its end, so the two
give the same initial state. -/

theorem initState_empty32 (kk nn : Nat) :
    (BonsaiSpec.Concrete.Blake2.initState kk nn #[] : Vector UInt32 8) =
      BonsaiSpec.Concrete.Blake2.initState kk nn (Array.replicate 8 0) := by
  simp [BonsaiSpec.Concrete.Blake2.initState, BonsaiSpec.Concrete.Blake2.Word.wordLE,
    BonsaiSpec.Concrete.Blake2.wb, BonsaiSpec.Concrete.Blake2.Word.w]

theorem initState_empty64 (kk nn : Nat) :
    (BonsaiSpec.Concrete.Blake2.initState kk nn #[] : Vector UInt64 8) =
      BonsaiSpec.Concrete.Blake2.initState kk nn (Array.replicate 16 0) := by
  simp [BonsaiSpec.Concrete.Blake2.initState, BonsaiSpec.Concrete.Blake2.Word.wordLE,
    BonsaiSpec.Concrete.Blake2.wb, BonsaiSpec.Concrete.Blake2.Word.w]

/-- BLAKE2s with the empty personalization is BLAKE2s with the all-zero one. -/
theorem blake2s_empty_person (nn : Nat) (key msg : Array UInt8) :
    BonsaiSpec.Concrete.Blake2.blake2s nn key #[] msg =
      BonsaiSpec.Concrete.Blake2.blake2s nn key (noPersonalization : Vector UInt8 8).toArray msg := by
  unfold BonsaiSpec.Concrete.Blake2.blake2s BonsaiSpec.Concrete.Blake2.hash
    BonsaiSpec.Concrete.Blake2.BLAKE2
  rw [initState_empty32]
  rfl

/-- BLAKE2b with the empty personalization is BLAKE2b with the all-zero one. -/
theorem blake2b_empty_person (nn : Nat) (key msg : Array UInt8) :
    BonsaiSpec.Concrete.Blake2.blake2b nn key #[] msg =
      BonsaiSpec.Concrete.Blake2.blake2b nn key (noPersonalization : Vector UInt8 16).toArray
        msg := by
  unfold BonsaiSpec.Concrete.Blake2.blake2b BonsaiSpec.Concrete.Blake2.hash
    BonsaiSpec.Concrete.Blake2.BLAKE2
  rw [initState_empty64]
  rfl

/-! ## Bytes -/

/-- The number in a Rust byte and in its `UInt8`. -/
@[simp] theorem toNat_byte (x : U8) : (byte x).toNat = x.val := rfl

/-- A byte of a converted list, with the default zero past its end. -/
theorem getD_ofList (l : List U8) (i : Nat) :
    (ofList l).getD i 0 = (l[i]?.map byte).getD 0 := by
  simp [ofList, Array.getD_eq_getD_getElem?]

/-- A byte of a converted list at an index inside it. -/
theorem getD_ofList_of_lt (l : List U8) (i : Nat) (h : i < l.length) :
    (ofList l).getD i 0 = byte l[i] := by
  rw [getD_ofList]; simp [h]

/-- A byte of a suffix is the byte of the whole list at the shifted index. -/
theorem getD_ofList_drop (l : List U8) (k i : Nat) :
    (ofList (l.drop k)).getD i 0 = (ofList l).getD (k + i) 0 := by
  rw [getD_ofList, getD_ofList]; simp

/-! ## Words -/

/-- The number in a Rust `u32` and in its `UInt32`. -/
@[simp] theorem toNat_u32 (x : U32) : (u32 x).toNat = x.val := rfl

/-- The bits of a Rust `u32` and of its `UInt32`. -/
@[simp] theorem toBitVec_u32 (x : U32) : (u32 x).toBitVec = x.bv := rfl

/-- The specification's conversion of a number below `2^32` is the Rust word. -/
theorem toUInt32_val (x : U32) : x.val.toUInt32 = u32 x := by
  apply UInt32.toNat_inj.mp
  simp [Nat.toUInt32]

/-- The 64-bit conversion of a number below `2^32` is the zero extension of the Rust word. -/
theorem toUInt64_val (x : U32) : x.val.toUInt64 = (u32 x).toUInt64 := by
  apply UInt64.toNat_inj.mp
  have := x.hBounds
  simp [Nat.toUInt64]
  scalar_tac

/-! ## Nodes -/

/-- The bytes of a converted node. -/
@[simp] theorem toArray_node (a : Std.Array U8 20#usize) : (node a).toArray = ofArray a := rfl

/-- Distinct Rust nodes convert to distinct nodes. -/
theorem node_injective : Function.Injective node := fun a b h => by
  have h' : ofArray a = ofArray b := congrArg Vector.toArray h
  rw [Std.Array.eq_iff]
  have := congrArg Array.toList h'
  simp only [ofArray, toList_ofList] at this
  exact List.map_injective_iff.mpr byte_injective this

/-- A Rust node that holds the 20 bytes of `l` from offset `k` is `nodeAt` at `k`. -/
theorem node_eq_nodeAt (a : Std.Array U8 20#usize) (l : List U8) (k : Nat)
    (h : a.val = (l.drop k).take 20) : node a = nodeAt (ofList l) k := by
  have hlen : ((l.drop k).take 20).length = 20 := by rw [← h]; simp
  ext i hi
  have hi' : k + i < l.length := by simp at hlen; omega
  have e1 : (nodeAt (ofList l) k)[i] = (ofList l).getD (k + i) 0 := by simp [nodeAt]
  rw [e1, getD_ofList_of_lt _ _ hi']
  simp [node, ofArray, ofList, h]

/-- The number of converted nodes. -/
@[simp] theorem size_nodes (l : List (Std.Array U8 20#usize)) : (nodes l).size = l.length := by
  simp [nodes]

/-- The bytes of a list of Rust nodes are the concatenation of the specification nodes. -/
theorem ofArrays_eq_concatNodes (l : List (Std.Array U8 20#usize)) :
    ofArrays l = concatNodes (nodes l) := by
  apply Array.ext'
  simp only [ofArrays, ofList, concatNodes, nodes]
  induction l with
  | nil => simp
  | cons a l ih => simp_all [node, ofArray, ofList]

/-- The bytes of one Rust node. -/
theorem ofArrays_singleton (a : Std.Array U8 20#usize) : ofArrays [a] = ofArray a := by
  simp [ofArrays, ofArray]

/-- The bytes of two Rust nodes. -/
theorem ofArrays_pair (a b : Std.Array U8 20#usize) :
    ofArrays [a, b] = ofArray a ++ ofArray b := by
  simp [ofArrays, ofArray]

/-! ## Big-endian words, layers and kinds -/

/-- The four big-endian bytes of a 32-bit vector, as shifts. -/
theorem toBEBytes32 (x : BitVec 32) :
    x.toBEBytes = [(x >>> 24).setWidth 8, (x >>> 16).setWidth 8, (x >>> 8).setWidth 8,
      x.setWidth 8] := by
  simp [BitVec.toBEBytes, BitVec.toLEBytes]
  split_conjs <;> apply BitVec.eq_of_toNat_eq <;>
    simp [Nat.shiftRight_eq_div_pow] <;> omega

/-- The eight big-endian bytes of a 64-bit vector, as shifts. -/
theorem toBEBytes64 (x : BitVec 64) :
    x.toBEBytes = [(x >>> 56).setWidth 8, (x >>> 48).setWidth 8, (x >>> 40).setWidth 8,
      (x >>> 32).setWidth 8, (x >>> 24).setWidth 8, (x >>> 16).setWidth 8,
      (x >>> 8).setWidth 8, x.setWidth 8] := by
  simp [BitVec.toBEBytes, BitVec.toLEBytes]
  split_conjs <;> apply BitVec.eq_of_toNat_eq <;>
    simp [Nat.shiftRight_eq_div_pow] <;> omega

/-- The bytes of `u32::to_be_bytes` are `be32`. -/
theorem be32_bytes (x : U32) : ofList (x.bv.toBEBytes.map UScalar.mk) = be32 (u32 x) := by
  rw [toBEBytes32]
  rfl

/-- The bytes of `u64::to_be_bytes` are `be64`. -/
theorem be64_bytes (x : U64) :
    ofList (x.bv.toBEBytes.map UScalar.mk) = be64 (UInt64.ofBitVec x.bv) := by
  rw [toBEBytes64]
  rfl

/-- `kind as u8` is the type number of the address type. -/
theorem kind_byte (kind : hash.Kind) :
    byte (IScalar.hcast UScalarTy.U8 (read_discriminant kind)) = (addrType kind).byte := by
  apply UInt8.toNat_inj.mp
  cases kind <;>
    simp [read_discriminant, hash.Kind.read_discriminant, IScalar.hcast_val_eq, addrType,
      AddrType.byte]

/-- `layer as u8` is the layer byte of the specification. -/
theorem layer_byte (x : Usize) : byte (UScalar.cast UScalarTy.U8 x) = x.val.toUInt8 := by
  apply UInt8.toNat_inj.mp
  simp [UScalar.cast_val_eq]

/-- A `usize` below 3 is 0, 1 or 2. -/
theorem usize_cases3 (layer : Usize) (h : layer.val < 3) :
    layer = 0#usize ∨ layer = 1#usize ∨ layer = 2#usize := by
  have : layer.val = 0 ∨ layer.val = 1 ∨ layer.val = 2 := by omega
  rcases this with h | h | h
  · left; scalar_tac
  · right; left; scalar_tac
  · right; right; scalar_tac

/-- A mask of `n` low one bits is the remainder modulo `2^n`. -/
theorem and_mask (x n m k : Nat) (hm : m = 2 ^ n - 1) (hk : k = 2 ^ n) : x &&& m = x % k := by
  subst hm hk; exact Nat.and_two_pow_sub_one_eq_mod x n

/-! ## Bits -/

/-- A bit is 0 or 1. -/
theorem bit_le_one (data : Bytes) (i : Nat) : bit data i ≤ 1 := by
  unfold bit; omega

/-- No bits give the number 0. -/
@[simp] theorem bits_zero (data : Bytes) (start : Nat) : bits data start 0 = 0 := by
  simp [bits]

/-- One more bit: the number doubles and takes the next bit. -/
theorem bits_succ (data : Bytes) (start count : Nat) :
    bits data start (count + 1) = 2 * bits data start count + bit data (start + count) := by
  simp [bits, List.range_succ]

/-- `count` bits give a number below `2^count`. -/
theorem bits_lt (data : Bytes) (start count : Nat) : bits data start count < 2 ^ count := by
  induction count with
  | zero => simp
  | succ n ih =>
    have := bit_le_one data (start + n)
    rw [bits_succ, Nat.pow_succ]; omega

/-- Bits depend only on the bytes they are read from. -/
theorem bits_congr (data data' : Bytes) (start count : Nat)
    (h : ∀ i, start / 8 ≤ i → i ≤ (start + count - 1) / 8 → data.getD i 0 = data'.getD i 0) :
    bits data start count = bits data' start count := by
  induction count with
  | zero => simp
  | succ n ih =>
    rw [bits_succ, bits_succ, ih]
    · have hb : data.getD ((start + n) / 8) 0 = data'.getD ((start + n) / 8) 0 :=
        h _ (Nat.div_le_div_right (by omega)) (Nat.div_le_div_right (by omega))
      simp [bit, hb]
    · intro i h1 h2
      exact h i h1 (Nat.le_trans h2 (Nat.div_le_div_right (by omega)))

/-- A bit of a Rust slice, read from the byte that holds it. -/
theorem bit_ofSlice (data : Slice U8) (i : Nat) (h : i / 8 < data.length) :
    bit (ofSlice data) i = (data.val[i / 8]'h).val / 2 ^ (7 - i % 8) % 2 := by
  simp [bit, ofSlice, getD_ofList_of_lt _ _ h]

/-- One iteration of the loop of `hash::bits` on the numbers that the machine words hold. -/
theorem bits_step (v x k : Nat) (hv : v < 2 ^ 31) :
    ((v <<< 1) % U32.size) ||| ((x >>> k) &&& 1) = 2 * v + x / 2 ^ k % 2 := by
  have h1 : (v <<< 1) % U32.size = v <<< 1 := by
    rw [Nat.shiftLeft_eq]; scalar_tac
  rw [h1, Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod,
    ← Nat.shiftLeft_add_eq_or_of_lt (by omega), Nat.shiftLeft_eq]
  omega

/-! ## Public keys and byte strings -/

/-- The public key in a Rust `[u8; 40]`. -/
def pkOf (a : Std.Array U8 40#usize) : PublicKey :=
  { S := nodeAt (ofArray a) 0, root := nodeAt (ofArray a) 20 }

/-- A Rust position whose layer is 0, 1 or 2 as a specification position: the same layer, tree
and leaf. -/
def positionOf (key : hash.Position) (h : key.layer.val < 3) : Position :=
  { layer := ⟨key.layer.val, h⟩, tree := u32 key.tree, leaf := u32 key.leaf }

/-- A Rust position is related to its specification position. -/
theorem posRel_positionOf (key : hash.Position) (h : key.layer.val < 3) :
    PosRel key (positionOf key h) := ⟨rfl, rfl, rfl⟩

/-- The bytes of the node read at an offset inside a list. -/
theorem toArray_nodeAt (l : List U8) (k : Nat) (h : k + 20 ≤ l.length) :
    (nodeAt (ofList l) k).toArray = ofList ((l.drop k).take 20) := by
  have hlen : ((l.drop k).take 20).length = (20#usize).val := by simp; omega
  rw [← node_eq_nodeAt (Std.Array.from ((l.drop k).take 20) hlen) l k (by simp)]
  simp [ofArray]

/-- The public seed is the first 20 bytes of a Rust public key. -/
theorem pkOf_S (a : Std.Array U8 40#usize) : (pkOf a).S.toArray = ofList (a.val.take 20) :=
  toArray_nodeAt a.val 0 (by simp)

/-- The encoding of the public key in a Rust `[u8; 40]` is its 40 bytes. -/
theorem pkOf_encode (a : Std.Array U8 40#usize) : (pkOf a).encode = ofArray a := by
  have h1 := toArray_nodeAt a.val 0 (by simp)
  have h2 := toArray_nodeAt a.val 20 (by simp)
  simp only [PublicKey.encode, pkOf, ofArray, h1, h2, ← ofList_append]
  congr 1
  have : a.val.length = 40 := by simp
  simp
  rw [List.take_of_length_le (l := List.drop 20 a.val) (by simp), List.take_append_drop]

/-- The bytes of a Rust array borrowed as a slice. -/
@[simp] theorem ofSlice_to_slice {n : Usize} (a : Std.Array U8 n) :
    ofSlice a.to_slice = ofArray a := by simp [ofSlice, ofArray]

/-! ## Merkle paths -/

/-- `rootFromPath` with no siblings returns the node. -/
theorem rootFromPath_nil {m : Type → Type} [Monad m] (parent : Nat → Nat → Node → Node → m Node)
    (height index : Nat) (nd : Node) : rootFromPath parent height index nd [] = pure nd := by
  simp [rootFromPath]

/-- One step of `rootFromPath` with BLAKE2: hash the node with its first sibling, then fold the
rest. -/
theorem rootFromPath_cons (parent : Nat → Nat → Node → Node → Id Node)
    (height index : Nat) (nd sibling : Node) (rest : List Node) :
    Id.run (rootFromPath parent height index nd (sibling :: rest)) =
      Id.run (rootFromPath parent (height + 1) (index / 2)
        (if index % 2 = 0 then Id.run (parent (height + 1) (index / 2) nd sibling)
          else Id.run (parent (height + 1) (index / 2) sibling nd)) rest) := by
  simp [rootFromPath]
  split <;> rfl

/-! ## Readers, chains and counters -/

/-- A node read in a suffix is the node of the whole list at the shifted offset. -/
theorem nodeAt_drop (l : List U8) (k j : Nat) :
    nodeAt (ofList (l.drop k)) j = nodeAt (ofList l) (k + j) := by
  ext i hi
  simp only [nodeAt, Vector.getElem_ofFn, getD_ofList_drop, Nat.add_assoc]

/-- A node read inside a prefix is the node read in the whole. -/
theorem nodeAt_take (l : List U8) (n k : Nat) (h : k + 20 ≤ n) :
    nodeAt (ofList (l.take n)) k = nodeAt (ofList l) k := by
  ext i hi
  simp only [nodeAt, Vector.getElem_ofFn]
  rw [getD_ofList, getD_ofList, List.getElem?_take_of_lt (by omega)]

/-- A chain from step `s` to a step `t ≤ s` returns its value. -/
theorem chain_done (S : Node) (p : Position) (index : Nat) (X : Node) (s t : Nat) (h : t ≤ s) :
    Id.run (chain Hashes.blake2 S p index X s t) = X := by
  simp [chain, Nat.sub_eq_zero_of_le h]
  rfl

/-- A chain from step `s < t` applies F at step `s`, then continues from step `s + 1`. -/
theorem chain_succ (S : Node) (p : Position) (index : Nat) (X : Node) (s t : Nat) (h : s < t) :
    Id.run (chain Hashes.blake2 S p index X s t) =
      Id.run (chain Hashes.blake2 S p index
        (Id.run (Hashes.blake2.F S (p.chainStep index s) X)) (s + 1) t) := by
  have e : t - s = (t - (s + 1)) + 1 := by omega
  simp [chain, e, List.range'_succ]
  rfl

/-- Bits inside the first 20 bytes of a digest are bits of its truncation. -/
theorem bits_first20 {m : Nat} (d : Vector UInt8 m) (hm : 20 ≤ m) (start count : Nat)
    (h : start + count ≤ 160) :
    bits (Vector.ofFn fun i : Fin 20 => d[i.val]).toArray start count =
      bits d.toArray start count := by
  apply bits_congr
  intro i _ h2
  have hi : i < 20 := by omega
  simp [Array.getD_eq_getD_getElem?, hi, show i < m by omega]

/-- Bits `[start, start + a + b)` are the first `a` bits followed by the next `b` bits. -/
theorem bits_add (data : Bytes) (start a b : Nat) :
    bits data start (a + b) = bits data start a * 2 ^ b + bits data (start + a) b := by
  induction b with
  | zero => simp
  | succ n ih => rw [← Nat.add_assoc, bits_succ, ih, bits_succ, Nat.pow_succ, Nat.add_assoc]; ring

/-- The eight bits of byte `k` give the number in that byte. -/
theorem bits_byte (data : Bytes) (k : Nat) : bits data (8 * k) 8 = (data.getD k 0).toNat := by
  have hb := (data[k]?.getD 0).toNat_lt
  simp only [bits_succ, bits_zero, bit]
  have e : ∀ j, j < 8 → (8 * k + j) / 8 = k ∧ (8 * k + j) % 8 = j := by intro j hj; omega
  simp [e 1, e 2, e 3, e 4, e 5, e 6, e 7, show 8 * k / 8 = k by omega]
  omega


/-- `be32` of the number with big-endian bytes `b0 b1 b2 b3` is these four bytes. -/
theorem be32_toUInt32 (b0 b1 b2 b3 : UInt8) :
    be32 (b0.toNat * 2 ^ 24 + b1.toNat * 2 ^ 16 + b2.toNat * 2 ^ 8 + b3.toNat).toUInt32 =
      #[b0, b1, b2, b3] := by
  have h0 := b0.toNat_lt
  have h1 := b1.toNat_lt
  have h2 := b2.toNat_lt
  have h3 := b3.toNat_lt
  simp only [be32, Array.mk.injEq, List.cons.injEq, and_true]
  split_conjs <;> apply UInt8.toNat_inj.mp <;>
    simp [Nat.toUInt32, Nat.shiftRight_eq_div_pow] <;> omega

/-- `be32` of the word read at an offset gives back the four bytes at that offset. -/
theorem be32_be32At (l : List U8) (k : Nat) (h : k + 4 ≤ l.length) :
    be32 (be32At (ofList l) k) = ofList ((l.drop k).take 4) := by
  have e : bits (ofList l) (8 * k) 32 =
      ((ofList l).getD k 0).toNat * 2 ^ 24 + ((ofList l).getD (k + 1) 0).toNat * 2 ^ 16 +
        ((ofList l).getD (k + 2) 0).toNat * 2 ^ 8 + ((ofList l).getD (k + 3) 0).toNat := by
    have a1 : bits (ofList l) (8 * k) (24 + 8) = _ := bits_add (ofList l) (8 * k) 24 8
    have a2 : bits (ofList l) (8 * k) (16 + 8) = _ := bits_add (ofList l) (8 * k) 16 8
    have a3 : bits (ofList l) (8 * k) (8 + 8) = _ := bits_add (ofList l) (8 * k) 8 8
    have b0 := bits_byte (ofList l) k
    have b1 := bits_byte (ofList l) (k + 1)
    have b2 := bits_byte (ofList l) (k + 2)
    have b3 := bits_byte (ofList l) (k + 3)
    rw [show 8 * (k + 1) = 8 * k + 8 by omega] at b1
    rw [show 8 * (k + 2) = 8 * k + 16 by omega] at b2
    rw [show 8 * (k + 3) = 8 * k + 24 by omega] at b3
    rw [show (24 : Nat) + 8 = 32 from rfl] at a1
    rw [show (16 : Nat) + 8 = 24 from rfl] at a2
    rw [show (8 : Nat) + 8 = 16 from rfl] at a3
    rw [a1, a2, a3, b0, b1, b2, b3]
    ring
  rw [be32At, e, be32_toUInt32]
  apply Array.ext'
  apply List.ext_getElem
  · simp; omega
  · intro i h1 h2
    simp at h1
    have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    have hk0 : k < l.length := by omega
    have hk1 : k + 1 < l.length := by omega
    have hk2 : k + 2 < l.length := by omega
    have hk3 : k + 3 < l.length := by omega
    rcases this with rfl | rfl | rfl | rfl <;> simp [hk0, hk1, hk2, hk3, ofList]

/-! ## One-time signatures -/

/-- `x as u32` for a `usize` is the specification's conversion of its value. -/
theorem u32_cast_usize (x : Usize) : u32 (UScalar.cast UScalarTy.U32 x) = x.val.toUInt32 := by
  apply UInt32.toNat_inj.mp
  simp [UScalar.cast_val_eq, Nat.toUInt32]

/-- A model that satisfies the postcondition `r = v` equals `ok v`. -/
theorem eq_ok_of_spec {α : Type} {m : Result α} {v : α} (h : m ⦃ r => r = v ⦄) :
    m = Result.ok v := by
  cases m <;> simp_all

/-- A model that satisfies a postcondition returns a value that satisfies it. -/
theorem exists_ok_of_spec {α : Type} {m : Result α} {P : α → Prop} (h : WP.spec m P) :
    ∃ v, m = Result.ok v ∧ P v := by
  cases m <;> simp_all

/-- The Rust zero word. -/
@[simp] theorem u32_zero : u32 0#u32 = 0 := rfl

/-- The 32-byte BLAKE2s digest that the digit hash truncates, for the counter bytes `counter`. -/
def digitDigest (S : Node) (p : Position) (V : Node) (counter : Bytes) : Vector UInt8 32 :=
  BonsaiSpec.Concrete.Blake2.blake2s 32 #[] digitPersonalization.toArray
    (S.toArray ++ p.digitHash.encode ++ V.toArray ++ counter)

/-- The digit hash G is the first 20 bytes of `digitDigest` for the counter bytes `be32 c`. -/
theorem digitHash_eq (S : Node) (p : Position) (V : Node) (c : UInt32) :
    Id.run (digitHash Hashes.blake2 S p V c) =
      Vector.ofFn fun i : Fin 20 => (digitDigest S p V (be32 c))[i.val] := by
  simp [digitHash, Hashes.G, Call.point, Hashes.blake2, digitDigest]

/-- The sum of `f 0, …, f (n - 1)` as a sum over `List.range n`. -/
theorem sum_ofFn_val (f : Nat → Nat) (n : Nat) :
    (List.ofFn fun i : Fin n => f i.val).sum = ((List.range n).map f).sum := by
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
    have := ih (fun i => f (i + 1))
    simp_all [List.range_succ_eq_map, Function.comp_def]

/-- The sum of the 53 digits as a sum over their indices. -/
theorem digits_sum (G : Node) : (digits G).sum = ((List.range 53).map (digit G)).sum := by
  rw [← sum_ofFn_val]
  simp [digits, Vector.sum, ← Array.sum_toList]

/-- Reading the index that `List.set` wrote gives the written value. -/
theorem getElem!_set_self {α : Type} [Inhabited α] (l : List α) (i : Nat) (x : α)
    (h : i < l.length) : (l.set i x)[i]! = x := by
  simp [h]

/-- Reading another index than the one `List.set` wrote gives the old value. -/
theorem getElem!_set_ne {α : Type} [Inhabited α] (l : List α) (i j : Nat) (x : α) (h : i ≠ j) :
    (l.set i x)[j]! = l[j]! := by
  simp [List.getElem?_set_ne h]

/-- A Rust array of nodes whose entries are `E 0, E 1, …` is the vector of these nodes. -/
theorem nodes_eq_ofFn {n : Usize} (a : Std.Array (Std.Array U8 20#usize) n) (E : Nat → Node)
    (h : ∀ j < n.val, node a.val[j]! = E j) :
    nodes a.val = (Vector.ofFn fun i : Fin n.val => E i.val).toArray := by
  apply Array.ext
  · simp
  · intro i h1 h2
    have hi : i < n.val := by simpa using h2
    have hl : i < a.val.length := by simpa using hi
    have e : (Vector.ofFn fun i : Fin n.val => E i.val).toArray[i] = E i := by simp
    rw [e, ← h i hi, getElem!_pos a.val i hl]
    simp [nodes]

end Refinement
