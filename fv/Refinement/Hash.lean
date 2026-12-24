import Refinement.Core

/-!
# Refinement of `src/common/hash.rs`

One lemma per function of the model of `src/common/hash.rs`: the reader, `truncate`, `bits`, positions
and addresses, the message with its context, the hash roles F, H and T, `fold_path` and the
message digest. The section on the BLAKE2 states gives the definitions of `src/blake2_core.rs`
in `Extracted/FunsExternal.lean` as lemmas that the hash roles and `DigitSearch` use.

The model is of the crate with the `sign` feature, where `Hashes::f` and `Hashes::f_into` hold
their buffers in `Zeroizing`, which wipes them on drop. The model translates `Zeroizing` from
the `zeroize` crate and has no drops: the first section shows that it returns its value
unchanged.
-/

namespace Refinement

open Aeneas Aeneas.Std Result ControlFlow
open Refinement.Bytes
open BonsaiSpec.Scheme
open zpq_blake2_160

/-! ## `Zeroizing` -/

/-- `Zeroizing::new` returns the value. -/
@[simp] theorem zeroizing_new {Z : Type} (z : Z) : zeroize.Zeroizing.new z = ok z := rfl

/-- `Zeroizing::deref` returns the value. -/
@[simp] theorem zeroizing_deref {Z : Type} (z : zeroize.Zeroizing Z) :
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref z = ok z := rfl

/-- `Zeroizing::deref_mut` returns the value, and writes a value back as it is. -/
@[simp] theorem zeroizing_deref_mut {Z : Type} (z : zeroize.Zeroizing Z) :
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut z = ok (z, fun v => v) := rfl

/-! ## Reader and truncation -/

/-- `Reader::take` returns the first `len` bytes and leaves the rest. -/
@[step]
theorem Reader.take_spec (self : hash.Reader) (len : Usize) (h : len.val ≤ self.length) :
    hash.Reader.take self len
      ⦃ head rest => head.val = self.val.take len.val ∧ rest.val = self.val.drop len.val ⦄ := by
  unfold hash.Reader.take
  step*

/-- `truncate` returns the first 20 bytes of a slice of at least 20 bytes. -/
@[step]
theorem truncate_spec (digest : Slice U8) (h : 20 ≤ digest.length) :
    hash.truncate digest ⦃ r => r.val = digest.val.take 20 ⦄ := by
  unfold hash.truncate
  step*
  · simp [global_simps]; scalar_tac
  · simp_all [global_simps]
  · simp_all [global_simps]

/-- `a[..]` of a Rust array is the array as a slice. -/
@[step]
theorem array_index_full_spec {T : Type} {N : Usize} (a : Std.Array T N) :
    core.array.Array.index (core.ops.index.IndexSlice (core.slice.index.SliceIndexRangeFullSlice T))
      a () ⦃ s => s = a.to_slice ⦄ := by
  simp [core.array.Array.index, core.ops.index.IndexSlice, core.slice.index.Slice.index]

/-- `Reader::node` returns the first 20 bytes and leaves the rest. -/
@[step]
theorem Reader.node_spec (self : hash.Reader) (h : 20 ≤ self.length) :
    hash.Reader.node self
      ⦃ a rest => a.val = self.val.take 20 ∧ rest.val = self.val.drop 20 ⦄ := by
  unfold hash.Reader.node
  step*
  · simp [global_simps]; scalar_tac
  · simp_all [global_simps]
  · simp_all [global_simps]

/-! ## Bits -/

/-- `u32::from` of a byte keeps its value. -/
@[step]
theorem FromU32U8_spec (x : U8) :
    lift (core.convert.num.FromU32U8.from x) ⦃ r => r.val = x.val ⦄ := by
  simp [lift]

/-- The closure of `hash::bits` appends one bit of `data` to the bits read so far. -/
theorem bits_closure_spec (data : Slice U8) (start : Nat) (value : U32) (bit : Usize)
    (hb : start ≤ bit.val) (hlen : bit.val < 8 * data.length) (hc : bit.val - start < 32)
    (hv : value.val = bits (ofSlice data) start (bit.val - start)) :
    hash.bits.closure.Insts.CoreOpsFunctionFnMutPairU32UsizeU32.call_mut data (value, bit)
      ⦃ v g => v.val = bits (ofSlice data) start (bit.val + 1 - start) ∧ g = data ⦄ := by
  unfold hash.bits.closure.Insts.CoreOpsFunctionFnMutPairU32UsizeU32.call_mut
  have hlt := bits_lt (ofSlice data) start (bit.val - start)
  step*
  have hv' : value.val < 2 ^ 31 := by
    have : 2 ^ (bit.val - start) ≤ 2 ^ 31 := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hsub : bit.val + 1 - start = bit.val - start + 1 := by omega
  have hsb : start + (bit.val - start) = bit.val := by omega
  rw [hsub, bits_succ, ← hv, hsb, bit_ofSlice _ _ (by scalar_tac), i8_post, UScalar.val_or,
    i_post, i7_post, i6_post, UScalar.val_and, i5_post, i4_post, i3_post]
  have := bits_step value.val (data.val[bit.val / 8]'(by scalar_tac)).val (7 - bit.val % 8) hv'
  simp_all

/-- `hash::bits` equals the specification's `bits` when the bits lie inside `data` and fit a
`u32`. -/
@[step]
theorem bits_spec (data : Slice U8) (start count : Usize)
    (h : start.val + count.val ≤ 8 * data.length) (hc : count.val ≤ 32)
    (hmax : start.val + count.val ≤ Usize.max) :
    hash.bits data start count ⦃ r => r.val = bits (ofSlice data) start.val count.val ⦄ := by
  unfold hash.bits
  step
  apply WP.spec_mono (fold_range_spec _ start i 0#u32 data
    (fun j acc g => acc.val = bits (ofSlice data) start.val (j - start.val) ∧ g = data)
    (by scalar_tac) (by simp) ?_)
  · rintro r ⟨g, hr, -⟩
    rw [hr, i_post]; congr 1; omega
  · rintro j b g hlo hhi ⟨hb, rfl⟩
    exact bits_closure_spec g start.val b j hlo (by scalar_tac) (by scalar_tac) hb

/-! ## Positions and addresses -/

/-- The array `HEIGHTS` of the generated model holds the three heights. -/
theorem heights_eq :
    params.HEIGHTS = Std.Array.make 3#usize [ 8#usize, 8#usize, 16#usize ] := by
  simp only [global_simps]

/-- `HEIGHTS[layer]` is the height of the layer. -/
@[step]
theorem heights_index_spec (layer : Usize) (h : layer.val < 3) :
    Array.index_usize (Std.Array.make 3#usize [ 8#usize, 8#usize, 16#usize ]) layer
      ⦃ r => r.val = height ⟨layer.val, h⟩ ⦄ := by
  rcases usize_cases3 layer h with rfl | rfl | rfl <;> step* <;> simp_all

/-- `Position::new` equals `position`. -/
@[step]
theorem Position.new_spec (layer : Usize) (index : U32) (h : layer.val < 3) :
    hash.Position.new layer index ⦃ r => PosRel r (position ⟨layer.val, h⟩ (u32 index)) ⦄ := by
  unfold hash.Position.new
  rw [heights_eq]
  step
  have hh : height.val = 8 ∨ height.val = 16 := by
    rcases usize_cases3 layer h with rfl | rfl | rfl <;> simp_all
  rcases hh with hh | hh <;>
  · step*
    constructor
    · rfl
    · apply UInt32.toBitVec_inj.mp
      simp [position, i_post1, hh, ← height_post]
    · apply UInt32.toNat_inj.mp
      simp [position, i3_post, i2_post, i1_post, hh, ← height_post, UScalar.val_and]
      first
        | exact and_mask _ 8 _ _ (by scalar_tac) (by decide)
        | exact and_mask _ 16 _ _ (by scalar_tac) (by decide)

/-- `MessageWithContext::new` is `None` for a context longer than 255 bytes. Otherwise the header
is a zero byte and the length of the context as one byte. -/
theorem MessageWithContext.new_eq (context message : Slice U8) :
    hash.MessageWithContext.new context message =
      ok (if context.length ≤ 255 then
        some ⟨Std.Array.make 2#usize [0#u8, UScalar.cast .U8 (Slice.len context)], context,
          message⟩
      else none) := by
  unfold hash.MessageWithContext.new
  by_cases h : context.length ≤ 255
  · simp [U8.Insts.CoreConvertTryFromUsizeTryFromIntError.try_from, core.result.Result.ok,
      core.option.Option.Insts.CoreOpsTry_traitTry.branch, h]
  · simp [U8.Insts.CoreConvertTryFromUsizeTryFromIntError.try_from, core.result.Result.ok,
      core.option.Option.Insts.CoreOpsTry_traitTry.branch,
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual, h]

/-- `u64::from` of a `u32` zero-extends it. -/
@[step]
theorem FromU64U32_spec (x : U32) :
    lift (core.convert.num.FromU64U32.from x) ⦃ r => r.bv = x.bv.setWidth 64 ⦄ := by
  simp [lift]

/-- The address that the fields of a Rust position give, for any layer: the low byte of the
layer, the tree number, the type and the three words. -/
def rawAddress (k : hash.Position) (type : AddrType) (a b c : UInt32) : Address :=
  { layer := k.layer.val.toUInt8, tree := (u32 k.tree).toUInt64, type, a, b, c }

/-- The address of a Rust position that names the leaf of `p` is the address at `p`. -/
theorem rawAddress_eq (k : hash.Position) (p : Position) (hk : PosRel k p) (type : AddrType)
    (a b c : UInt32) : rawAddress k type a b c = p.address type a b c := by
  simp [rawAddress, Position.address, hk.layer, hk.tree]

/-- `Position::address` returns the 22 bytes of `Address.encode`, for every position. -/
theorem Position.address_raw_spec (k : hash.Position) (kind : hash.Kind) (w0 w1 w2 : U32) :
    hash.Position.address k kind (Std.Array.make 3#usize [w0, w1, w2])
      ⦃ r => ofArray r = (rawAddress k (addrType kind) (u32 w0) (u32 w1) (u32 w2)).encode ⦄ := by
  unfold hash.Position.address
  step*
  have hval : (index_mut_back3 s11).val =
      [i] ++ a.val ++ [i2] ++ a1.val ++ a2.val ++ a3.val := by
    simp [s9_post2, s6_post2, s3_post2, s_post2, out3_post, out1_post, s11_post, s10_post,
      s8_post, s7_post, s5_post, s4_post, s2_post, s1_post, a_post, a1_post, a2_post, a3_post,
      toBEBytes32, toBEBytes64, List.setSlice!]
  have h1 : ofList [i] = #[k.layer.val.toUInt8] := by
    simp [ofList, i_post, layer_byte]
  have h2 : ofList [i2] = #[(addrType kind).byte] := by simp [ofList, i2_post, kind_byte]
  have h3 : UInt64.ofBitVec i1.bv = (u32 k.tree).toUInt64 := by rw [i1_post]; rfl
  have h4 : i3 = w0 := by simp [i3_post]
  have h5 : i4 = w1 := by simp [i4_post]
  have h6 : i5 = w2 := by simp [i5_post]
  simp only [ofArray, hval, ofList_append, a_post, a1_post, a2_post, a3_post, be32_bytes,
    be64_bytes, Address.encode, rawAddress, h1, h2, h3, h4, h5, h6]

/-- `Position::address` returns the 22 bytes of `Address.encode` at the position `p`. -/
@[step]
theorem Position.address_spec (k : hash.Position) (p : Position) (hk : PosRel k p)
    (kind : hash.Kind) (w0 w1 w2 : U32) :
    hash.Position.address k kind (Std.Array.make 3#usize [w0, w1, w2])
      ⦃ r => ofArray r = (p.address (addrType kind) (u32 w0) (u32 w1) (u32 w2)).encode ⦄ := by
  rw [← rawAddress_eq k p hk]
  exact Position.address_raw_spec k kind w0 w1 w2

/-- `Position::tree_node` is the address `Position.treeNode`. -/
@[step]
theorem Position.tree_node_spec (k : hash.Position) (p : Position) (hk : PosRel k p)
    (height index : U32) :
    hash.Position.tree_node k height index
      ⦃ r => ofArray r = (p.treeNode height.val index.val).encode ⦄ := by
  unfold hash.Position.tree_node
  step*
  simp_all [Position.treeNode, toUInt32_val]
  rfl

/-- `Position::fors_node` is the address `Position.forsNode`. -/
@[step]
theorem Position.fors_node_spec (k : hash.Position) (p : Position) (hk : PosRel k p)
    (height index : U32) :
    hash.Position.fors_node k height index
      ⦃ r => ofArray r = (p.forsNode height.val index.val).encode ⦄ := by
  unfold hash.Position.fors_node
  step*
  simp_all [Position.forsNode, toUInt32_val, hk.leaf]
  rfl

/-! ## The BLAKE2 states -/

/-- `Blake2s::personalized` has the personalization and no bytes, for a personalization of at
most 8 bytes. -/
@[step]
theorem Blake2s.personalized_spec (personalization : Slice U8) (h : personalization.length ≤ 8) :
    blake2_core.Blake2s.personalized personalization
      ⦃ r => r.person = ofSlice personalization ∧ r.input = #[] ⦄ := by
  simp [blake2_core.Blake2s.personalized, h]

/-- `Blake2s::compress` appends the block to the bytes of the state. -/
@[step]
theorem Blake2s.compress_spec (self : blake2_core.Blake2s) (block : Std.Array U8 64#usize) :
    blake2_core.Blake2s.compress self block
      ⦃ r => r.person = self.person ∧ r.input = self.input ++ ofArray block ⦄ := by
  simp [blake2_core.Blake2s.compress]

/-- `Blake2s::finalize_into` writes to `out` BLAKE2s-256, with the personalization of the state,
of its bytes followed by `last`, for `last` of 1 to 64 bytes. -/
@[step]
theorem Blake2s.finalize_into_spec (self : blake2_core.Blake2s) (last : Slice U8)
    (h0 : 0 < last.length) (h : last.length ≤ 64) (out : Std.Array U8 32#usize) :
    blake2_core.Blake2s.finalize_into self last out ⦃ r =>
      ofArray r = (BonsaiSpec.Concrete.Blake2.blake2s 32 #[] self.person
        (self.input ++ ofSlice last)).toArray ⦄ := by
  simp [blake2_core.Blake2s.finalize_into, h0, h]

/-- A `Blake2b` without a key and not used up, with the personalization `person`, the bytes
`input` compressed and the bytes `buffer` written. -/
structure Blake2bRel (s : blake2_core.Blake2b) (person input buffer : Bytes) : Prop where
  keyLen : s.keyLen = 0
  person : s.person = person
  input : s.input = input
  buffer : s.buffer = buffer
  finalized : s.finalized = false

/-- `Blake2b::new` without a key has the personalization and no bytes. -/
@[step]
theorem Blake2b.new_spec (personalization : Slice U8) (h : personalization.length ≤ 16) :
    blake2_core.Blake2b.new 0#usize personalization
      ⦃ r => Blake2bRel r (ofSlice personalization) #[] #[] ⦄ := by
  simp [blake2_core.Blake2b.new, h]
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- `Blake2b::compress` before any `update` appends the block to the bytes compressed. -/
@[step]
theorem Blake2b.compress_spec (s : blake2_core.Blake2b) (person input : Bytes)
    (hs : Blake2bRel s person input #[]) (block : Std.Array U8 128#usize) :
    blake2_core.Blake2b.compress s block
      ⦃ r => Blake2bRel r person (input ++ ofArray block) #[] ⦄ := by
  simp [blake2_core.Blake2b.compress, hs.finalized, hs.buffer]
  exact ⟨hs.keyLen, hs.person, by simp [hs.input], rfl, rfl⟩

/-- `Blake2b::update` appends the input to the bytes written. -/
@[step]
theorem Blake2b.update_spec (s : blake2_core.Blake2b) (person input buffer : Bytes)
    (hs : Blake2bRel s person input buffer) (bytes : Slice U8) :
    blake2_core.Blake2b.update s bytes
      ⦃ r => Blake2bRel r person input (buffer ++ ofSlice bytes) ⦄ := by
  simp [blake2_core.Blake2b.update, hs.finalized]
  exact ⟨hs.keyLen, hs.person, hs.input, by simp [hs.buffer], rfl⟩

/-- `Blake2b::finalize_into` without a key, with bytes written, is BLAKE2b-512, with the
personalization, of all the bytes. -/
@[step]
theorem Blake2b.finalize_into_spec (s : blake2_core.Blake2b) (person input buffer : Bytes)
    (hs : Blake2bRel s person input buffer) (h : 0 < buffer.size)
    (out : Std.Array U8 64#usize) :
    blake2_core.Blake2b.finalize_into s out ⦃ _ r =>
      ofArray r = (BonsaiSpec.Concrete.Blake2.blake2b 64 #[] person (input ++ buffer)).toArray ⦄ := by
  have hb : buffer ≠ #[] := by
    intro h'
    simp [h'] at h
  obtain ⟨k, p, i, b, f⟩ := s
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hs
  simp [blake2_core.Blake2b.finalize_into, hb]

/-- The derived `clone` of `Blake2b` is the state. -/
@[step]
theorem Blake2b.clone_spec (s : blake2_core.Blake2b) :
    blake2_core.Blake2b.Insts.CoreCloneClone.clone s ⦃ r => r = s ⦄ := by
  simp [blake2_core.Blake2b.Insts.CoreCloneClone.clone]

/-- A list of Rust arrays of `N` elements has `N` elements per array. -/
theorem length_flatMap_val {T : Type} {N : Usize} (l : List (Std.Array T N)) :
    (l.flatMap Std.Array.val).length = N.val * l.length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp [List.flatMap_cons, ih]
    ring

/-- `as_flattened` gives the elements of the arrays in order. -/
@[step]
theorem as_flattened_spec {T : Type} {N : Usize} (s : Slice (Std.Array T N))
    (h : N.val * s.length ≤ Usize.max) :
    core.slice.SliceArray.as_flattened s ⦃ r => r.val = s.val.flatMap Std.Array.val ⦄ := by
  have h' : s.val.length * N.val ≤ Usize.max := by
    rw [Nat.mul_comm]; simpa using h
  simp [core.slice.SliceArray.as_flattened, h']

/-! ## Hash roles -/

/-- The first 20 bytes of an array, as a Rust node, are the first 20 bytes of a digest that the
array holds. -/
theorem node_take {m : Usize} {n : Nat} (d : Vector UInt8 n) (b : Std.Array U8 m)
    (hb : ofArray b = d.toArray) (hn : 20 ≤ n) (a : Std.Array U8 20#usize)
    (ha : a.val = b.val.take 20) : node a = Vector.ofFn fun i : Fin 20 => d[i.val] := by
  have hsize : b.val.length = n := by
    have := congrArg Array.size hb
    simpa [ofArray] using this
  have hm : b.val.length = m.val := by simp
  apply Vector.ext
  intro i hi
  have e : (ofArray b)[i]'(by simp; omega) = d.toArray[i]'(by simp; omega) := by simp [hb]
  simp only [ofArray, ofList, List.getElem_toArray, List.getElem_map,
    Vector.getElem_toArray] at e
  simp [node, ofArray, ofList, ha, e]

/-- `Hashes::f_into` writes to `digest` BLAKE2s-256 of the bytes of the short state followed by
the address and the value. -/
@[step]
theorem Hashes.f_into_spec (hashes : hash.Hashes) (address : Std.Array U8 22#usize)
    (value : Std.Array U8 20#usize) (digest : Std.Array U8 32#usize) :
    hash.Hashes.f_into hashes address value digest ⦃ r =>
      ofArray r = (BonsaiSpec.Concrete.Blake2.blake2s 32 #[] hashes.short.person
        (hashes.short.input ++ ofArray address ++ ofArray value)).toArray ⦄ := by
  unfold hash.Hashes.f_into
  simp only [zeroizing_new, zeroizing_deref_mut, zeroizing_deref, bind_ok]
  step*
  have hval : (index_mut_back1 s5).val = address.val ++ value.val := by
    have ha : address.val.length = 22 := by simp
    have hv : value.val.length = 20 := by simp
    simp [s3_post2, s_post2, s5_post, s4_post, s2_post, s1_post, List.setSlice!,
      ha, hv, List.take_of_length_le]
  have hlast : ofSlice s6 = ofArray address ++ ofArray value := by
    simp [s6_post, ofSlice, ofArray, hval]
  simp [r_post, hlast, Array.append_assoc]

/-- The first 20 bytes of the digest that `Hashes::f_into` writes are F. -/
theorem Hashes.node_f_into (hashes : hash.Hashes) (S : Node) (hS : HashesRel hashes S)
    (address : Std.Array U8 22#usize) (A : Address) (hA : ofArray address = A.encode)
    (value : Std.Array U8 20#usize) (digest : Std.Array U8 32#usize)
    (hd : ofArray digest = (BonsaiSpec.Concrete.Blake2.blake2s 32 #[] hashes.short.person
      (hashes.short.input ++ ofArray address ++ ofArray value)).toArray)
    (a : Std.Array U8 20#usize) (ha : a.val = digest.val.take 20) :
    node a = Id.run (Hashes.blake2.F S A (node value)) := by
  rw [node_take _ digest hd (by decide) a ha]
  simp [Hashes.F, Call.point, Hashes.blake2, hS.short_person, hS.short_input, hA,
    blake2s_empty_person, Array.append_assoc]

/-- `Hashes::f` equals F. -/
@[step]
theorem Hashes.f_spec (hashes : hash.Hashes) (S : Node) (hS : HashesRel hashes S)
    (address : Std.Array U8 22#usize) (A : Address) (hA : ofArray address = A.encode)
    (value : Std.Array U8 20#usize) :
    hash.Hashes.f hashes address value
      ⦃ r => node r = Id.run (Hashes.blake2.F S A (node value)) ⦄ := by
  unfold hash.Hashes.f
  simp only [zeroizing_new, zeroizing_deref_mut, zeroizing_deref, bind_ok]
  step*
  exact Hashes.node_f_into hashes S hS address A hA value a2 a2_post r (by simp [r_post, s_post])

/-- `Hashes::h` equals H. -/
@[step]
theorem Hashes.h_spec (hashes : hash.Hashes) (S : Node) (hS : HashesRel hashes S)
    (address : Std.Array U8 22#usize) (A : Address) (hA : ofArray address = A.encode)
    (left right : Std.Array U8 20#usize) :
    hash.Hashes.h hashes address left right
      ⦃ r => node r = Id.run (Hashes.blake2.H S A (node left) (node right)) ⦄ := by
  unfold hash.Hashes.h
  have offset : 22#usize + params.N = ok 42#usize := by
    rw [show params.N = 20#usize by simp [global_simps]]
    apply eq_ok_of_spec
    step as ⟨i, hi⟩
    apply UScalar.eq_of_val_eq
    scalar_tac
  simp only [offset, bind_ok]
  step*
  have hval : (index_mut_back2 s8).val = address.val ++ left.val ++ right.val := by
    have ha : address.val.length = 22 := by simp
    have hl : left.val.length = 20 := by simp
    have hr : right.val.length = 20 := by simp
    simp [s6_post2, s3_post2, s_post2, s8_post, s7_post, s5_post, s4_post, s2_post, s1_post,
      List.setSlice!, List.take_append, List.drop_append, ha, hl, hr, List.take_of_length_le]
  have hlast : ofSlice s9 = ofArray address ++ ofArray left ++ ofArray right := by
    simp [s9_post, ofSlice, ofArray, hval]
  rw [node_take _ digest1 digest1_post (by decide) _ (by simp [r_post, s10_post])]
  simp [Hashes.H, Call.point, Hashes.blake2, hS.short_person, hS.short_input, hA, hlast,
    blake2s_empty_person, Array.append_assoc]

/-- `Hashes::t` equals T. -/
@[step]
theorem Hashes.t_spec (hashes : hash.Hashes) (S : Node) (hS : HashesRel hashes S)
    (address : Std.Array U8 22#usize) (A : Address) (hA : ofArray address = A.encode)
    (ns : Slice (Std.Array U8 20#usize)) (hn : ns.length ≤ 1000) :
    hash.Hashes.t hashes address ns
      ⦃ r => node r = Id.run (Hashes.blake2.T S A (nodes ns.val)) ⦄ := by
  have hl : Blake2bRel hashes.long #[] (S.toArray ++ zeros 108) #[] :=
    ⟨hS.long_keyLen, hS.long_person, hS.long_input, hS.long_buffer, hS.long_finalized⟩
  unfold hash.Hashes.t
  step as ⟨long, long_post⟩
  subst long_post
  step*
  · simp [s_post]
  · have hs1 : ofSlice s1 = concatNodes (nodes ns.val) := by
      rw [← ofArrays_eq_concatNodes]
      simp [ofSlice, ofArrays, s1_post]
    rw [node_take _ digest1 (by assumption) (by decide) _ (by simp [r_post, s2_post])]
    simp [Hashes.T, Call.point, Hashes.blake2, hA, s_post, hs1, blake2b_empty_person, first20,
      Array.append_assoc]

/-! ## Merkle paths -/

/-- The chunks of a list whose length is `k` times the chunk size: chunk `j` is the `n` elements
from offset `n * j`. -/
theorem toChunksExact_fst {α : Type} (n : Nat) (hn : 0 < n) (k : Nat) (l : List α)
    (h : l.length = n * k) :
    (List.toChunksExact n hn l).1 = (List.range k).map fun j => (l.drop (n * j)).take n := by
  induction k generalizing l with
  | zero =>
    unfold List.toChunksExact
    simp [show l.length < n by omega]
  | succ k ih =>
    unfold List.toChunksExact
    have hge : ¬ l.length < n := by
      have : n * (k + 1) = n * k + n := by ring
      omega
    simp only [hge, ↓reduceDIte]
    rw [ih (l.drop n) (by simp [h]; ring_nf; omega), List.range_succ_eq_map]
    simp [Function.comp_def, Nat.mul_add, Nat.add_comm]

/-- `chunks_exact(20)` of a slice of `20 n` bytes: chunk `j` is the 20 bytes from offset
`20 j`. -/
theorem chunks_exact_spec (path : Slice U8) (n : Nat) (hlen : path.length = 20 * n) :
    ∃ ce, core.slice.Slice.chunks_exact path 20#usize = ok ce ∧
      ce.chunks.map (·.val) = (List.range n).map fun j => (path.val.drop (20 * j)).take 20 := by
  unfold core.slice.Slice.chunks_exact
  simp only [show (20#usize).val > 0 by decide, ↓reduceDIte]
  refine ⟨_, rfl, ?_⟩
  simp only [List.map_map]
  rw [← toChunksExact_fst 20 (by decide) n path.val (by simpa using hlen)]
  conv_rhs => rw [← List.attach_map_subtype_val (List.toChunksExact 20 _ path.val).1]
  apply List.map_congr_left
  rintro ⟨c, hc⟩ -
  simp

/-- `next` of the iterator `(1..).zip(path.chunks_exact(N))` of `fold_path`: the counter
advances, and the next chunk comes with the old counter. -/
theorem zip_next_spec
    (it : core.iter.adapters.zip.Zip (core.ops.range.RangeFrom U32)
      (core.slice.iter.ChunksExact U8))
    (h : it.fst.start.val < U32.max) :
    core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next
      (core.ops.range.RangeFrom.Insts.CoreIterTraitsIteratorIterator core.iter.range.StepU32)
      (core.iter.traits.iterator.IteratorChunksExact U8) it
      ⦃ o it' => it'.fst.start.val = it.fst.start.val + 1 ∧
        match it.snd.chunks with
        | [] => o = none ∧ it'.snd.chunks = []
        | c :: rest => o = some (it.fst.start, c) ∧ it'.snd.chunks = rest ⦄ := by
  unfold core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next
  apply WP.spec_bind (rangeFrom_next_spec it.fst h)
  rintro ⟨oa, a'⟩ ⟨rfl, ha'⟩
  simp only [uncurry, core.slice.iter.IteratorChunksExact.next]
  rcases hc : it.snd.chunks with _ | ⟨c, rest⟩ <;> simp [hc, ha']

/-- The loop of `fold_path`, from a state with the height counter `iter.fst` and the siblings
left in `iter.snd`: it equals `rootFromPath` with the parent hash H at the addresses `addr`,
which the closure `address_at` computes. -/
theorem fold_path_loop_spec {T0 : Type}
    (inst : core.ops.function.Fn T0 (U32 × U32) (Std.Array U8 22#usize))
    (hashes : hash.Hashes) (S : Node) (hS : HashesRel hashes S)
    (address_at : T0) (addr : Nat → Nat → Address)
    (haddr : ∀ h i : U32,
      inst.call address_at (h, i) ⦃ a => ofArray a = (addr h.val i.val).encode ⦄)
    (nd : Std.Array U8 20#usize) (index : U32)
    (iter : core.iter.adapters.zip.Zip (core.ops.range.RangeFrom U32)
      (core.slice.iter.ChunksExact U8))
    (hpos : 1 ≤ iter.fst.start.val)
    (hh : iter.fst.start.val + iter.snd.chunks.length < U32.max)
    (hch : ∀ c ∈ iter.snd.chunks, c.length = 20) :
    hash.fold_path_loop inst iter hashes nd index address_at ⦃ r =>
      node r = Id.run (rootFromPath (fun h i L R => Hashes.blake2.H S (addr h i) L R)
        (iter.fst.start.val - 1) index.val (node nd)
        (iter.snd.chunks.map fun c => nodeAt (ofSlice c) 0)) ⦄ := by
  unfold hash.fold_path_loop
  apply loop.spec_decr_nat
    (measure := fun (p : core.iter.adapters.zip.Zip (core.ops.range.RangeFrom U32)
      (core.slice.iter.ChunksExact U8) × Std.Array U8 20#usize × U32) =>
      p.1.snd.chunks.length)
    (inv := fun (p : core.iter.adapters.zip.Zip (core.ops.range.RangeFrom U32)
      (core.slice.iter.ChunksExact U8) × Std.Array U8 20#usize × U32) =>
      1 ≤ p.1.fst.start.val ∧ p.1.fst.start.val + p.1.snd.chunks.length < U32.max ∧
      (∀ c ∈ p.1.snd.chunks, c.length = 20) ∧
      Id.run (rootFromPath (fun h i L R => Hashes.blake2.H S (addr h i) L R)
        (p.1.fst.start.val - 1) p.2.2.val (node p.2.1)
        (p.1.snd.chunks.map fun c => nodeAt (ofSlice c) 0)) =
      Id.run (rootFromPath (fun h i L R => Hashes.blake2.H S (addr h i) L R)
        (iter.fst.start.val - 1) index.val (node nd)
        (iter.snd.chunks.map fun c => nodeAt (ofSlice c) 0)))
  · rintro ⟨it, nd', index'⟩ ⟨hpos', hh', hch', heq⟩
    simp only at hpos' hh' hch' heq ⊢
    unfold hash.fold_path_loop.body
    step with zip_next_spec
    rcases hc : it.snd.chunks with _ | ⟨c, rest⟩
    · rw [hc] at o_post1 heq
      obtain ⟨rfl, -⟩ := o_post1
      simp only [WP.spec_ok]
      simpa [rootFromPath_nil] using heq
    · rw [hc] at o_post1 heq hh' hch'
      obtain ⟨rfl, hrest⟩ := o_post1
      have hclen : c.length = 20 := hch' c (by simp)
      have e0 : it.fst.start.val - 1 + 1 = it.fst.start.val := by omega
      rw [List.map_cons, rootFromPath_cons, e0] at heq
      simp only
      step as ⟨sibling1, sibling1_post⟩
      step
      have hsib : node sibling1 = nodeAt (ofSlice c) 0 :=
        node_eq_nodeAt sibling1 c.val 0 (by simpa using sibling1_post)
      have hpar : (i = 0#u32) ↔ index'.val % 2 = 0 := by
        rw [UScalar.eq_equiv, i_post, UScalar.val_and]
        simp
      have hpar' := hpar
      by_cases hi : i = 0#u32 <;> simp only [hi, ↓reduceIte, bind_ok] <;>
        simp only [hi, false_iff, true_iff] at hpar' <;>
      · step*
        have e1 : iter1.fst.start.val - 1 = it.fst.start.val := by scalar_tac
        have e2 : index1.val = index'.val / 2 := by
          simp [index1_post, Nat.shiftRight_eq_div_pow]
        refine ⟨by scalar_tac, by simp [hrest] at *; scalar_tac, ?_, ?_, by simp [hrest]⟩
        · intro c' hc'
          exact hch' c' (by simp [hrest] at hc'; simp [hc'])
        · simp [← heq, e1, e2, hrest, node1_post, hpar', a1_post, a2_post, hsib]
  · exact ⟨hpos, hh, hch, rfl⟩

/-- `fold_path` equals `rootFromPath` from height 0 on the `n` nodes of `path`. -/
theorem fold_path_spec {T0 : Type}
    (inst : core.ops.function.Fn T0 (U32 × U32) (Std.Array U8 22#usize))
    (hashes : hash.Hashes) (S : Node) (hS : HashesRel hashes S)
    (address_at : T0) (addr : Nat → Nat → Address)
    (haddr : ∀ h i : U32,
      inst.call address_at (h, i) ⦃ a => ofArray a = (addr h.val i.val).encode ⦄)
    (nd : Std.Array U8 20#usize) (index : U32) (path : Slice U8) (n : Nat)
    (hlen : path.length = 20 * n) (hn : n ≤ 1000) :
    hash.fold_path inst hashes nd index path address_at ⦃ r =>
      node r = Id.run (rootFromPath (fun h i L R => Hashes.blake2.H S (addr h i) L R)
        0 index.val (node nd) (List.ofFn fun j : Fin n => nodeAt (ofSlice path) (20 * j))) ⦄ := by
  obtain ⟨ce, hce, hchunks⟩ := chunks_exact_spec path n hlen
  have hclen : ∀ c ∈ ce.chunks, c.length = 20 := by
    intro c hc
    have : c.val ∈ ce.chunks.map (·.val) := List.mem_map_of_mem hc
    rw [hchunks] at this
    obtain ⟨j, hj, hcj⟩ := List.mem_map.mp this
    have hj' : j < n := by simpa using hj
    have : c.val.length = 20 := by
      rw [← hcj]; simp; scalar_tac
    exact this
  have hnum : ce.chunks.length = n := by
    simpa using congrArg List.length hchunks
  have hnodes : (ce.chunks.map fun c => nodeAt (ofSlice c) 0) =
      List.ofFn fun j : Fin n => nodeAt (ofSlice path) (20 * j) := by
    apply List.ext_getElem
    · simp [hnum]
    · intro j h1 h2
      have hj : j < n := by simpa using h2
      have hcj : (ce.chunks[j]'(by omega)).val = (path.val.drop (20 * j)).take 20 := by
        have := congrArg (fun l => l[j]?) hchunks
        simpa [hj, show j < ce.chunks.length by omega] using this
      simp only [List.getElem_map, List.getElem_ofFn]
      rw [show ofSlice (ce.chunks[j]'(by omega)) = ofList (ce.chunks[j]'(by omega)).val from rfl,
        hcj, nodeAt_take _ _ _ (by omega), nodeAt_drop]
      rfl
  unfold hash.fold_path
  simp only [global_simps, hce, bind_ok,
    core.iter.traits.iterator.Iterator.zip.trait_default,
    core.iter.traits.iterator.Iterator.zip.default,
    core.iter.traits.collect.IntoIterator.Blanket.into_iter]
  have h := fold_path_loop_spec inst hashes S hS address_at addr haddr nd index
    ⟨{ start := 1#u32 }, ce⟩ (by simp) (by simp [hnum]; scalar_tac) hclen
  simpa [hnodes] using h

/-! ## Message digest -/

/-- The bytes of a Rust message with its context: the two header bytes, the context and the
message. -/
def mwcBytes (mwc : hash.MessageWithContext) : Bytes :=
  ofArray mwc.header ++ ofSlice mwc.context ++ ofSlice mwc.message

/-- The Rust personalization of the first digest stage is the specification's. -/
theorem message_personalization :
    ofArray layout.MESSAGE_PERSONALIZATION = messagePersonalization.toArray := by
  simp only [global_simps]
  rfl

/-- The Rust personalization of the digest is the specification's. -/
theorem digest_personalization :
    ofArray layout.DIGEST_PERSONALIZATION = digestPersonalization.toArray := by
  simp only [global_simps]
  rfl

/-- `PersonalizedBlake2b512::new` has the personalization and no bytes. -/
@[step]
theorem PersonalizedBlake2b512.new_spec (personalization : Std.Array U8 16#usize) :
    hash.PersonalizedBlake2b512.new personalization
      ⦃ r => Blake2bRel r (ofArray personalization) #[] #[] ⦄ := by
  unfold hash.PersonalizedBlake2b512.new
  step*
  simpa [s_post] using bb_post

/-- `PersonalizedBlake2b512::chain_update` appends the input to the bytes written. -/
@[step]
theorem PersonalizedBlake2b512.chain_update_spec (self : hash.PersonalizedBlake2b512)
    (person buffer : Bytes) (hs : Blake2bRel self person #[] buffer) (input : Slice U8) :
    hash.PersonalizedBlake2b512.chain_update self input
      ⦃ r => Blake2bRel r person #[] (buffer ++ ofSlice input) ⦄ := by
  unfold hash.PersonalizedBlake2b512.chain_update
  step*

/-- `PersonalizedBlake2b512::finalize` is BLAKE2b-512, with the personalization, of the bytes
written, when there are some. -/
@[step]
theorem PersonalizedBlake2b512.finalize_spec (self : hash.PersonalizedBlake2b512)
    (person buffer : Bytes) (hs : Blake2bRel self person #[] buffer) (h : 0 < buffer.size) :
    hash.PersonalizedBlake2b512.finalize self ⦃ r =>
      ofArray r = (BonsaiSpec.Concrete.Blake2.blake2b 64 #[] person buffer).toArray ⦄ := by
  unfold hash.PersonalizedBlake2b512.finalize
  step*
  simp_all

/-- `hash::inner_hash` equals the first digest stage I. -/
@[step]
theorem inner_hash_spec (randomizer : Std.Array U8 20#usize)
    (public_key : Std.Array U8 40#usize) (mwc : hash.MessageWithContext) :
    hash.inner_hash randomizer public_key mwc ⦃ r =>
      ofArray r = (Id.run (Hashes.blake2.I (node randomizer) (pkOf public_key)
        (mwcBytes mwc))).toArray ⦄ := by
  unfold hash.inner_hash hash.MessageWithContext.parts_in_order
  step*
  · simp [s_post]
  · rw [r_post]
    simp [Hashes.I, Call.point, Hashes.blake2, pkOf_encode, message_personalization, mwcBytes,
      s_post, s1_post, header_post, context_post, message_post, x_post, Array.append_assoc]

/-- `hash::message_hash` equals the message digest D. -/
@[step]
theorem message_hash_spec (randomizer : Std.Array U8 20#usize)
    (public_key : Std.Array U8 40#usize) (mwc : hash.MessageWithContext) :
    hash.message_hash randomizer public_key mwc ⦃ r =>
      ofArray r = (Id.run (messageDigest Hashes.blake2 (node randomizer) (pkOf public_key)
        (mwcBytes mwc))).toArray ⦄ := by
  unfold hash.message_hash
  step*
  · simp [global_simps]
  · simp [s_post]
  · have h1 : ofSlice s1 = (pkOf public_key).S.toArray := by
      rw [pkOf_S]; simp [ofSlice, s1_post, List.slice, global_simps]
    rw [r_post]
    simp [messageDigest, Hashes.D, Call.point, Hashes.blake2, digest_personalization, s_post, h1,
      s2_post, a_post, Array.append_assoc]

/-- The closure of `message_digest` reads the ten bits of one FORS index. -/
theorem message_digest_closure_spec (c : Std.Array U8 64#usize) (i : Usize) (hi : i.val < 18) :
    hash.message_digest.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU32.call_mut c i
      ⦃ v g => v.val = bits (ofArray c) (10 * i.val) 10 ∧ g = c ⦄ := by
  unfold hash.message_digest.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU32.call_mut
  simp only [global_simps]
  step*
  simp_all [Nat.mul_comm]

/-- `hash::message_digest` returns the eighteen FORS indices of D, zero grinding bits and the
position J of D. -/
@[step]
theorem message_digest_spec (randomizer : Std.Array U8 20#usize)
    (public_key : Std.Array U8 40#usize) (mwc : hash.MessageWithContext) :
    hash.message_digest randomizer public_key mwc ⦃ r =>
      (∀ t < 18, r.fors_leaves.val[t]!.val =
        bits (Id.run (messageDigest Hashes.blake2 (node randomizer) (pkOf public_key)
          (mwcBytes mwc))).toArray (10 * t) 10) ∧
      r.grind = 0#u32 ∧
      u32 r.index = positionJ (Id.run (messageDigest Hashes.blake2 (node randomizer)
        (pkOf public_key) (mwcBytes mwc))) ⦄ := by
  unfold hash.message_digest
  simp only [global_simps]
  step
  step
  step with core.array.from_fn.spec_stateless_getElem!
    (post := fun j (v : U32) => v.val = bits (ofArray digest) (10 * j) 10)
  · intro i hi
    exact message_digest_closure_spec digest i hi
  · step*
    refine ⟨?_, ?_, ?_⟩
    · intro t ht
      simp_all
    · have : i1.val = 0 := by simpa using i1_post
      scalar_tac
    · rw [← toUInt32_val, i2_post, s1_post, ofSlice_to_slice, digest_post, fors_bits_post]
      rfl

end Refinement
