-- Hand-written: the functions that fv/scripts/extract.sh leaves without a body. They are the
-- Rust functions that call the `blake2` crate, two constructors that the extraction cannot
-- tell from them, functions of `core` and `alloc` that the Aeneas library does not model, and
-- the three `zeroize` functions of the `zeroize` crate. FunsExternal_Template.lean has the
-- declarations they replace.
import Aeneas
import Extracted.Types
import BonsaiSpec.Concrete.Blake2
import BonsaiSpec.Scheme.Address
import Refinement.Bytes

/-!
# External functions

`Extracted/Funs.lean` imports this file. It defines every function that the generated model
calls and that Aeneas does not translate. Each definition is a statement about Rust code that
no proof checks: together with `Extracted/TypesExternal.lean` and `Refinement/Bytes.lean` this
file is the trusted part of the model.

Each definition states the following about its Rust function, for all arguments:

- if the definition returns `ok v`, the Rust function returns `v`;
- if the Rust function panics, the definition fails.

A definition may fail where the Rust function returns: there it says nothing. Five kinds of
definitions do. `DigitSearch.digest` fails on an empty input. `RangeFrom::next` and the sum of
`u32` values fail on an integer overflow, where Rust panics only if overflow checks are on.
`KeyedBlake2b::update` and `KeyedBlake2b::finalize_into` fail on a state that is finalized.
`split_off_mut` fails for a range that is not `..end`. `as_flattened` fails for a slice whose
elements together are more than the largest `usize`, which no Rust slice holds. A refinement
theorem shows that the model of a Rust function returns `ok`, so every call it makes returns `ok`,
and the Rust function makes the same calls with the same results.

The sections after the two plain constructors define the items of the signer: the keyed BLAKE2b
of `src/backend.rs`, the functions of `core` and `alloc` that the signer adds, and the `zeroize`
crate.

## The BLAKE2 boundary

Nine methods of `src/hash.rs` and `src/wots.rs` call the `blake2` crate. The extraction leaves
their bodies out, and each is defined here as RFC 7693 BLAKE2 of
`BonsaiSpec/Concrete/Blake2.lean` on the bytes that the Rust method hashes.

A BLAKE2 state of the model is the personalization of the state and the bytes it has compressed
(`Extracted/TypesExternal.lean`). A method that continues a state and finalizes it is defined as
the one-shot hash, with that personalization, of those bytes followed by the bytes it adds. An
incremental BLAKE2 computes this when it compresses no block as the last one before the input
ends, that is, when at least one byte follows the compressed blocks. `Hashes::new` and
`DigitSearch::new` compress one whole block. `Hashes::f`, `Hashes::h` and `Hashes::t` then add
the 22-byte address and the nodes, so at least 22 bytes follow. `DigitSearch::digest` adds its
argument, and its definition fails for an empty argument.

- `Hashes::new` compresses the public seed, padded with zero bytes to one block: 64 bytes into
  the BLAKE2s state `short` and 128 bytes into the BLAKE2b state `long`. Both have the default
  parameter block: no key, the all-zero personalization, and digest lengths 32 and 64.
- `Hashes::f`, `Hashes::h` and `Hashes::t` continue a copy of `short` or `long` with the address
  and the nodes, finalize, and keep the first 20 bytes of the digest.
- `PersonalizedBlake2b512` is unkeyed BLAKE2b-512 with a 16-byte personalization, as an
  incremental hash: `new`, `chain_update` and `finalize`. The Rust value holds a state and a
  block buffer, and `chain_update` compresses the blocks that fill up. The model does not follow
  that split. It keeps every byte written so far in `buffer` and none in `core.input`, and
  `finalize` hashes them all.
- `DigitSearch::new` compresses the first 64-byte block of the digit hash: the public seed, the
  22-byte address of the one-time key, the signed node and the two high bytes of the counter.
  Its state has the 8-byte personalization `ZPQWOTv1` and digest length 32. `DigitSearch::digest`
  continues a copy with the two low bytes of the counter and finalizes.

## The two plain constructors

Charon 0.1.338 cannot name an inherent impl in a pattern, so `--opaque` selects the constructors
of `Hashes` and `PersonalizedBlake2b512` by the pattern `hash::_::new`, which also selects
`Position::new` and `MessageWithContext::new` (fv/scripts/extract.sh). These two call no hash.
`Position.new` below is the Lean that Aeneas writes for the body of `Position::new` when it is
not opaque, with the array `HEIGHTS` written out.

## Functions of `core`

The Rust code uses six functions of `core` that the Aeneas Lean library (`Aeneas.Std`) has no
model of. Each is defined here from its source in the Rust standard library, in the style of the
library: `[T; N] == &[U]`, `[T; N]::into_iter` and the `next` of its iterator, the default
`Iterator::fold` and `Iterator::sum`, `u32: Sum<&u32>`, and the `next` of `RangeFrom`.

Rust checks integer overflow in debug builds and wraps in release builds. The Aeneas library
models every overflow as a failure, and so do `RangeFrom::next` and the sum below. The
refinement theorem shows that the model does not fail, so no overflow occurs and the two build
modes agree.
-/

namespace zpq_blake2_160

open Aeneas Aeneas.Std Result ControlFlow
open Refinement.Bytes
open BonsaiSpec.Concrete.Blake2 (blake2s blake2b)

/-! ## Functions of `core` -/

/-- Whether `eq` holds at each index of two lists of the same length, as `==` of Rust slices
computes it: the first unequal pair gives `false`. -/
def core.slice.listEq {T : Type _} {U : Type _} (eq : T → U → Result Bool) :
    List T → List U → Result Bool
  | [], [] => ok true
  | x :: xs, y :: ys => do
    let b ← eq x y
    if b then core.slice.listEq eq xs ys else ok false
  | _, _ => ok false

/-- [core::array::equality::{impl core::cmp::PartialEq<&'_0 [U]> for [T; N]}::eq]: `a == s` for
an array `a` and a slice `s`. Rust first converts the slice to an array of `N` elements: a slice
of another length is not equal. It then compares the elements in order. -/
def Array.Insts.CoreCmpPartialEqShared0Slice.eq {T : Type _} {U : Type _} {N : Std.Usize}
    (cmpPartialEqInst : core.cmp.PartialEq T U) (a : Array T N) (s : Slice U) : Result Bool :=
  if s.length = N.val then core.slice.listEq cmpPartialEqInst.eq a.val s.val else ok false

/-- [core::array::iter::{impl IntoIterator for [T; N]}::into_iter]: the iterator of an array by
value. It returns the elements in order. -/
def Array.Insts.CoreIterTraitsCollectIntoIteratorTIntoIter.into_iter {T : Type}
    {N : Std.Usize} (a : Array T N) : Result (core.array.iter.IntoIter T N) :=
  ok { rest := a.val }

/-- [core::array::iter::{impl Iterator for IntoIter<T, N>}::next]: the next element of the array,
or `none` after the last. -/
def core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.next {T : Type}
    {N : Std.Usize} (self : core.array.iter.IntoIter T N) :
    Result ((Option T) × (core.array.iter.IntoIter T N)) :=
  match self.rest with
  | [] => ok (none, self)
  | x :: rest => ok (some x, { rest })

/-- [core::iter::traits::iterator::Iterator::fold], the default method:

```rust
let mut accum = init;
while let Some(x) = self.next() {
    accum = f(accum, x);
}
accum
```
-/
def core.iter.traits.iterator.Iterator.fold.default {Self : Type _} {B : Type _} {F : Type _}
    {Clause0_Item : Type _}
    (IteratorInst : core.iter.traits.iterator.Iterator Self Clause0_Item)
    (opsfunctionFnMutFPairBInst : core.ops.function.FnMut F (B × Clause0_Item) B)
    (self : Self) (init : B) (f : F) : Result B :=
  loop
    (fun ((iter, accum, f) : Self × B × F) => do
      let (o, iter1) ← IteratorInst.next iter
      match o with
      | none => ok (done accum)
      | some x =>
        let (accum1, f1) ← opsfunctionFnMutFPairBInst.call_mut f (accum, x)
        ok (cont (iter1, accum1, f1)))
    (self, init, f)

/-- [core::iter::traits::iterator::Iterator::sum], the default method: `Sum::sum(self)`. -/
def core.iter.traits.iterator.Iterator.sum.default {Self : Type} {S : Type _}
    {Clause0_Item : Type _}
    (IteratorInst : core.iter.traits.iterator.Iterator Self Clause0_Item)
    (accumSumInst : core.iter.traits.accum.Sum S Clause0_Item) (self : Self) : Result S :=
  accumSumInst.sum IteratorInst self

/-- [core::iter::traits::accum::{impl Sum<&'a u32> for u32}::sum]: `iter.fold(0, |a, b| a + b)`.
The sum fails if it overflows `u32`. -/
def U32.Insts.CoreIterTraitsAccumSumSharedAU32.sum {I : Type _}
    (iteratorIteratorISharedAU32Inst : core.iter.traits.iterator.Iterator I Std.U32)
    (iter : I) : Result Std.U32 :=
  loop
    (fun ((iter, accum) : I × Std.U32) => do
      let (o, iter1) ← iteratorIteratorISharedAU32Inst.next iter
      match o with
      | none => ok (done accum)
      | some x =>
        let accum1 ← accum + x
        ok (cont (iter1, accum1)))
    (iter, 0#u32)

/-- [core::iter::range::{impl Iterator for RangeFrom<A>}::next]:

```rust
let n = Step::forward(self.start.clone(), 1);
Some(mem::replace(&mut self.start, n))
```

It returns the start and advances it by one. It fails if the start has no successor: there
`Step::forward` panics when overflow checks are on. -/
def core.ops.range.RangeFrom.Insts.CoreIterTraitsIteratorIterator.next {A : Type _}
    (StepInst : core.iter.range.Step A) (self : core.ops.range.RangeFrom A) :
    Result ((Option A) × (core.ops.range.RangeFrom A)) := do
  let start ← StepInst.cloneInst.clone self.start
  let n ← StepInst.forward_checked start 1#usize
  match n with
  | none => fail .integerOverflow
  | some n => ok (some start, { start := n })

/-! ## The BLAKE2 boundary -/

/-- The first 20 bytes of a digest, as a Rust node: `truncate` of `src/hash.rs` on a digest. -/
def hash.firstNode {n : Nat} (digest : Vector UInt8 n) (h : 20 ≤ n) : Array Std.U8 20#usize :=
  toArray (Vector.ofFn fun i : Fin 20 => digest[i]) rfl

/-- [zpq_blake2_160::hash::{zpq_blake2_160::hash::Hashes}::new]: the BLAKE2s-256 state and the
BLAKE2b-512 state, both with the default parameter block, after one block: the public seed
followed by 44 zero bytes, and by 108 zero bytes. -/
def hash.Hashes.new (pk_seed : Array Std.U8 20#usize) : Result hash.Hashes :=
  ok
    { pk_seed
      short :=
        { person := _root_.Array.replicate 8 0
          input := ofArray pk_seed ++ _root_.Array.replicate 44 0 }
      long :=
        { person := _root_.Array.replicate 16 0
          input := ofArray pk_seed ++ _root_.Array.replicate 108 0 } }

/-- [zpq_blake2_160::hash::{zpq_blake2_160::hash::Hashes}::f]: the first 20 bytes of BLAKE2s-256
of the bytes of `short`, the address and the node. -/
def hash.Hashes.f (self : hash.Hashes) (address : Array Std.U8 22#usize)
    (value : Array Std.U8 20#usize) : Result (Array Std.U8 20#usize) :=
  ok (hash.firstNode
    (blake2s 32 #[] self.short.person (self.short.input ++ ofArray address ++ ofArray value))
    (by decide))

/-- [zpq_blake2_160::hash::{zpq_blake2_160::hash::Hashes}::h]: the first 20 bytes of BLAKE2s-256
of the bytes of `short`, the address, the left node and the right node. -/
def hash.Hashes.h (self : hash.Hashes) (address : Array Std.U8 22#usize)
    (left right : Array Std.U8 20#usize) : Result (Array Std.U8 20#usize) :=
  ok (hash.firstNode
    (blake2s 32 #[] self.short.person
      (self.short.input ++ ofArray address ++ ofArray left ++ ofArray right))
    (by decide))

/-- [zpq_blake2_160::hash::{zpq_blake2_160::hash::Hashes}::t]: the first 20 bytes of BLAKE2b-512
of the bytes of `long`, the address and the nodes in order. -/
def hash.Hashes.t (self : hash.Hashes) (address : Array Std.U8 22#usize)
    (nodes : Slice (Array Std.U8 20#usize)) : Result (Array Std.U8 20#usize) :=
  ok (hash.firstNode
    (blake2b 64 #[] self.long.person (self.long.input ++ ofArray address ++ ofArrays nodes.val))
    (by decide))

/-- [zpq_blake2_160::hash::{zpq_blake2_160::hash::PersonalizedBlake2b512}::new]: unkeyed
BLAKE2b-512 with the personalization, before any input. -/
def hash.PersonalizedBlake2b512.new (personalization : Array Std.U8 16#usize) :
    Result hash.PersonalizedBlake2b512 :=
  ok { core := { person := ofArray personalization, input := #[] }, buffer := #[] }

/-- [zpq_blake2_160::hash::{zpq_blake2_160::hash::PersonalizedBlake2b512}::chain_update]: the
hash after `input` is written to it. -/
def hash.PersonalizedBlake2b512.chain_update (self : hash.PersonalizedBlake2b512)
    (input : Slice Std.U8) : Result hash.PersonalizedBlake2b512 :=
  ok { self with buffer := self.buffer ++ ofSlice input }

/-- [zpq_blake2_160::hash::{zpq_blake2_160::hash::PersonalizedBlake2b512}::finalize]: the 64-byte
BLAKE2b digest, with the personalization of the hash, of the bytes written to it. -/
def hash.PersonalizedBlake2b512.finalize (self : hash.PersonalizedBlake2b512) :
    Result (Array Std.U8 64#usize) :=
  ok (toArray (blake2b 64 #[] self.core.person (self.core.input ++ self.buffer)) rfl)

/-- The 8-byte BLAKE2s personalization of the digit hash, `WOTS_PERSONALIZATION` of
`src/params.rs`: the ASCII bytes of `ZPQWOTv1`. -/
def wots.DigitSearch.personalization : _root_.Array UInt8 :=
  #[0x5a, 0x50, 0x51, 0x57, 0x4f, 0x54, 0x76, 0x31]

/-- The 22 bytes of `key.address(Kind::WotsChain, [key.leaf, 0, 0])`, which `DigitSearch::new`
writes to its block: the address encoding of the specification for the layer as one byte, the
tree number, type 0 and the words `(leaf, 0, 0)`. The cast `layer as u8` keeps the low byte. -/
def wots.DigitSearch.address (key : hash.Position) : _root_.Array UInt8 :=
  BonsaiSpec.Scheme.Address.encode
    { layer := key.layer.val.toUInt8
      tree := key.tree.val.toUInt64
      type := .chain
      a := key.leaf.val.toUInt32
      b := 0
      c := 0 }

/-- [zpq_blake2_160::wots::{zpq_blake2_160::wots::DigitSearch}::new]: the BLAKE2s-256 state with
the personalization `ZPQWOTv1` after one block: the public seed, the address of the one-time
key, the signed node and the two bytes `high`. The Rust function copies `high` into the last two
bytes of the block and panics if `high` is not two bytes. -/
def wots.DigitSearch.new (seed : Array Std.U8 20#usize) (key : hash.Position)
    (message : Array Std.U8 20#usize) (high : Slice Std.U8) : Result wots.DigitSearch :=
  if high.length = 2 then
    ok
      { person := wots.DigitSearch.personalization
        input := ofArray seed ++ wots.DigitSearch.address key ++ ofArray message ++ ofSlice high }
  else fail .panic

/-- [zpq_blake2_160::wots::{zpq_blake2_160::wots::DigitSearch}::digest]: the 32-byte BLAKE2s
digest, with the personalization of the state, of its bytes followed by `low`, for `low` of 1 to
64 bytes. The Rust function puts `low` into a block buffer and panics if `low` is longer than one
block, 64 bytes. For an empty `low` it returns a value that this model does not describe (it
compresses an empty last block after the block of the state), and the model fails. -/
def wots.DigitSearch.digest (self : wots.DigitSearch) (low : Slice Std.U8) :
    Result (Array Std.U8 32#usize) :=
  if 0 < low.length ∧ low.length ≤ 64 then
    ok (toArray (blake2s 32 #[] self.person (self.input ++ ofSlice low)) rfl)
  else fail .panic

/-! ## The two plain constructors -/

/-- [zpq_blake2_160::hash::{zpq_blake2_160::hash::Position}::new]:

```rust
let height = HEIGHTS[layer];
Self { layer, tree: index >> height, leaf: index & ((1 << height) - 1) }
```

with `HEIGHTS = [8, 8, 16]`. It fails for a layer above 2. -/
def hash.Position.new (layer : Std.Usize) (index : Std.U32) : Result hash.Position := do
  let height ← Array.index_usize (Array.make 3#usize [ 8#usize, 8#usize, 16#usize ]) layer
  let i ← index >>> height
  let i1 ← 1#u32 <<< height
  let i2 ← i1 - 1#u32
  let i3 ← lift (index &&& i2)
  ok { layer, tree := i, leaf := i3 }

/-- [zpq_blake2_160::hash::{zpq_blake2_160::hash::MessageWithContext<'a>}::new]:

```rust
Some(Self { header: [0, u8::try_from(context.len()).ok()?], context, message })
```

`none` for a context longer than 255 bytes. Otherwise the header is a zero byte and the length
of the context as one byte. -/
def hash.MessageWithContext.new (context message : Slice Std.U8) :
    Result (Option hash.MessageWithContext) :=
  if context.length ≤ 255 then
    ok (some
      { header := Array.make 2#usize [ 0#u8, UScalar.cast .U8 (Slice.len context) ]
        context
        message })
  else ok none

/-! ## The keyed BLAKE2b of the signer

`KeyedBlake2b` of `src/backend.rs` is BLAKE2b-512 with a key of 20 or 40 bytes and a
personalization of at most 16 bytes, as an incremental hash: `personalized`, `update` and
`finalize_into`. `personalized` panics unless the key has 20 or 40 bytes, the prefix is not empty
and the personalization has at most 16 bytes. So at least one byte follows the key block, and
`finalize_into` computes the one-shot keyed hash of the bytes written. After `finalize_into` the
Rust state is not a state of the hash; the model marks it and fails on a further call. -/

/-- [zpq_blake2_160::backend::{zpq_blake2_160::backend::KeyedBlake2b}::personalized]: keyed
BLAKE2b-512 with the personalization, after the bytes `prefix`. -/
def backend.KeyedBlake2b.personalized (key personalization «prefix» : Slice Std.U8) :
    Result backend.KeyedBlake2b :=
  if (key.length = 20 ∨ key.length = 40) ∧ 0 < «prefix».length ∧ personalization.length ≤ 16 then
    ok
      { key := ofSlice key
        person := ofSlice personalization
        input := ofSlice «prefix»
        finalized := false }
  else fail .panic

/-- [zpq_blake2_160::backend::{zpq_blake2_160::backend::KeyedBlake2b}::update]: the state after
`input` is written to it. -/
def backend.KeyedBlake2b.update (self : backend.KeyedBlake2b) (input : Slice Std.U8) :
    Result backend.KeyedBlake2b :=
  if self.finalized then fail .panic else ok { self with input := self.input ++ ofSlice input }

/-- [zpq_blake2_160::backend::{zpq_blake2_160::backend::KeyedBlake2b}::finalize_into]: writes to
`tag` the 64-byte BLAKE2b digest, with the key and the personalization of the state, of the bytes
written to it. -/
def backend.KeyedBlake2b.finalize_into (self : backend.KeyedBlake2b)
    (_tag : Array Std.U8 64#usize) : Result (backend.KeyedBlake2b × (Array Std.U8 64#usize)) :=
  if self.finalized then fail .panic
  else
    ok ({ self with finalized := true }, toArray (blake2b 64 self.key self.person self.input) rfl)

/-- [zpq_blake2_160::backend::{impl core::clone::Clone for
zpq_blake2_160::backend::KeyedBlake2b}::clone], the derived `Clone`: a copy of the state. -/
def backend.KeyedBlake2b.Insts.CoreCloneClone.clone (self : backend.KeyedBlake2b) :
    Result backend.KeyedBlake2b :=
  ok self

/-! ## Functions of `core` and `alloc` that the signer adds -/

/-- [core::iter::traits::iterator::Iterator::find_map], the default method:

```rust
self.try_fold((), check(f)).break_value()
```

where `check(f)` breaks with `x` when `f` returns `Some(x)` and continues on `None`, and the
default `try_fold` is

```rust
let mut accum = init;
while let Some(x) = self.next() {
    accum = f(accum, x)?;
}
try { accum }
```

It returns the first `Some` that `f` returns on the elements in order, or `None` after the last
element, and leaves the iterator after the last element it took. The signer calls it on
`RangeInclusive<u16>`, whose `try_fold` is specialized: it takes the same elements in the same
order and leaves the same iterator. -/
def core.iter.traits.iterator.Iterator.find_map.default {Self : Type _} {B : Type _}
    {F : Type _} {Clause0_Item : Type _}
    (IteratorInst : core.iter.traits.iterator.Iterator Self Clause0_Item)
    (opsfunctionFnMutFTupleClause0_ItemOptionInst :
      core.ops.function.FnMut F Clause0_Item (Option B))
    (self : Self) (f : F) : Result ((Option B) × Self) :=
  loop
    (fun ((iter, f) : Self × F) => do
      let (o, iter1) ← IteratorInst.next iter
      match o with
      | none => ok (done (none, iter1))
      | some x =>
        let (r, f1) ← opsfunctionFnMutFTupleClause0_ItemOptionInst.call_mut f x
        match r with
        | some b => ok (done (some b, iter1))
        | none => ok (cont (iter1, f1)))
    (self, f)

/-- [core::num::{u32}::count_ones]: the number of one bits of `self`, the sum of its 32 bits. -/
def core.num.U32.count_ones (self : Std.U32) : Result Std.U32 :=
  ok ⟨BitVec.ofNat 32 ((List.range 32).map fun j => self.val / 2 ^ j % 2).sum⟩

/-- [core::slice::{[T]}::split_off_mut], for a range whose bound is `End`, that is `..end`:

```rust
let (direction, split_index) = split_point_of(range)?;
if split_index > self.len() {
    return None;
}
let (front, back) = mem::take(self).split_at_mut(split_index);
match direction {
    Direction::Front => {
        *self = back;
        Some(front)
    }
    ..
}
```

`split_point_of` gives `(Direction::Front, end)` for the bound `(End, end)`, which is the bound
of a range `..end` (`RangeTo::bound`, translated in `Extracted/Funs.lean`). `self` is a mutable
reference to a mutable slice. The model takes the slice and returns three values: the result,
the slice that `self` holds afterwards, and the function that gives the whole slice back from
the final values of these two.

- For `end` at most the length, the result is the first `end` elements and `self` holds the
  rest. The whole slice is then the final front followed by the final rest. The two keep their
  lengths; for other lengths the function returns the slice unchanged.
- For a larger `end`, the result is `None` and `self` keeps the slice.

The model fails for the bounds `StartInclusive` and `EndInclusive`, which it does not
describe. -/
def core.slice.Slice.split_off_mut {T : Type _} {R : Type _}
    (opsrangeOneSidedRangeRUsizeInst : core.ops.range.OneSidedRange R Std.Usize)
    (self : Slice T) (range : R) :
    Result ((Option (Slice T)) × (Slice T) × (Slice T → Option (Slice T) → Slice T)) := do
  let (bound, split_index) ← opsrangeOneSidedRangeRUsizeInst.bound range
  match bound with
  | .End =>
    if hle : split_index.val ≤ self.length then
      ok (some (Slice.from (self.val.take split_index.val) (by scalar_tac)),
        Slice.from (self.val.drop split_index.val) (by scalar_tac),
        fun rest front =>
          match front with
          | some front =>
            if h : front.length = split_index.val ∧
                rest.length = self.length - split_index.val then
              Slice.from (front.val ++ rest.val) (by
                have := self.property
                simp only [Slice.length] at h hle
                simp only [List.length_append]
                omega)
            else self
          | none => self)
    else ok (none, self, fun self' _ => self')
  | _ => fail .panic

/-- [core::slice::{[[T; N]]}::as_flattened]: the elements of the arrays, in order. Rust computes
the length `self.len() * N` and panics if it overflows `usize`, which happens only for a
zero-sized `T`. The model fails if the length is above the largest `usize`. -/
def core.slice.SliceArray.as_flattened {T : Type _} {N : Std.Usize}
    (self : Slice (Array T N)) : Result (Slice T) :=
  if h : (self.val.flatMap Array.val).length ≤ Std.Usize.max then
    ok (Slice.from (self.val.flatMap Array.val) h)
  else fail .panic

/-- [alloc::vec::{alloc::vec::Vec<T>}::as_slice]: the elements of the vector as a slice. -/
def alloc.vec.Vec.as_slice {T : Type _} (_A : Type _) (self : alloc.vec.Vec T) :
    Result (Slice T) :=
  ok (alloc.vec.Vec.deref self)

/-- [alloc::vec::{alloc::vec::Vec<T>}::as_mut_slice]: the elements of the vector as a mutable
slice, `&mut self[..]`, as the library's `Vec::deref_mut`: the slice, and the vector of the slice
written back. -/
def alloc.vec.Vec.as_mut_slice {T : Type _} (_A : Type _) (self : alloc.vec.Vec T) :
    Result ((Slice T) × (Slice T → alloc.vec.Vec T)) :=
  ok (alloc.vec.Vec.deref_mut self)

/-! ## The `zeroize` crate

`zeroize` writes the default value over a value. The model has no drops, so the wipes that
`Zeroizing` and the `Drop` impls of the crate run when a value goes out of scope are not in it,
and no function of the model calls `zeroize`. The three `zeroize` functions below are the fields
of the trait instances that `Zeroizing::new`, `deref` and `deref_mut` take. The type `Zeroizing`
and these three functions are translated in `Extracted/Types.lean` and `Extracted/Funs.lean`. -/

set_option linter.dupNamespace false in
/-- [zeroize::{impl zeroize::Zeroize for Z}::zeroize], for `Z: DefaultIsZeroes`: the value
becomes `Z::default()`. -/
def zeroize.Zeroize.Blanket.zeroize {Z : Type _}
    (DefaultIsZeroesInst : zeroize.DefaultIsZeroes Z) (_self : Z) : Result Z :=
  DefaultIsZeroesInst.coredefaultDefaultInst.default

/-- `zeroize` of each element of a list, in order. -/
def zeroize.zeroizeList {Z : Type _} (zeroize : Z → Result Z) :
    (l : List Z) → Result { r : List Z // r.length = l.length }
  | [] => ok ⟨[], rfl⟩
  | x :: xs => do
    let y ← zeroize x
    let ys ← zeroize.zeroizeList zeroize xs
    ok ⟨y :: ys.val, by simp [ys.property]⟩

/-- [zeroize::{impl zeroize::Zeroize for [Z; N]}::zeroize]: `zeroize` of each element, in
order. -/
def Array.Insts.ZeroizeZeroize.zeroize {Z : Type _} {N : Std.Usize}
    (ZeroizeInst : zeroize.Zeroize Z) (self : Array Z N) : Result (Array Z N) := do
  let r ← zeroize.zeroizeList ZeroizeInst.zeroize self.val
  ok (Array.from r.val (by rw [r.property]; exact self.property))

/-- [zeroize::{impl zeroize::Zeroize for alloc::vec::Vec<Z>}::zeroize]: `zeroize` of each
element, in order, then `clear`: the vector becomes empty. The function also wipes the spare
capacity, which the model of a vector does not have. -/
def alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize {Z : Type _}
    (ZeroizeInst : zeroize.Zeroize Z) (self : alloc.vec.Vec Z) : Result (alloc.vec.Vec Z) := do
  let _ ← zeroize.zeroizeList ZeroizeInst.zeroize self.val
  ok (alloc.vec.Vec.new Z)

end zpq_blake2_160
