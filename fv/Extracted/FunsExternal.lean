-- Hand-written: the functions that fv/scripts/extract.sh leaves without a body. They are the
-- methods of `src/blake2_core.rs`, which call the `blake2` crate, functions of `core` and
-- `alloc` that the Aeneas library does not model, and two items of key generation. The template
-- FunsExternal_Template.lean, which extract.sh writes to target/aeneas/, has the declarations
-- they replace.
import Aeneas
import Extracted.Types
import BonsaiSpec.Concrete.Blake2
import Refinement.Bytes

/-!
# External functions

`Extracted/Funs.lean` imports this file. It defines every function that the generated model
calls and that Aeneas does not translate. The template of `fv/scripts/extract.sh` also declares
four methods of iterator impls of `core` that no generated definition calls, since
`-filter-trait-methods` drops them from the impls: the `fold` of `array::IntoIter`,
`RangeInclusive` and `slice::Iter`, and the `find_map` of `slice::Iter`. It declares as well the
`Drop` impls of `SigningKey` and `SecretInput`, which no generated definition calls either: the
model has no implicit drops, and the one explicit drop is `core::mem::drop` below.

Each definition is a statement about Rust code that no proof checks: together with
`Extracted/TypesExternal.lean` and `Refinement/Bytes.lean` this file is the trusted part of the
model.

Each definition states the following about its Rust function, for all arguments:

- if the definition returns `ok v`, the Rust function returns `v`;
- if the Rust function panics, the definition fails.

A definition may fail where the Rust function returns: there it says nothing. Five kinds of
definitions do. `Blake2s::finalize_into` fails on an empty last block. `Blake2b::compress` fails
after `update`, `Blake2b::finalize_into` without bytes written and on a keyed state whose first
block is not its key, and both they and `Blake2b::update` on a state that is used up.
`RangeFrom::next` and the sum of `u32` values fail on an integer overflow, where Rust panics only
if overflow checks are on. `split_off_mut` fails for a range that is not `..end`. `as_flattened`
fails for a slice whose elements together are more than the largest `usize`, which no Rust slice
holds. A refinement theorem shows that the model of a Rust function returns `ok`, so every call it
makes returns `ok`, and the Rust function makes the same calls with the same results.

The last two sections define the functions of `core` and `alloc` that the signer adds, and the
parameter block and the one drop of key generation.

## The BLAKE2 boundary

`src/blake2_core.rs` holds the only code that calls the `blake2` crate: the BLAKE2s state
`Blake2s` with `personalized`, `compress` and `finalize_into`, and the BLAKE2b state `Blake2b`
with `new`, `compress`, `update`, `finalize_into` and its derived `clone`. The extraction leaves
the module out, and each method is defined here as RFC 7693 BLAKE2 of
`BonsaiSpec/Concrete/Blake2.lean` on the bytes that the state has taken. Everything that builds
these bytes is Rust code that the model translates: the seed block of `Hashes::new`, the last block
of `Hashes::f_into` and `Hashes::h`, the input of `Hashes::t` and of `PersonalizedBlake2b512`, the
truncation to 20 bytes, the first block of the digit hash in `DigitSearch::new`, and for the
signer the key block, the checks on the key and the prefix, and the input of `KeyedBlake2b` in
`src/backend.rs`.

A BLAKE2 state of the model is its parameters and the bytes it has taken
(`Extracted/TypesExternal.lean`). A method that finalizes a state is defined as the one-shot hash,
with those parameters, of those bytes. An incremental BLAKE2 computes this when it compresses no
block as the last one before the input ends, that is, when at least one byte follows the
compressed blocks:

- `Blake2s::compress` compresses a whole block, and `Blake2s::finalize_into` adds `last`, the last
  block; the definition fails for an empty `last`.
- `Blake2b::compress` compresses a whole block, and `Blake2b::update` writes to the block buffer,
  which keeps the last block, of 1 to 128 bytes, until `finalize_into`. The definition of
  `compress` fails after an `update`, and that of `finalize_into` when no byte was written.
- A keyed state compresses its key, padded with zero bytes to one block, as its first block. The
  definition of `finalize_into` reads the key from that block and fails if the block is not a key
  of the state's key length padded with zero bytes.

## Functions of `core`

The verifier uses ten functions of `core` that the Aeneas Lean library (`Aeneas.Std`) has no
model of. Each is defined here from its source in the Rust standard library, in the style of the
library: `[T; N] == &[U]`, `[T; N]::into_iter` and the `next` of its iterator, the default
`Iterator::fold` and `Iterator::sum`, `u32: Sum<&u32>`, the `next` of `RangeFrom`, for the
context length in `MessageWithContext::new` `u8: TryFrom<usize>`, `Result::ok` and the residual
of `?` on an `Option`, and, for the nodes of T in `Hashes::t`, `as_flattened`.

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

/-- [core::convert::num::ptr_try_from_impls::{impl core::convert::TryFrom<usize> for u8}::try_from]:

```rust
if u > (u8::MAX as usize) { Err(TryFromIntError(())) } else { Ok(u as u8) }
```

The value as a byte, or the error for a value above 255. -/
def U8.Insts.CoreConvertTryFromUsizeTryFromIntError.try_from (u : Std.Usize) :
    Result (core.result.Result Std.U8 core.num.error.TryFromIntError) :=
  if u.val ≤ 255 then ok (.Ok (UScalar.cast .U8 u)) else ok (.Err ())

/-- [core::result::{core::result::Result<T, E>}::ok]: `Some` of the value of `Ok`, and `None` for
`Err`. -/
def core.result.Result.ok {T : Type _} {E : Type _} (self : core.result.Result T E) :
    Result (Option T) :=
  match self with
  | .Ok x => Std.Result.ok (some x)
  | .Err _ => Std.Result.ok none

/-- [core::option::{impl core::ops::try_trait::FromResidual<Option<!>> for Option<T>}::from_residual]:
the residual of `?` on an `Option`, which is `None`: `None`. -/
def core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual (T : Type _)
    (_residual : Option Never) : Result (Option T) :=
  ok none

/-- [core::slice::{[[T; N]]}::as_flattened]: the elements of the arrays, in order. Rust computes
the length `self.len() * N` and panics if it overflows `usize`, which happens only for a
zero-sized `T`. The model fails if the length is above the largest `usize`. -/
def core.slice.SliceArray.as_flattened {T : Type _} {N : Std.Usize}
    (self : Slice (Array T N)) : Result (Slice T) :=
  if h : (self.val.flatMap Array.val).length ≤ Std.Usize.max then
    ok (Slice.from (self.val.flatMap Array.val) h)
  else fail .panic

/-! ## The BLAKE2 boundary -/

/-- [zpq_blake2_160::blake2_core::{zpq_blake2_160::blake2_core::Blake2s}::personalized]: the
BLAKE2s-256 state with the personalization, before any block. The Rust function panics if the
personalization has more than 8 bytes. -/
def blake2_core.Blake2s.personalized (personalization : Slice Std.U8) :
    Result blake2_core.Blake2s :=
  if personalization.length ≤ 8 then ok { person := ofSlice personalization, input := #[] }
  else fail .panic

/-- [zpq_blake2_160::blake2_core::{zpq_blake2_160::blake2_core::Blake2s}::compress]: the state
after the 64 bytes of `block`. -/
def blake2_core.Blake2s.compress (self : blake2_core.Blake2s) (block : Array Std.U8 64#usize) :
    Result blake2_core.Blake2s :=
  ok { self with input := self.input ++ ofArray block }

/-- [zpq_blake2_160::blake2_core::{zpq_blake2_160::blake2_core::Blake2s}::finalize_into]: writes
to `out` the 32-byte BLAKE2s digest, with the personalization of the state, of its bytes followed
by `last`, for `last` of 1 to 64 bytes. The result is the new value of `out`. The Rust function
puts `last` into a block buffer and panics if `last` is longer than one block, 64 bytes. For an
empty `last` it writes a value that this model does not describe (it compresses an empty last
block after the blocks of the state), and the model fails. -/
def blake2_core.Blake2s.finalize_into (self : blake2_core.Blake2s) (last : Slice Std.U8)
    (_out : Array Std.U8 32#usize) : Result (Array Std.U8 32#usize) :=
  if 0 < last.length ∧ last.length ≤ 64 then
    ok (toArray (blake2s 32 #[] self.person (self.input ++ ofSlice last)) rfl)
  else fail .panic

/-- [zpq_blake2_160::blake2_core::{zpq_blake2_160::blake2_core::Blake2b}::new]: the BLAKE2b-512
state for a key of `key_len` bytes and the personalization, before any block. The Rust function
panics if the key length is above 64 or the personalization has more than 16 bytes. -/
def blake2_core.Blake2b.new (key_len : Std.Usize) (personalization : Slice Std.U8) :
    Result blake2_core.Blake2b :=
  if key_len.val ≤ 64 ∧ personalization.length ≤ 16 then
    ok
      { keyLen := key_len.val
        person := ofSlice personalization
        input := #[]
        buffer := #[]
        finalized := false }
  else fail .panic

/-- [zpq_blake2_160::blake2_core::{zpq_blake2_160::blake2_core::Blake2b}::compress]: the state
after the 128 bytes of `block`. The model fails after `update`, where the Rust function would
compress the block before bytes written earlier, and on a used-up state. -/
def blake2_core.Blake2b.compress (self : blake2_core.Blake2b) (block : Array Std.U8 128#usize) :
    Result blake2_core.Blake2b :=
  if self.finalized ∨ self.buffer.size ≠ 0 then fail .panic
  else ok { self with input := self.input ++ ofArray block }

/-- [zpq_blake2_160::blake2_core::{zpq_blake2_160::blake2_core::Blake2b}::update]: the state after
`input` is written to it. The model fails on a used-up state. -/
def blake2_core.Blake2b.update (self : blake2_core.Blake2b) (input : Slice Std.U8) :
    Result blake2_core.Blake2b :=
  if self.finalized then fail .panic else ok { self with buffer := self.buffer ++ ofSlice input }

/-- [zpq_blake2_160::blake2_core::{zpq_blake2_160::blake2_core::Blake2b}::finalize_into]: writes to
`out` the 64-byte BLAKE2b digest, with the personalization of the state, of the bytes it has
taken, and uses the state up.

- Without a key, the digest is of all its bytes: those compressed and those written.
- With a key of `keyLen` bytes, the first compressed block holds the key, padded with zero bytes.
  The digest is keyed with the first `keyLen` bytes, of the bytes after that block.

The model fails when no byte was written after the compressed blocks (the Rust function then
compresses an empty last block), when the first block of a keyed state is not a key padded with
zero bytes, and on a used-up state. -/
def blake2_core.Blake2b.finalize_into (self : blake2_core.Blake2b)
    (_out : Array Std.U8 64#usize) : Result (blake2_core.Blake2b × (Array Std.U8 64#usize)) :=
  if self.finalized ∨ self.buffer.size = 0 then fail .panic
  else if self.keyLen = 0 then
    ok ({ self with finalized := true },
      toArray (blake2b 64 #[] self.person (self.input ++ self.buffer)) rfl)
  else if 128 ≤ self.input.size ∧ self.input.extract 0 128 =
      self.input.extract 0 self.keyLen ++ _root_.Array.replicate (128 - self.keyLen) 0 then
    ok ({ self with finalized := true },
      toArray (blake2b 64 (self.input.extract 0 self.keyLen) self.person
        (self.input.extract 128 self.input.size ++ self.buffer)) rfl)
  else fail .panic

/-- [zpq_blake2_160::blake2_core::{impl core::clone::Clone for
zpq_blake2_160::blake2_core::Blake2b}::clone], the derived `Clone`: a copy of the state. -/
def blake2_core.Blake2b.Insts.CoreCloneClone.clone (self : blake2_core.Blake2b) :
    Result blake2_core.Blake2b :=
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

/-! ## Key generation

`SigningKey::build` adds two items: the constant `PARAMETER_BLOCK`, which Rust evaluates at
compile time with loops that Aeneas does not translate, and the call `drop(input)`. -/

/-- [zpq_blake2_160::params::PARAMETER_BLOCK]: the 171 bytes of `PUBLISHED_PARAMETER_BLOCK` in
`src/params.rs`, one line here for each line there. The Rust constant is computed from the
parameters and the labels, and the compile-time `assert!` at the end of its initializer checks
that it equals `PUBLISHED_PARAMETER_BLOCK` byte by byte. -/
def params.PARAMETER_BLOCK : Result (Array Std.U8 171#usize) :=
  ok (Array.make 171#usize [
    0x00#u8, 0x00#u8, 0x00#u8, 0x14#u8,  -- 20
    0x00#u8, 0x00#u8, 0x00#u8, 0x12#u8,  -- 18
    0x00#u8, 0x00#u8, 0x00#u8, 0x0a#u8,  -- 10
    0x00#u8, 0x00#u8, 0x00#u8, 0x00#u8,  -- 0
    0x00#u8, 0x00#u8, 0x00#u8, 0x03#u8,  -- 3
    0x00#u8, 0x00#u8, 0x00#u8, 0x08#u8,  -- 8
    0x00#u8, 0x00#u8, 0x00#u8, 0x07#u8,  -- 7
    0x00#u8, 0x00#u8, 0x00#u8, 0x08#u8,  -- 8
    0x00#u8, 0x00#u8, 0x00#u8, 0x07#u8,  -- 7
    0x00#u8, 0x00#u8, 0x00#u8, 0x10#u8,  -- 16
    0x00#u8, 0x00#u8, 0x00#u8, 0x09#u8,  -- 9
    0x00#u8, 0x00#u8, 0x00#u8, 0x03#u8,  -- 3
    0x00#u8, 0x00#u8, 0x00#u8, 0x35#u8,  -- 53
    0x00#u8, 0x00#u8, 0x00#u8, 0xe8#u8,  -- 232
    0x00#u8, 0x00#u8, 0x00#u8, 0x01#u8,  -- 1
    0x00#u8, 0x00#u8, 0x00#u8, 0x04#u8,  -- 4
    0x00#u8, 0x00#u8, 0x00#u8, 0x10#u8,  -- label length 16
    0x5a#u8, 0x50#u8, 0x51#u8, 0x4d#u8, 0x53#u8, 0x47#u8, 0x76#u8, 0x31#u8,  -- "ZPQMSGv1"
    0x00#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x00#u8,  -- zero padding
    0x00#u8, 0x00#u8, 0x00#u8, 0x10#u8,  -- label length 16
    0x5a#u8, 0x50#u8, 0x51#u8, 0x44#u8, 0x47#u8, 0x53#u8, 0x76#u8, 0x31#u8,  -- "ZPQDGSv1"
    0x00#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x00#u8,  -- zero padding
    0x00#u8, 0x00#u8, 0x00#u8, 0x10#u8,  -- label length 16
    0x5a#u8, 0x50#u8, 0x51#u8, 0x52#u8, 0x4e#u8, 0x44#u8, 0x76#u8, 0x31#u8,  -- "ZPQRNDv1"
    0x00#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x00#u8,  -- zero padding
    0x00#u8, 0x00#u8, 0x00#u8, 0x08#u8,  -- label length 8
    0x5a#u8, 0x50#u8, 0x51#u8, 0x57#u8, 0x4f#u8, 0x54#u8, 0x76#u8, 0x31#u8,  -- "ZPQWOTv1"
    0x00#u8, 0x00#u8, 0x00#u8, 0x10#u8,  -- label length 16
    0x5a#u8, 0x50#u8, 0x51#u8, 0x50#u8, 0x52#u8, 0x4e#u8, 0x76#u8, 0x31#u8,  -- "ZPQPRNv1"
    0x00#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x00#u8,  -- zero padding
    0x00#u8, 0x00#u8, 0x00#u8, 0x0b#u8,  -- label length 11
    0x42#u8, 0x4c#u8, 0x41#u8, 0x4b#u8, 0x45#u8, 0x32#u8, 0x73#u8, 0x2d#u8,  -- "BLAKE2s-"
    0x32#u8, 0x35#u8, 0x36#u8  -- "256"
    ] (by rfl))

/-- [core::mem::drop], for a `SecretInput`, the one value that the model drops: the call
`drop(input)` of `SigningKey::build`. Dropping a `SecretInput` runs its `Drop` impl,
`self.0.zeroize()`, which writes zero over each of the 40 bytes that it borrows (`zeroize` of
`[u8; 40]`). The generated call binds the result as the new value of those bytes, so the definition
returns 40 zero bytes. The template declares `drop` for every type with the result `()`; the model
calls it on this one type only. -/
def core.mem.drop (_input : sign.SecretInput) : Result sign.SecretInput :=
  ok (Array.repeat 40#usize 0#u8)

end zpq_blake2_160
