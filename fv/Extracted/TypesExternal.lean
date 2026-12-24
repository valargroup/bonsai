-- Hand-written: the types that fv/scripts/extract.sh leaves without a definition. They are the
-- two BLAKE2 states of `src/blake2_core.rs` and one iterator of `core` that the Aeneas library
-- does not model. The template
-- TypesExternal_Template.lean, which extract.sh writes to target/aeneas/, has the declarations
-- they replace.
import Aeneas

/-!
# External types

`Extracted/Types.lean` imports this file. It defines the three types that the generated model
names and that Aeneas does not translate. The template of `fv/scripts/extract.sh` also declares
`core::mem::MaybeUninit`, which no generated definition names.

## The BLAKE2 states

`src/blake2_core.rs` holds the two Rust types that call the `blake2` crate: `Blake2s`, an
unkeyed BLAKE2s-256 state, and `Blake2b`, a BLAKE2b-512 state with its block buffer. `Hashes`,
`PersonalizedBlake2b512`, `DigitSearch` and the keyed `KeyedBlake2b` of the signer
(`src/common/backend.rs`) hold them. The extraction leaves the module opaque, so
no function of the generated model reads or writes their fields: only the definitions of
`Extracted/FunsExternal.lean` do.

A BLAKE2 state is a function of the parameter block and of the bytes compressed so far. The Rust
code varies two fields of the parameter block, the key length and the personalization. So the
model of `Blake2s` is the personalization and the bytes that the state has compressed. The model
of `Blake2b` adds the key length, keeps apart the bytes written to the block buffer, which the
state compresses later, and marks the state that `finalize_into` has used up.

## The array iterator

`core.array.iter.IntoIter` is the iterator of an array by value, `[T; N]::into_iter()`. Its model
is the list of the elements not yet returned.
-/

namespace zpq_blake2_160

open Aeneas Aeneas.Std

/-- [core::array::iter::IntoIter]: the iterator of `[T; N]` by value. `rest` is the elements not
yet returned, in order. -/
structure core.array.iter.IntoIter (T : Type) (_N : Std.Usize) : Type where
  rest : List T

/-- [zpq_blake2_160::blake2_core::Blake2s]: unkeyed BLAKE2s-256 with a personalization. `person`
is the personalization of its parameter block, of at most 8 bytes, and `input` is the bytes that
the state has compressed, whole 64-byte blocks. -/
structure blake2_core.Blake2s : Type where
  person : _root_.Array UInt8
  input : _root_.Array UInt8

/-- [zpq_blake2_160::blake2_core::Blake2b]: BLAKE2b-512 with its block buffer. `keyLen` is the key
length and `person` the personalization, of at most 16 bytes, of its parameter block. `input` is
the bytes that `compress` has compressed, whole 128-byte blocks, and `buffer` the bytes written
with `update` after them, which the state and its block buffer hold. `finalized` says that
`finalize_into` has run: the model does not describe the Rust state after it. -/
structure blake2_core.Blake2b : Type where
  keyLen : Nat
  person : _root_.Array UInt8
  input : _root_.Array UInt8
  buffer : _root_.Array UInt8
  finalized : Bool

end zpq_blake2_160
