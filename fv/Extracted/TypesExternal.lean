-- Hand-written: the types that fv/scripts/extract.sh leaves without a definition. They are the
-- types of the `blake2` crate and of the crates below it that the Rust types `Hashes`,
-- `PersonalizedBlake2b512` and `DigitSearch` name, one iterator of `core` that the Aeneas
-- library does not model, and one type of the signer, `KeyedBlake2b`.
-- TypesExternal_Template.lean has the declarations they replace.
import Aeneas

/-!
# External types

`Extracted/Types.lean` imports this file. It defines the ten types that the generated model
names and that Aeneas does not translate. The template also declares
`core::mem::MaybeUninit`, which no generated definition names.

## The BLAKE2 states

The three Rust types that hold a BLAKE2 state are `Hashes` (two states that have compressed the
public seed, padded to one block), `PersonalizedBlake2b512` (a state and its block buffer) and
`DigitSearch` (a state that has compressed the first block of the digit hash). Their fields have
types of the crates `blake2`, `digest`, `block-buffer`, `generic-array` and `typenum`. No function
of the generated model reads or writes these fields: only the nine opaque functions of
`Extracted/FunsExternal.lean` do.

A BLAKE2 state is a function of the parameter block and of the bytes compressed so far. The Rust
code varies one field of the parameter block, the personalization. So the model of a state,
`blake2.Blake2sVarCore` or `blake2.Blake2bVarCore`, is that pair: the personalization, and the
bytes that the state has compressed. The model of a block buffer is the bytes it holds. The
wrapper `CtVariableCoreWrapper` is the state it wraps, and the remaining types are markers
without values (the type-level numbers of `typenum` and the array shapes of `generic-array`),
modelled by `Unit`.

## The array iterator

`core.array.iter.IntoIter` is the iterator of an array by value, `[T; N]::into_iter()`. Its model
is the list of the elements not yet returned.

## The type of the signer

`backend.KeyedBlake2b` (`src/backend.rs`) is a keyed BLAKE2b-512 state. Its model is the key, the
personalization, the bytes written after the key block, and whether it is finalized. The model
has no drops, so it does not describe the wipe of the state when it is dropped.
-/

namespace zpq_blake2_160

open Aeneas Aeneas.Std

/-- [core::array::iter::IntoIter]: the iterator of `[T; N]` by value. `rest` is the elements not
yet returned, in order. -/
structure core.array.iter.IntoIter (T : Type) (_N : Std.Usize) : Type where
  rest : List T

/-- [blake2::Blake2sVarCore]: a BLAKE2s state without a key. `person` is the 8-byte
personalization of its parameter block, and `input` is the bytes that the state has compressed,
whole 64-byte blocks. -/
structure blake2.Blake2sVarCore : Type where
  person : _root_.Array UInt8
  input : _root_.Array UInt8

/-- [blake2::Blake2bVarCore]: a BLAKE2b state without a key. `person` is the 16-byte
personalization of its parameter block, and `input` is the bytes that the state has compressed,
whole 128-byte blocks. -/
structure blake2.Blake2bVarCore : Type where
  person : _root_.Array UInt8
  input : _root_.Array UInt8

/-- [block_buffer::BlockBuffer]: the bytes written to a hash and not yet compressed. -/
@[reducible] def block_buffer.BlockBuffer (_BlockSize : Type _) (_Kind : Type _)
    (_Clause0_ArrayType : Type _) (_Clause1_Output : Type _) : Type :=
  _root_.Array UInt8

/-- [digest::core_api::ct_variable::CtVariableCoreWrapper]: a BLAKE2 state `T` with the digest
length fixed in the type. It is the state. -/
@[reducible] def digest.core_api.ct_variable.CtVariableCoreWrapper (T : Type) (_OutSize : Type _)
    (_O : Type _) (_Clause0_Clause0_Clause0_BlockSize : Type _)
    (_Clause0_Clause0_Clause0_Clause0_ArrayType : Type _) (_Clause0_Clause1_OutputSize : Type _)
    (_Clause0_Clause1_Clause0_ArrayType : Type _) (_Clause0_Clause2_BufferKind : Type _)
    (_Clause0_Clause2_Clause0_BlockSize : Type _)
    (_Clause0_Clause2_Clause0_Clause0_ArrayType : Type _) (_Clause0_Clause3_Output : Type _)
    (_Clause1_ArrayType : Type _) (_Clause2_Output : Type _) (_Clause4_Output : Type _) : Type :=
  T

/-- [generic_array::GenericArrayImplEven]: a marker of `generic-array`, without values in the
model. -/
def generic_array.GenericArrayImplEven (_T : Type _) (_U : Type _) : Type := Unit

/-- [generic_array::GenericArrayImplOdd]: a marker of `generic-array`, without values in the
model. -/
def generic_array.GenericArrayImplOdd (_T : Type _) (_U : Type _) : Type := Unit

/-- [typenum::uint::UInt]: a type-level number of `typenum`, without values in the model. -/
def typenum.uint.UInt (_U : Type _) (_B : Type _) : Type := Unit

/-- [zpq_blake2_160::backend::KeyedBlake2b]: a keyed BLAKE2b-512 state. `key` is the key,
`person` is the personalization of its parameter block, and `input` is the bytes written after
the key block. `finalized` says that `finalize_into` has run: the model does not describe the
Rust state after it. -/
structure backend.KeyedBlake2b : Type where
  key : _root_.Array UInt8
  person : _root_.Array UInt8
  input : _root_.Array UInt8
  finalized : Bool

end zpq_blake2_160
