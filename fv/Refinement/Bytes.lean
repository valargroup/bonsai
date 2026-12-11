import Aeneas

/-!
# Bytes

Conversions between the byte types of the Aeneas model of the Rust code and the byte types of
the specification.

The model has Rust's types: `Aeneas.Std.U8` for `u8`, `Aeneas.Std.Slice U8` for `&[u8]` and
`Aeneas.Std.Array U8 n` for `[u8; n]`. The specification has `UInt8`, `Array UInt8` and
`Vector UInt8 n` of Lean's core library. A `U8` and a `UInt8` hold the same 8-bit vector, and a
slice or an array of the model and an `Array UInt8` hold the same bytes in the same order.

- `byte`, `ofByte`: a `U8` as a `UInt8`, and back.
- `ofList`, `ofSlice`, `ofArray`: a Rust byte sequence (`List U8`, `&[u8]`, `[u8; n]`) as an
  `Array UInt8`.
- `ofArrays`: the concatenation of a list of Rust byte arrays, in order.
- `toArray`: a `Vector UInt8 m` as a Rust `[u8; n]`, for `m = n`.

The refinement statement (`Refinement/Theorems.lean`) and the definitions of the opaque Rust
functions (`Extracted/FunsExternal.lean`) are stated through these functions, so this file is
part of what the refinement theorem means.
-/

namespace Refinement.Bytes

open Aeneas.Std (U8 Usize Slice)

/-- A Rust `u8` as a `UInt8`: the same 8-bit vector. -/
def byte (x : U8) : UInt8 := UInt8.ofBitVec x.bv

/-- A `UInt8` as a Rust `u8`: the same 8-bit vector. -/
def ofByte (b : UInt8) : U8 := ⟨b.toBitVec⟩

/-- A list of Rust bytes as an `Array UInt8`: the same bytes in the same order. -/
def ofList (l : List U8) : Array UInt8 := (l.map byte).toArray

/-- A Rust byte slice as an `Array UInt8`. -/
def ofSlice (s : Slice U8) : Array UInt8 := ofList s.val

/-- A Rust byte array as an `Array UInt8`. -/
def ofArray {n : Usize} (a : Aeneas.Std.Array U8 n) : Array UInt8 := ofList a.val

/-- The concatenation of a list of Rust byte arrays, in order. -/
def ofArrays {n : Usize} (l : List (Aeneas.Std.Array U8 n)) : Array UInt8 :=
  ofList (l.flatMap Aeneas.Std.Array.val)

/-- A `Vector UInt8 m` as a Rust `[u8; n]`, for `m = n`: the same bytes in the same order. -/
def toArray {n : Usize} {m : Nat} (v : Vector UInt8 m) (h : m = n.val) :
    Aeneas.Std.Array U8 n :=
  Aeneas.Std.Array.from (v.toList.map ofByte) (by simp [h])

@[simp] theorem byte_ofByte (b : UInt8) : byte (ofByte b) = b := rfl

@[simp] theorem ofByte_byte (x : U8) : ofByte (byte x) = x := rfl

theorem byte_injective : Function.Injective byte := fun x y h => by
  rw [← ofByte_byte x, h, ofByte_byte]

@[simp] theorem ofByte_comp_byte : ofByte ∘ byte = id := rfl

@[simp] theorem byte_comp_ofByte : byte ∘ ofByte = id := rfl

@[simp] theorem size_ofList (l : List U8) : (ofList l).size = l.length := by
  simp [ofList]

@[simp] theorem toList_ofList (l : List U8) : (ofList l).toList = l.map byte := by
  simp [ofList]

@[simp] theorem ofList_append (a b : List U8) : ofList (a ++ b) = ofList a ++ ofList b := by
  simp [ofList]

@[simp] theorem size_ofSlice (s : Slice U8) : (ofSlice s).size = s.length := by
  simp [ofSlice]

@[simp] theorem size_ofArray {n : Usize} (a : Aeneas.Std.Array U8 n) :
    (ofArray a).size = n.val := by
  simp [ofArray]

@[simp] theorem toArray_val {n : Usize} {m : Nat} (v : Vector UInt8 m) (h : m = n.val) :
    (toArray v h).val = v.toList.map ofByte := by
  simp [toArray]

/-- `ofArray` undoes `toArray`. -/
@[simp] theorem ofArray_toArray {n : Usize} {m : Nat} (v : Vector UInt8 m) (h : m = n.val) :
    ofArray (toArray v h) = v.toArray := by
  simp [ofArray, ofList, List.map_map, Vector.toList]

/-- `toArray` undoes `ofArray`. -/
@[simp] theorem toArray_ofArray {n : Usize} (a : Aeneas.Std.Array U8 n) :
    toArray ⟨ofArray a, size_ofArray a⟩ rfl = a := by
  rw [Aeneas.Std.Array.eq_iff]
  simp [ofArray, ofList, List.map_map]

end Refinement.Bytes
