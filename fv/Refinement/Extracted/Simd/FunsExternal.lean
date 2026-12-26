import Refinement.Extracted.Simd.Types
import Extracted.Funs

/-!
# External calls of the SIMD verifier

Reuse the scalar definitions for every shared external call. The remaining
calls are the interface of `src/lanes.rs`. We assume the selected backend
implements BLAKE2s independently in each lane, including incomplete groups.
Input construction, batch sizes, output indexing and truncation are extracted.
-/

namespace zpq_blake2_160.Simd

open Aeneas Aeneas.Std Result
open Refinement.Bytes
open BonsaiSpec.Concrete.Blake2 (blake2s)

set_option linter.concreteInstances false in
def lanes.available [d : Dispatch] : Result Bool := ok d.available

def lanes.Prefix.new (person : Array U8 8#usize) : Result lanes.Prefix :=
  blake2_core.Blake2s.personalized person.to_slice

def lanes.Prefix.absorb (self : lanes.Prefix) (block : Array U8 64#usize) :
    Result lanes.Prefix :=
  blake2_core.Blake2s.compress self block

/-- The kernel reads just the first `len` bytes. A reused lane may still
contain bytes from an earlier call beyond that point. -/
def lanes.Prefix.digest (self : lanes.Prefix) (len : Nat) (block : Array U8 64#usize) :
    Array U8 32#usize :=
  toArray (blake2s 32 #[] self.person (self.input ++ ofList (block.val.take len))) rfl

/-- Both assertions in `Prefix::finalize_many_with` must hold even for an empty batch. -/
def lanes.Prefix.finalize_many (self : lanes.Prefix) (inputs : Slice (Array U8 64#usize))
    (len : Usize) (out : Slice (Array U8 32#usize)) : Result (Slice (Array U8 32#usize)) :=
  if 1 ≤ len.val ∧ len.val ≤ 64 ∧ inputs.length = out.length then
    ok (Slice.from (inputs.val.map (lanes.Prefix.digest self len.val))
      (by rw [List.length_map]; exact inputs.property))
  else fail .panic

end zpq_blake2_160.Simd
