import Refinement.Sign

/-!
# The leaves of a tree on several threads

With the `std` feature and more than one worker, `SigningKey::leaves` in `src/sign.rs` fills the
leaves of a custody key's top tree on several threads: it splits them with `chunks_mut(size)` and
runs the closure `fill(self, key, i * size, chunk)` on chunk `i`. The model is the build without
`std`, which runs `fill(self, key, 0, &mut leaves)`. Aeneas does not translate threads.
`leaf_chunks_eq` relates the two: the call of the model of `fill` on chunk `i` at offset
`i * size` returns chunk `i` of the leaves that the model of `SigningKey::leaves` returns.
-/

namespace Refinement

open Aeneas Aeneas.Std Result
open Refinement.Bytes
open BonsaiSpec.Scheme BonsaiProof.Scheme.SpecLemmas
open zpq_blake2_160

/-! ## Chunks of a list -/

/-- The chunks of `n` consecutive pieces of `size` elements, the last one shorter, together are
the list, when the list has at most `n * size` elements. -/
theorem flatten_chunks {α : Type} (size : Nat) :
    ∀ (n : Nat) (l : List α), l.length ≤ n * size →
      ((List.range n).map fun i => (l.drop (i * size)).take size).flatten = l
  | 0, l, h => by
    have : l = [] := List.eq_nil_of_length_eq_zero (by simpa using h)
    simp [this]
  | n + 1, l, h => by
    have ih := flatten_chunks size n (l.drop size) (by
      rw [List.length_drop]
      rw [Nat.succ_mul] at h
      omega)
    rw [List.range_succ_eq_map, List.map_cons, List.map_map, List.flatten_cons]
    have e : ((fun i => (l.drop (i * size)).take size) ∘ Nat.succ) =
        fun i => ((l.drop size).drop (i * size)).take size := by
      funext i
      simp only [Function.comp, List.drop_drop, Nat.succ_mul]
      congr 2
      omega
    rw [e, ih]
    simp

/-- A list has at most as many elements as its chunks can hold. -/
theorem length_le_chunks (size : Nat) (hs : 0 < size) (len : Nat) :
    len ≤ (len + size - 1) / size * size := by
  have h1 := Nat.div_add_mod (len + size - 1) size
  have h2 := Nat.mod_lt (len + size - 1) hs
  rw [Nat.mul_comm] at h1
  omega

/-- The chunks of `chunksOf`, in order, are the list. -/
theorem flatten_chunksOf {α : Type} (size : Nat) (hs : 0 < size) (l : List α) :
    (chunksOf size l).flatten = l :=
  flatten_chunks size _ l (length_le_chunks size hs l.length)

/-- The number of chunks. -/
theorem length_chunksOf {α : Type} (size : Nat) (l : List α) :
    (chunksOf size l).length = (l.length + size - 1) / size := by
  simp [chunksOf]

/-- Chunk `i` holds the elements from `i * size`, at most `size` of them. -/
theorem getElem!_chunksOf {α : Type} (size : Nat) (l : List α) (i : Nat)
    (hi : i < (chunksOf size l).length) :
    (chunksOf size l)[i]! = (l.drop (i * size)).take size := by
  rw [length_chunksOf] at hi
  simp [chunksOf, List.getElem!_eq_getElem?_getD, List.getElem?_range hi]

/-- A chunk starts inside the list. -/
theorem chunk_start_lt (size : Nat) (hs : 0 < size) (len i : Nat)
    (hi : i < (len + size - 1) / size) : i * size < len := by
  have h1 := Nat.div_mul_le_self (len + size - 1) size
  have h2 : (i + 1) * size ≤ (len + size - 1) / size * size := Nat.mul_le_mul_right size hi
  rw [Nat.succ_mul] at h2
  omega

/-! ## `fill` on a chunk -/

/-- **The chunks that the threads fill hold the leaves of the model.** For every chunk size, every
key whose hashes are `Hashes::new` of its public seed, every position with a layer below 3 and
every height up to 16: `SigningKey::leaves` returns `leaves`, and the call of `fill` on chunk `i`
at offset `i * size`, whatever the chunk holds, returns chunk `i` of `leaves`. -/
theorem leaf_chunks_eq (signer : sign.SigningKey) (key : hash.Position) (height workers : Usize)
    (size : Nat) (hnew : hash.Hashes.new signer.hashes.pk_seed = ok signer.hashes)
    (hl : key.layer.val < 3) (hh : height.val ≤ 16) (hs : 0 < size) :
    ∃ leaves : alloc.vec.Vec (Std.Array U8 20#usize),
      sign.SigningKey.leaves signer key height workers = ok leaves ∧
      ∀ i < (chunksOf size leaves.val).length,
        ∀ (start : Usize) (chunk : Slice (Std.Array U8 20#usize)),
          start.val = i * size → chunk.length = ((chunksOf size leaves.val)[i]!).length →
          ∃ out,
            sign.SigningKey.leaves.closure.Insts.CoreOpsFunctionFnTupleShared1SigningKeyPositionUsizeMut2SliceArrayU820Tuple.call
              () (signer, key, start, chunk) = ok out ∧
            out.val = (chunksOf size leaves.val)[i]! := by
  have hsk := keyRel_seedsOf signer hnew
  have hk := posRel_positionOf key hl
  obtain ⟨leaves, hleaves, hlen, hval⟩ := exists_ok_of_spec
    (leaves_spec signer _ hsk key _ hk height workers hh)
  have hlen' : leaves.val.length = 2 ^ height.val := hlen
  have hpow : 2 ^ height.val ≤ 2 ^ 16 := Nat.pow_le_pow_right (by decide) hh
  refine ⟨leaves, hleaves, ?_⟩
  intro i hi start chunk hstart hchunk
  have hlt : i * size < leaves.val.length :=
    chunk_start_lt size hs _ i (by rwa [length_chunksOf] at hi)
  rw [getElem!_chunksOf size leaves.val i hi] at hchunk ⊢
  have hclen : chunk.length = min size (leaves.val.length - i * size) := by
    rw [hchunk]
    simp only [List.length_take, List.length_drop]
  have hmax : start.val + chunk.length ≤ Usize.max := by
    have : (2 : Nat) ^ 16 ≤ Usize.max := by scalar_tac
    rw [hstart, hclen]
    omega
  obtain ⟨out, hout, holen, hoval⟩ := exists_ok_of_spec
    (fill_spec signer _ hsk key _ hk start chunk hmax)
  refine ⟨out, hout, ?_⟩
  have holen' : out.val.length = min size (leaves.val.length - i * size) := by
    rw [← hclen]; exact holen
  apply List.ext_getElem (by simp only [holen', List.length_take, List.length_drop])
  intro j h1 h2
  have hj : j < chunk.length := by rw [hclen]; rw [holen'] at h1; exact h1
  have hjl : i * size + j < leaves.val.length := by
    rw [hclen] at hj
    omega
  apply node_injective
  have e1 := hoval j hj
  rw [getElem!_pos out.val j h1, hstart] at e1
  have e2 := hval (i * size + j) (by rw [← hlen']; exact hjl)
  rw [getElem!_pos leaves.val _ hjl] at e2
  rw [e1, List.getElem_take, List.getElem_drop, e2]

end Refinement
