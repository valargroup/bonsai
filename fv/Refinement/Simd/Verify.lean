import Refinement.Simd.Fors
import Refinement.Simd.Wots

/-! # Equivalence of the two verifier extractions

The WOTS and FORS calls return identical keys and reader positions. The
shared layer invariant therefore applies to both builds, including failures
of a digit check. The outer length checks are definitionally the same.
-/

namespace Refinement.Simd

open Aeneas Aeneas.Std Result
open Refinement.Bytes BonsaiSpec.Scheme
open zpq_blake2_160.Simd
open zpq_blake2_160 (hash.Reader hash.MessageWithContext)

/-- The two Aeneas extractions instantiate the same array iterator. -/
private theorem same_iter :
    core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator Usize 3#usize =
      zpq_blake2_160.core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator Usize 3#usize :=
  rfl

theorem layer_eq (d : Dispatch) (root : Slice U8) (s : hash.Hashes) (seed : Node)
    (hs : HashesRel s seed) (sig : Slice U8) (hlen : sig.length = 7812)
    (it : LayerIter) (r : hash.Reader) (v : Std.Array U8 20#usize) (i : U32)
    (hc : it.count.val ≤ 3) (hr : it.iter.rest = heightsList.drop it.count.val)
    (hp : r.val = sig.val.drop (layerOffset it.count.val)) :
    @verify.verify_sized_loop.body d root s it r v i =
      zpq_blake2_160.verify.verify_sized_loop.body root (scalar s) it r v i := by
  unfold verify.verify_sized_loop.body zpq_blake2_160.verify.verify_sized_loop.body
  obtain ⟨⟨o, next⟩, he, hn⟩ := exists_ok_of_spec (heights_next_spec it hc)
  simp only [same_iter, he, bind_ok, uncurry]
  rw [hr] at hn
  by_cases h : it.count.val < 3
  · obtain ⟨ht, hd, -⟩ := heightsList_drop ⟨it.count.val, h⟩
    rw [hd] at hn
    obtain ⟨rfl, -⟩ := hn
    obtain ⟨k, ek, hk⟩ := exists_ok_of_spec (Position.new_spec it.count i h)
    obtain ⟨hoff, -⟩ := layerOffset_eq ⟨it.count.val, h⟩
    obtain ⟨ho, hb, -⟩ := layer_offsets ⟨it.count.val, h⟩
    have hl : 1064 ≤ Slice.length r := by
      rw [Slice.length, hp, List.length_drop, hoff]
      change sig.val.length = 7812 at hlen
      omega
    simp only [ek, bind_ok, wots_eq d s seed hs k _ hk v r hl]
    rfl
  · rw [show it.count.val = 3 by omega] at hn
    simp [heightsList] at hn
    subst o
    rfl

theorem layers_eq (d : Dispatch) (root : Slice U8) (hl : root.length = 20)
    (s : hash.Hashes) (seed : Node) (hs : HashesRel s seed)
    (sig : Slice U8) (hlen : sig.length = 7812) (it : LayerIter)
    (hi : it.count = 0#usize) (hh : it.iter.rest = heightsList)
    (r : hash.Reader) (hr : r.val = sig.val.drop 3980) (v : Std.Array U8 20#usize) (i : U32) :
    @verify.verify_sized_loop d it root s r v i =
      zpq_blake2_160.verify.verify_sized_loop it root (scalar s) r v i := by
  unfold verify.verify_sized_loop zpq_blake2_160.verify.verify_sized_loop
  simp only
  have loop_spec := verify_sized_loop_spec root
    (Std.Array.from root.val (n := 20#usize) (by simpa using hl)) (by simp) _ _ hs.base
    sig hlen it (by simp [hi]) (by simp [hh, hi]) r (by simp [hr, hi, layerOffset]) v i
  exact (eq_ok_of_spec (loop_spec
    (fun q => @verify.verify_sized_loop.body d root s q.1 q.2.1 q.2.2.1 q.2.2.2)
    (layer_eq d root s seed hs sig hlen))).trans
      (eq_ok_of_spec (loop_spec
        (fun q => zpq_blake2_160.verify.verify_sized_loop.body root (scalar s)
          q.1 q.2.1 q.2.2.1 q.2.2.2) (by intros; rfl))).symm

theorem sized_eq (d : Dispatch) (pk : Std.Array U8 40#usize) (m : hash.MessageWithContext)
    (sig : Std.Array U8 7812#usize) :
    @verify.verify_sized d pk m sig = zpq_blake2_160.verify.verify_sized pk m sig := by
  unfold verify.verify_sized zpq_blake2_160.verify.verify_sized
  apply congrArg
  funext pkSeed
  have hN : zpq_blake2_160.params.N = 20#usize := by simp [global_simps]
  obtain ⟨root, er, -, hl⟩ := exists_ok_of_spec
    (core.slice.index.SliceIndexRangeFromUsizeSlice.index.step_spec
      ⟨20#usize⟩ pk.to_slice (by simp))
  simp only [hN, Std.Array.index_SliceIndexRangeFromUsizeSlice, er, bind_ok]
  iterate 2 (apply congrArg; funext)
  rename_i a
  obtain ⟨s, es, hs, esc⟩ := exists_ok_of_spec (hashes_new_spec a)
  obtain ⟨⟨rand, rest⟩, en, -, hr⟩ := exists_ok_of_spec
    (Reader.node_spec sig.to_slice (by simp))
  obtain ⟨digest, ed, lv, hg, -⟩ := exists_ok_of_spec (message_digest_spec rand pk m)
  have hlen : 3960 ≤ Slice.length rest := by simp [Slice.length, hr]
  have bound := fun t => bits_lt (Id.run (messageDigest Hashes.blake2 (node rand) (pkOf pk)
    (mwcBytes m))).toArray (10 * t) 10
  have ef := Fors.fors_eq d s _ hs digest _ lv bound rest hlen
  obtain ⟨⟨v, r⟩, ev, -, hr'⟩ := exists_ok_of_spec
    (fors_public_key_from_signature_spec _ _ hs.base digest _ lv bound rest hlen)
  obtain ⟨ii, ei, hi⟩ := exists_ok_of_spec heights_into_iter_spec
  simp only [es, esc, lift, bind_ok, uncurry, en, ed, hg, bne_self_eq_false,
    Bool.false_eq_true, ↓reduceIte, ef, ev, ei,
    core.iter.traits.iterator.Iterator.enumerate.trait_default,
    core.iter.traits.iterator.Iterator.enumerate.default]
  refine layers_eq d root (by simpa using hl) s _ hs sig.to_slice (by simp)
    ⟨ii, 0#usize⟩ rfl hi r ?_ v _
  rw [hr', hr, List.drop_drop]

/-- The slice conversions and early returns agree for arbitrary input lengths. -/
theorem verify_eq (d : Dispatch) (pk msg ctx sig : Slice U8) :
    @verify.verify d pk msg ctx sig = zpq_blake2_160.verify.verify pk msg ctx sig := by
  unfold verify.verify zpq_blake2_160.verify.verify
  simp only [sized_eq d]
  rfl

end Refinement.Simd
