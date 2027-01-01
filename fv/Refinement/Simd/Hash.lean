import Refinement.Extracted.Simd.Funs
import Refinement.Verify

/-! # Input layout and batched tree hashes of the extracted SIMD verifier -/

namespace Refinement.Simd

open Aeneas Aeneas.Std Result
open Refinement.Bytes
open BonsaiSpec.Scheme
open zpq_blake2_160.Simd
open zpq_blake2_160 (hash.truncate)

abbrev Block := Std.Array U8 64#usize
abbrev Digest := Std.Array U8 32#usize

/-- A call to F reads exactly the address and one node, irrespective of the
previous contents of the block. -/
theorem write_f_input (block : Block) (addr : Std.Array U8 22#usize)
    (ns : Slice (Slice U8)) (x : Slice U8) (hn : ns.val = [x]) (hx : x.val.length = 20) :
    hash.write_input block addr ns ⦃ b => b.val.take 42 = addr.val ++ x.val ⦄ := by
  have hlen : ns.len = 1#usize := by
    apply UScalar.eq_of_val_eq
    simp [hn]
  unfold hash.write_input
  simp only [global_simps, hlen]
  have ha : addr.val.length = 22 := by simp
  step*
  simp [*, List.slice, List.setSlice!, List.take_append, List.take_of_length_le]

/-- H reads the address and both nodes in the supplied order. -/
theorem write_h_input (block : Block) (addr : Std.Array U8 22#usize)
    (ns : Slice (Slice U8)) (x y : Slice U8) (hn : ns.val = [x, y])
    (hx : x.val.length = 20) (hy : y.val.length = 20) :
    hash.write_input block addr ns ⦃ b => b.val.take 62 = addr.val ++ x.val ++ y.val ⦄ := by
  have hlen : ns.len = 2#usize := by
    apply UScalar.eq_of_val_eq
    simp [hn]
  unfold hash.write_input
  simp only [global_simps, hlen]
  have ha : addr.val.length = 22 := by simp
  step* <;> simp [*, List.slice, List.setSlice!, List.take_append, List.take_of_length_le]

@[step]
theorem finalize_many_spec (p : lanes.Prefix) (ins : Slice Block) (n : Usize)
    (out : Slice Digest) (lo : 1 ≤ n.val) (hi : n.val ≤ 64) (h : ins.length = out.length) :
    lanes.Prefix.finalize_many p ins n out ⦃ ds =>
      ds.val = ins.val.map (lanes.Prefix.digest p n.val) ⦄ := by
  simp [lanes.Prefix.finalize_many, lo, hi, h]

@[step]
theorem f_many_spec (s : hash.Hashes) (ins : Slice Block) (out : Slice Digest)
    (h : ins.length = out.length) :
    hash.Hashes.f_many s ins out ⦃ ds =>
      ds.val = ins.val.map (lanes.Prefix.digest s.lanes 42) ⦄ := by
  unfold hash.Hashes.f_many
  simp only [global_simps]
  step*

@[step]
theorem h_many_spec (s : hash.Hashes) (ins : Slice Block) (out : Slice Digest)
    (h : ins.length = out.length) :
    hash.Hashes.h_many s ins out ⦃ ds =>
      ds.val = ins.val.map (lanes.Prefix.digest s.lanes 62) ⦄ := by
  unfold hash.Hashes.h_many
  simp only [global_simps]
  step*

/-- Forget the additional field when using the scalar refinement lemmas. -/
def scalar (s : hash.Hashes) : zpq_blake2_160.hash.Hashes :=
  ⟨s.pk_seed, s.short, s.long⟩

structure HashesRel (s : hash.Hashes) (seed : Node) : Prop where
  base : Refinement.HashesRel (scalar s) seed
  person : s.lanes.person = (noPersonalization : Vector UInt8 8).toArray
  input : s.lanes.input = seed.toArray ++ zeros 44

/-- The extracted constructor prepares the same seed block for both paths. -/
@[step]
theorem hashes_new_spec (seed : Std.Array U8 20#usize) :
    hash.Hashes.new seed ⦃ s => HashesRel s (Refinement.node seed) ∧
      zpq_blake2_160.hash.Hashes.new seed = ok (scalar s) ⦄ := by
  have eq : hash.Hashes.new seed = (do
      let h ← zpq_blake2_160.hash.Hashes.new seed
      ok ⟨h.pk_seed, h.short, h.long, ⟨(noPersonalization : Vector UInt8 8).toArray, h.short.input⟩⟩) := by
    unfold hash.Hashes.new zpq_blake2_160.hash.Hashes.new
    simp only [Std.bind_assoc, bind_ok, lift, lanes.Prefix.new, lanes.Prefix.absorb,
      zpq_blake2_160.blake2_core.Blake2s.personalized, zpq_blake2_160.blake2_core.Blake2s.compress]
    apply congrArg
    funext ⟨s, back⟩
    simp [Std.bind_assoc, core.array.TryFromSharedArraySlice.try_from, core.result.Result.unwrap]
    iterate 3 (apply congrArg; funext)
    split <;> simp [*]
    rfl
  obtain ⟨h, he, hrel⟩ := exists_ok_of_spec (Hashes.new_spec seed)
  simp only [eq, he, bind_ok, WP.spec_ok]
  exact ⟨⟨hrel, rfl, hrel.short_input⟩, rfl⟩

private theorem truncate_digest (d : Vector UInt8 32) (r : Std.Array U8 20#usize)
    (hr : r.val = (toArray (n := 32#usize) d rfl).to_slice.val.take 20) :
    Refinement.node r = Vector.ofFn fun i : Fin 20 => d[i.val] :=
  Refinement.node_take d _ (ofArray_toArray d (n := 32#usize) rfl) (by decide) r (by simpa using hr)

/-- A truncated digest of a packed F block is the specification's F. -/
theorem lane_f (s : hash.Hashes) (seed : Node) (hs : HashesRel s seed)
    (a : Address) (x : Node) (b : Block)
    (hb : ofList (b.val.take 42) = a.encode ++ x.toArray) :
    hash.truncate (lanes.Prefix.digest s.lanes 42 b).to_slice ⦃ r =>
      Refinement.node r = Id.run (Hashes.blake2.F seed a x) ⦄ := by
  step*
  unfold lanes.Prefix.digest at r_post
  rw [truncate_digest _ _ r_post]
  simp [Hashes.F, Call.point, Hashes.blake2, hs.person, hs.input, hb, Array.append_assoc]

/-- A truncated digest of a packed H block is the specification's H. -/
theorem lane_h (s : hash.Hashes) (seed : Node) (hs : HashesRel s seed)
    (a : Address) (x y : Node) (b : Block)
    (hb : ofList (b.val.take 62) = a.encode ++ x.toArray ++ y.toArray) :
    hash.truncate (lanes.Prefix.digest s.lanes 62 b).to_slice ⦃ r =>
      Refinement.node r = Id.run (Hashes.blake2.H seed a x y) ⦄ := by
  step*
  unfold lanes.Prefix.digest at r_post
  rw [truncate_digest _ _ r_post]
  simp [Hashes.H, Call.point, Hashes.blake2, hs.person, hs.input, hb, Array.append_assoc]

/-- Both walks use the first node of each digest, even when the lane
buffer holds bytes beyond that prefix. -/
theorem truncated (d : Digest) (x : Node)
    (hx : hash.truncate d.to_slice ⦃ r => node r = x ⦄) : nodeAt (ofArray d) 0 = x := by
  obtain ⟨v, he, hv⟩ := WP.spec_exists (WP.spec_and (truncate_spec d.to_slice (by simp)) hx)
  exact (node_eq_nodeAt v d.val 0 (by simpa using he)).symm.trans hv

/-- A key and the remaining bytes uniquely determine the result for each reader. -/
theorem key_eq {a b : Result (Std.Array U8 20#usize × Slice U8)} {v : Node} {l : List U8}
    (hb : b ⦃ k r => node k = v ∧ r.val = l ⦄)
    (ha : a ⦃ k r => node k = v ∧ r.val = l ⦄) : a = b := by
  obtain ⟨⟨x, r⟩, ea, hx, hr⟩ := exists_ok_of_spec ha
  obtain ⟨⟨y, t⟩, eb, hy, ht⟩ := exists_ok_of_spec hb
  have hrt : r = t := by rw [Slice.eq_iff, hr, ht]
  subst t
  rw [ea, eb, node_injective (hx.trans hy.symm)]

end Refinement.Simd
