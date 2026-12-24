import Refinement.SignWots

/-!
# Refinement of the signer's trees

`SigningKey::tree` in `src/common/sign.rs` builds the tree of one hypertree layer and returns every
level, leaves first: the one-time public keys of the built leaves (`SigningKey::leaves`), every
level above them (`merkle_levels`), and for a regular key the derived right siblings above the
built height, each a keyed BLAKE2b tag under SK.prf, with their parents.

- `leaves_spec`: `SigningKey::leaves` returns the leaves `xmssLeaf` of the specification. The
  model is the build without `std`, where the closure `fill` fills every leaf on one thread
  (`fill_loop_spec`, `fill_spec`).
- `merkle_levels_spec`: `merkle_levels` returns the `n + 1` levels of the tree over `2^n` leaves
  (`LevelsOk`), from its loop over the levels (`merkle_levels_loop_spec`) and its loop over the
  pairs of a level (`merkle_parents_loop_spec`).
- `pruned_node_personalization`: the Rust personalization of the derived siblings is the
  specification's.
- `tree_spec`: `SigningKey::tree` returns the levels `TreeLevels` of the tree at the position:
  the root of `xmssRoot` alone in the top level, and below it the nodes of the specification
  (`LowerLevels`). `live_and_full_heights_spec` gives the built height and the full height,
  `fold_pruned_siblings_loop_spec` is the loop of `SigningKey::fold_pruned_siblings` over the
  heights of the derived siblings, and `treeSpine_eq_xmssRoot` gives the root.
- `treeLevels_unique`: the levels are determined by the seeds and the position.
-/

namespace Refinement

open Aeneas Aeneas.Std Result ControlFlow
open Refinement.Bytes
open BonsaiSpec.Scheme BonsaiProof.Scheme BonsaiProof.Scheme.SpecLemmas BonsaiProof.Generic
open zpq_blake2_160

/-! ## Lists -/

/-- Reading the element that was appended. -/
theorem getElem!_append_self {α : Type} [Inhabited α] (l : List α) (a : α) :
    (l ++ [a])[l.length]! = a := by
  simp

/-- Reading before an appended element. -/
theorem getElem!_append_lt {α : Type} [Inhabited α] (l : List α) (a : α) (j : Nat)
    (h : j < l.length) : (l ++ [a])[j]! = l[j]! := by
  simp [List.getElem?_append_left h]

/-! ## Leaves -/

/-- The loop of the closure `fill` of `SigningKey::leaves`, from a state that holds the first
leaves: leaf `j` of the chunk is the one-time public key at leaf `start + j` of the tree. -/
theorem fill_loop_spec (signer : sign.SigningKey) (k : Seeds) (hsk : KeyRel signer k)
    (key : hash.Position) (p : Position) (hk : PosRel key p) (start : Usize)
    (chunk : Slice (Std.Array U8 20#usize)) (iter : core.ops.range.Range Usize)
    (hend : iter.end.val = start.val + chunk.length) (hlo : start.val ≤ iter.start.val)
    (hhi : iter.start.val ≤ iter.end.val)
    (hinv : ∀ j < iter.start.val - start.val, node chunk.val[j]! =
      Id.run (xmssLeaf Hashes.blake2 k p (start.val + j))) :
    sign.SigningKey.leaves.closure.Insts.CoreOpsFunctionFnTupleShared1SigningKeyPositionUsizeMut2SliceArrayU820Tuple.call_loop
      iter signer key start chunk ⦃ r =>
      r.length = chunk.length ∧ ∀ j < chunk.length, node r.val[j]! =
        Id.run (xmssLeaf Hashes.blake2 k p (start.val + j)) ⦄ := by
  unfold sign.SigningKey.leaves.closure.Insts.CoreOpsFunctionFnTupleShared1SigningKeyPositionUsizeMut2SliceArrayU820Tuple.call_loop
  apply loop.spec_decr_nat
    (measure := fun (q : core.ops.range.Range Usize × Slice (Std.Array U8 20#usize)) =>
      iter.end.val - q.1.start.val)
    (inv := fun (q : core.ops.range.Range Usize × Slice (Std.Array U8 20#usize)) =>
      q.1.end = iter.end ∧ start.val ≤ q.1.start.val ∧ q.1.start.val ≤ iter.end.val ∧
      q.2.length = chunk.length ∧
      ∀ j < q.1.start.val - start.val, node q.2.val[j]! =
        Id.run (xmssLeaf Hashes.blake2 k p (start.val + j)))
  · rintro ⟨it, chunk'⟩ ⟨hend', hlo, hhi, hlen, hinv⟩
    simp only at hend' hlo hhi hlen hinv ⊢
    unfold sign.SigningKey.leaves.closure.Insts.CoreOpsFunctionFnTupleShared1SigningKeyPositionUsizeMut2SliceArrayU820Tuple.call_loop.body
    step as ⟨o, iter1, o_post, o_post1⟩
    have hie : it.end.val = iter.end.val := by rw [hend']
    by_cases hlt : it.start.val < it.end.val
    · simp only [hlt, ↓reduceIte] at o_post
      obtain ⟨rfl, hst⟩ := o_post
      simp only
      step as ⟨i, i_post⟩
      step with wots_public_key_spec signer k hsk { key with leaf := i }
        { p with leaf := it.start.val.toUInt32 }
        ⟨hk.layer, hk.tree, by rw [i_post, u32_cast_usize]⟩ as ⟨a, a_post⟩
      step as ⟨i1, i1_post⟩
      have hi1 : i1.val = it.start.val - start.val := by scalar_tac
      have hlt' : i1.val < chunk'.length := by omega
      step as ⟨s, s_post⟩
      have hs : s.val = chunk'.val.set i1.val a := by rw [s_post, Slice.set_val_eq]
      have hsl : s.length = chunk'.length := by simp [Slice.length, hs]
      refine ⟨by rw [o_post1, hend'], by omega, by omega, by rw [hsl, hlen], ?_, by omega⟩
      intro j hj
      rw [hs]
      by_cases hje : j = i1.val
      · subst hje
        rw [getElem!_set_self _ _ _ hlt', a_post, hi1]
        have : start.val + (it.start.val - start.val) = it.start.val := by omega
        rw [this]
        rfl
      · rw [getElem!_set_ne _ _ _ _ (Ne.symm hje)]
        exact hinv j (by omega)
    · simp only [hlt, ↓reduceIte] at o_post
      obtain ⟨rfl, hst⟩ := o_post
      simp only [WP.spec_ok]
      refine ⟨hlen, ?_⟩
      intro j hj
      exact hinv j (by omega)
  · exact ⟨rfl, hlo, hhi, rfl, hinv⟩

/-- The closure `fill` of `SigningKey::leaves` writes, to every leaf of the chunk, the one-time
public key at its position: leaf `j` of the chunk is leaf `start + j` of the tree. -/
theorem fill_spec (signer : sign.SigningKey) (k : Seeds) (hsk : KeyRel signer k)
    (key : hash.Position) (p : Position) (hk : PosRel key p) (start : Usize)
    (chunk : Slice (Std.Array U8 20#usize)) (hmax : start.val + chunk.length ≤ Usize.max) :
    sign.SigningKey.leaves.closure.Insts.CoreOpsFunctionFnTupleShared1SigningKeyPositionUsizeMut2SliceArrayU820Tuple.call
      () (signer, key, start, chunk) ⦃ r =>
      r.length = chunk.length ∧ ∀ j < chunk.length, node r.val[j]! =
        Id.run (xmssLeaf Hashes.blake2 k p (start.val + j)) ⦄ := by
  unfold sign.SigningKey.leaves.closure.Insts.CoreOpsFunctionFnTupleShared1SigningKeyPositionUsizeMut2SliceArrayU820Tuple.call
  simp only
  step as ⟨i1, i1_post⟩
  exact fill_loop_spec signer k hsk key p hk start chunk { start := start, «end» := i1 }
    (by simp [i1_post]) (by simp) (by simp [i1_post]) (by simp)

/-- `SigningKey::leaves` returns the one-time public keys of the first `2^height` leaves of
the tree. -/
@[step]
theorem leaves_spec (signer : sign.SigningKey) (k : Seeds) (hsk : KeyRel signer k)
    (key : hash.Position) (p : Position) (hk : PosRel key p) (height workers : Usize)
    (hh : height.val ≤ 16) :
    sign.SigningKey.leaves signer key height workers ⦃ v =>
      v.length = 2 ^ height.val ∧ ∀ j < 2 ^ height.val, node v.val[j]! =
        Id.run (xmssLeaf Hashes.blake2 k p j) ⦄ := by
  unfold sign.SigningKey.leaves
  simp only
  have hbits : height.val < System.Platform.numBits := by
    have := System.Platform.numBits_eq
    omega
  step as ⟨i, i_post⟩
  have hi : i.val = 2 ^ height.val := by
    have hp : 2 ^ height.val ≤ 2 ^ 16 := Nat.pow_le_pow_right (by decide) hh
    have hsz : 2 ^ height.val < Usize.size := by scalar_tac
    rw [i_post, Nat.shiftLeft_eq, Nat.one_mul, Nat.mod_eq_of_lt hsz]
  have hclone : (core.clone.CloneArray 20#usize core.clone.CloneU8).clone
      (Std.Array.repeat 20#usize 0#u8) = ok (Std.Array.repeat 20#usize 0#u8) := by
    obtain ⟨a', ha, hp⟩ := exists_ok_of_spec (core.array.CloneArray.clone_spec
      core.clone.CloneU8 (Std.Array.repeat 20#usize 0#u8) (fun x _ => rfl))
    rw [← hp] at ha
    exact ha
  step as ⟨leaves, leaves_post, leaves_post1⟩
  simp only [lift, alloc.vec.Vec.deref_mut, bind_ok]
  have hlen : leaves.slice.length = 2 ^ height.val := by rw [← hi, ← leaves_post1]; rfl
  step with fill_spec signer k hsk key p hk 0#usize leaves.slice (by scalar_tac)
    as ⟨v, v_post, v_post1⟩
  refine ⟨by rw [← hlen, ← v_post]; rfl, ?_⟩
  intro j hj
  have h := v_post1 j (by rw [hlen]; exact hj)
  rw [Nat.zero_add] at h
  exact h

/-! ## Levels -/

/-- `chunks_exact(2)` of a slice of `2 n` nodes: chunk `j` is the nodes `2 j` and `2 j + 1`. -/
theorem chunks_exact_pairs_spec (below : Slice (Std.Array U8 20#usize)) (n : Nat)
    (hlen : below.length = 2 * n) :
    ∃ ce, core.slice.Slice.chunks_exact below 2#usize = ok ce ∧
      ce.chunks.map (·.val) = (List.range n).map fun j => (below.val.drop (2 * j)).take 2 := by
  unfold core.slice.Slice.chunks_exact
  simp only [show (2#usize).val > 0 by decide, ↓reduceDIte]
  refine ⟨_, rfl, ?_⟩
  simp only [List.map_map]
  rw [← toChunksExact_fst 2 (by decide) n below.val (by simpa using hlen)]
  conv_rhs => rw [← List.attach_map_subtype_val (List.toChunksExact 2 _ below.val).1]
  apply List.map_congr_left
  rintro ⟨c, hc⟩ -
  simp

/-- `next` of the iterator `below.chunks_exact(2).zip(0..)` of `merkle_levels`: the next pair
comes with the counter, which then advances. After the last pair the counter stays. -/
theorem zip_pairs_next_spec
    (it : core.iter.adapters.zip.Zip (core.slice.iter.ChunksExact (Std.Array U8 20#usize))
      (core.ops.range.RangeFrom U32))
    (h : it.snd.start.val < U32.max) :
    core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next
      (core.iter.traits.iterator.IteratorChunksExact (Std.Array U8 20#usize))
      (core.ops.range.RangeFrom.Insts.CoreIterTraitsIteratorIterator core.iter.range.StepU32) it
      ⦃ o it' =>
        (it.fst.chunks = [] → o = none) ∧
        ∀ c rest, it.fst.chunks = c :: rest →
          o = some (c, it.snd.start) ∧ it'.fst.chunks = rest ∧
            it'.snd.start.val = it.snd.start.val + 1 ⦄ := by
  unfold core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next
  simp only [core.slice.iter.IteratorChunksExact.next]
  rcases hc : it.fst.chunks with _ | ⟨c, rest⟩
  · simp
  · simp only [bind_ok]
    apply WP.spec_bind (rangeFrom_next_spec it.snd h)
    rintro ⟨ob, b'⟩ ⟨rfl, hb'⟩
    simp [hb']

/-- The inner loop of `merkle_levels`, from a state that holds the first parents: parent `i` is H
at the address of height `height` and index `i`, of the nodes `2i` and `2i + 1` of the level
below. -/
theorem merkle_parents_loop_spec {T0 : Type}
    (inst : core.ops.function.Fn T0 (U32 × U32) (Std.Array U8 22#usize))
    (hashes : hash.Hashes) (S : Node) (hS : HashesRel hashes S)
    (address_at : T0) (addr : Nat → Nat → Address)
    (haddr : ∀ h i : U32,
      inst.call address_at (h, i) ⦃ a => ofArray a = (addr h.val i.val).encode ⦄)
    (height : U32) (below : List (Std.Array U8 20#usize)) (n : Nat) (hn : n ≤ 2 ^ 16)
    (iter : core.iter.adapters.zip.Zip (core.slice.iter.ChunksExact (Std.Array U8 20#usize))
      (core.ops.range.RangeFrom U32))
    (parents : alloc.vec.Vec (Std.Array U8 20#usize))
    (hle : parents.length ≤ n) (hstart : iter.snd.start.val = parents.length)
    (hchunks : iter.fst.chunks.map (·.val) =
      (List.range' parents.length (n - parents.length)).map fun j =>
        (below.drop (2 * j)).take 2)
    (hbelow : 2 * n ≤ below.length)
    (hinv : ∀ i < parents.length, node parents.val[i]! =
      Id.run (Hashes.blake2.H S (addr height.val i) (node below[2 * i]!)
        (node below[2 * i + 1]!))) :
    sign.merkle_levels_loop0_loop0 inst iter hashes address_at height parents ⦃ r =>
      r.length = n ∧ ∀ i < n, node r.val[i]! =
        Id.run (Hashes.blake2.H S (addr height.val i) (node below[2 * i]!)
          (node below[2 * i + 1]!)) ⦄ := by
  unfold sign.merkle_levels_loop0_loop0
  apply loop.spec_decr_nat
    (measure := fun (q : core.iter.adapters.zip.Zip
        (core.slice.iter.ChunksExact (Std.Array U8 20#usize)) (core.ops.range.RangeFrom U32) ×
        alloc.vec.Vec (Std.Array U8 20#usize)) => n - q.2.length)
    (inv := fun (q : core.iter.adapters.zip.Zip
        (core.slice.iter.ChunksExact (Std.Array U8 20#usize)) (core.ops.range.RangeFrom U32) ×
        alloc.vec.Vec (Std.Array U8 20#usize)) =>
      q.2.length ≤ n ∧ q.1.snd.start.val = q.2.length ∧
      q.1.fst.chunks.map (·.val) =
        (List.range' q.2.length (n - q.2.length)).map (fun j => (below.drop (2 * j)).take 2) ∧
      ∀ i < q.2.length, node q.2.val[i]! =
        Id.run (Hashes.blake2.H S (addr height.val i) (node below[2 * i]!)
          (node below[2 * i + 1]!)))
  · rintro ⟨it, parents⟩ ⟨hle, hstart, hchunks, hinv⟩
    simp only at hle hstart hchunks hinv ⊢
    unfold sign.merkle_levels_loop0_loop0.body
    step with zip_pairs_next_spec it (by scalar_tac) as ⟨o, iter1, o_none, o_some⟩
    rcases hc : it.fst.chunks with _ | ⟨c, rest⟩
    · rw [hc] at hchunks
      obtain rfl := o_none hc
      simp only [WP.spec_ok]
      have hnl : n - parents.length = 0 := by
        by_contra hne
        obtain ⟨m, hm⟩ : ∃ m, n - parents.length = m + 1 := ⟨n - parents.length - 1, by omega⟩
        rw [hm] at hchunks
        simp [List.range'_succ] at hchunks
      exact ⟨by omega, fun i hi => hinv i (by omega)⟩
    · rw [hc] at hchunks
      obtain ⟨rfl, hrest, hst⟩ := o_some c rest hc
      have hlt : parents.length < n := by
        by_contra hge
        have : n - parents.length = 0 := by omega
        rw [this] at hchunks
        simp at hchunks
      obtain ⟨m, hm⟩ : ∃ m, n - parents.length = m + 1 := ⟨n - parents.length - 1, by omega⟩
      rw [hm, List.range'_succ, List.map_cons, List.map_cons] at hchunks
      obtain ⟨hcval, hrestval⟩ := List.cons.inj hchunks
      have hcv : c.val = [below[2 * parents.length]!, below[2 * parents.length + 1]!] := by
        rw [hcval]
        have h1 : 2 * parents.length + 1 < below.length := by omega
        rw [List.take_add_one, List.take_add_one, List.take_zero]
        simp [List.getElem?_drop, getElem!_pos, h1,
          show 2 * parents.length < below.length by omega]
      simp only
      step with haddr height it.snd.start as ⟨a, a_post⟩
      step as ⟨a1, a1_post⟩
      step as ⟨a2, a2_post⟩
      step with Hashes.h_spec hashes S hS a _ a_post as ⟨a3, a3_post⟩
      step as ⟨parents1, parents1_post⟩
      have hpl : parents1.length = parents.length + 1 := by
        show parents1.val.length = parents.val.length + 1
        rw [parents1_post]; simp
      refine ⟨by omega, by rw [hst, hstart, hpl], ?_, ?_, by omega⟩
      · rw [hrest, hrestval, hpl]
        have : n - (parents.length + 1) = m := by omega
        rw [this]
      · intro j hj
        rw [parents1_post]
        by_cases hje : j = parents.length
        · subst hje
          have hl : parents.length = parents.val.length := rfl
          rw [hl, getElem!_append_self, a3_post, hstart, ← hl]
          have e1 : a1 = below[2 * parents.length]! := by rw [a1_post]; simp [hcv]
          have e2 : a2 = below[2 * parents.length + 1]! := by rw [a2_post]; simp [hcv]
          rw [e1, e2]
        · have hl : parents.length = parents.val.length := rfl
          rw [getElem!_append_lt _ _ _ (by omega)]
          exact hinv j (by omega)
  · exact ⟨hle, hstart, hchunks, hinv⟩

/-- Level `j` of `levels` holds the `2^(n - j)` nodes at height `j` of the tree with the leaves
`leaf` and the parent hash `par`. -/
def LevelsOk (leaf : Nat → Node) (par : Nat → Nat → Node → Node → Node) (n : Nat)
    (levels : List (alloc.vec.Vec (Std.Array U8 20#usize))) : Prop :=
  ∀ j < levels.length, (levels[j]!).val.length = 2 ^ (n - j) ∧
    ∀ i < 2 ^ (n - j), node (levels[j]!).val[i]! = MerkleExtraction.node leaf par j i

/-- The outer loop of `merkle_levels`, from a state that holds the first levels of a tree with
`2^n` leaves: it returns all `n + 1` levels. -/
theorem merkle_levels_loop_spec {T0 : Type}
    (inst : core.ops.function.Fn T0 (U32 × U32) (Std.Array U8 22#usize))
    (hashes : hash.Hashes) (S : Node) (hS : HashesRel hashes S)
    (address_at : T0) (addr : Nat → Nat → Address)
    (haddr : ∀ h i : U32,
      inst.call address_at (h, i) ⦃ a => ofArray a = (addr h.val i.val).encode ⦄)
    (leaf : Nat → Node) (n : Nat) (hn : n ≤ 16)
    (levels : alloc.vec.Vec (alloc.vec.Vec (Std.Array U8 20#usize)))
    (iter : core.ops.range.RangeFrom U32)
    (hh : iter.start.val = levels.length) (hpos : 1 ≤ levels.length) (hle : levels.length ≤ n + 1)
    (hok : LevelsOk leaf (fun h i L R => Id.run (Hashes.blake2.H S (addr h i) L R)) n
      levels.val) :
    sign.merkle_levels_loop0 inst iter hashes address_at levels ⦃ r =>
      r.length = n + 1 ∧
      LevelsOk leaf (fun h i L R => Id.run (Hashes.blake2.H S (addr h i) L R)) n r.val ⦄ := by
  unfold sign.merkle_levels_loop0
  apply loop.spec_decr_nat
    (measure := fun (q : core.ops.range.RangeFrom U32 ×
        alloc.vec.Vec (alloc.vec.Vec (Std.Array U8 20#usize))) => n + 1 - q.2.length)
    (inv := fun (q : core.ops.range.RangeFrom U32 ×
        alloc.vec.Vec (alloc.vec.Vec (Std.Array U8 20#usize))) =>
      q.1.start.val = q.2.length ∧ 1 ≤ q.2.length ∧ q.2.length ≤ n + 1 ∧
      LevelsOk leaf (fun h i L R => Id.run (Hashes.blake2.H S (addr h i) L R)) n q.2.val)
  · rintro ⟨it, levels⟩ ⟨hh, hpos, hle, hok⟩
    simp only at hh hpos hle hok ⊢
    unfold sign.merkle_levels_loop0.body
    step with rangeFrom_next_spec it (by scalar_tac) as ⟨o, iter1, o_post, iter1_post⟩
    subst o_post
    simp only
    have hL : levels.val.length = levels.length := rfl
    step as ⟨i1, i1_post⟩
    have hi1 : i1.val = levels.val.length - 1 := by rw [i1_post]; rfl
    step as ⟨below, below_post⟩
    have hbelow : below = levels.val[levels.val.length - 1]! := by
      rw [below_post, getElem!_pos levels.val _ (by omega)]
      simp only [hi1]
    obtain ⟨hblen, hbnodes⟩ := hok (levels.val.length - 1) (by omega)
    rw [← hbelow] at hblen hbnodes
    by_cases hone : below.len = 1#usize
    · simp only [hone, ↓reduceIte, WP.spec_ok]
      have h1 : below.val.length = 1 := by
        have : below.len.val = 1 := by rw [hone]; rfl
        simpa using this
      have hz : n - (levels.val.length - 1) = 0 := by
        rw [h1] at hblen
        exact (Nat.pow_eq_one.mp hblen.symm).resolve_left (by decide)
      exact ⟨by omega, hok⟩
    · simp only [hone, ↓reduceIte]
      have hne : below.val.length ≠ 1 := by
        intro h
        apply hone
        have : below.len.val = 1 := by simpa using h
        scalar_tac
      have hm : n - (levels.val.length - 1) = (n - levels.val.length) + 1 := by
        have : n - (levels.val.length - 1) ≠ 0 := by
          intro h0
          rw [h0] at hblen
          exact hne hblen
        omega
      have hp2 : 2 ^ (n - (levels.val.length - 1)) = 2 * 2 ^ (n - levels.val.length) := by
        rw [hm, Nat.pow_succ, Nat.mul_comm]
      rw [hp2] at hblen
      have hpow : 2 ^ (n - levels.val.length) ≤ 2 ^ 16 :=
        Nat.pow_le_pow_right (by decide) (by omega)
      step as ⟨i4, i4_post⟩
      obtain ⟨ce, hce, hchunks⟩ := chunks_exact_pairs_spec (alloc.vec.Vec.deref below)
        (2 ^ (n - levels.val.length)) (by simpa [alloc.vec.Vec.deref] using hblen)
      simp only [hce, bind_ok, core.iter.traits.iterator.Iterator.zip.trait_default,
        core.iter.traits.iterator.Iterator.zip.default,
        core.iter.traits.collect.IntoIterator.Blanket.into_iter]
      step with merkle_parents_loop_spec inst hashes S hS address_at addr haddr it.start
        below.val (2 ^ (n - levels.val.length)) hpow ⟨ce, { start := 0#u32 }⟩
        (alloc.vec.Vec.with_capacity (Std.Array U8 20#usize) i4)
        (by simp [alloc.vec.Vec.with_capacity]) (by simp [alloc.vec.Vec.with_capacity])
        (by simpa [alloc.vec.Vec.with_capacity, alloc.vec.Vec.deref, List.range_eq_range']
          using hchunks)
        (by omega) (by simp [alloc.vec.Vec.with_capacity])
        as ⟨parents1, parents1_post, parents1_post1⟩
      step as ⟨levels1, levels1_post⟩
      have hl1 : levels1.val.length = levels.val.length + 1 := by rw [levels1_post]; simp
      have hh' : it.start.val = levels.val.length := hh
      refine ⟨by show iter1.start.val = levels1.val.length; omega,
        by show 1 ≤ levels1.val.length; omega,
        by show levels1.val.length ≤ n + 1; omega, ?_,
        by show n + 1 - levels1.val.length < n + 1 - levels.val.length; omega⟩
      intro j hj
      rw [levels1_post]
      by_cases hje : j = levels.val.length
      · subst hje
        rw [getElem!_append_self]
        refine ⟨parents1_post, ?_⟩
        intro i hi
        rw [parents1_post1 i hi, hbnodes (2 * i) (by omega), hbnodes (2 * i + 1) (by omega),
          hh']
        obtain ⟨m, hm'⟩ : ∃ m, levels.val.length = m + 1 := ⟨levels.val.length - 1, by omega⟩
        simp only [hm', Nat.add_sub_cancel]
        rfl
      · rw [getElem!_append_lt _ _ _ (by omega)]
        exact hok j (by omega)
  · exact ⟨hh, hpos, hle, hok⟩

/-- `merkle_levels` returns the `n + 1` levels of the tree over `2^n` leaves, with H at the
addresses `addr`, which the closure `address_at` computes. -/
theorem merkle_levels_spec {T0 : Type}
    (inst : core.ops.function.Fn T0 (U32 × U32) (Std.Array U8 22#usize))
    (hashes : hash.Hashes) (S : Node) (hS : HashesRel hashes S)
    (address_at : T0) (addr : Nat → Nat → Address)
    (haddr : ∀ h i : U32,
      inst.call address_at (h, i) ⦃ a => ofArray a = (addr h.val i.val).encode ⦄)
    (leaves : alloc.vec.Vec (Std.Array U8 20#usize)) (n : Nat) (hn : n ≤ 16)
    (hlen : leaves.length = 2 ^ n) :
    sign.merkle_levels inst hashes leaves address_at ⦃ r =>
      r.length = n + 1 ∧
      LevelsOk (fun i => node leaves.val[i]!)
        (fun h i L R => Id.run (Hashes.blake2.H S (addr h i) L R)) n r.val ⦄ := by
  unfold sign.merkle_levels
  simp only [lift, bind_ok]
  apply merkle_levels_loop_spec inst hashes S hS address_at addr haddr _ n hn _ { start := 1#u32 }
  · rfl
  · show 1 ≤ 1
    omega
  · show 1 ≤ n + 1
    omega
  · intro j hj
    obtain rfl : j = 0 := by
      have : j < 1 := hj
      omega
    exact ⟨hlen, fun i _ => rfl⟩

/-! ## Derived siblings -/

/-- The first 20 bytes of a 64-byte digest, as a Rust node, are `first20` of the digest. -/
theorem node_first20 (d : Digest512) (a : Std.Array U8 20#usize)
    (h : a.val = (toArray d rfl : Std.Array U8 64#usize).val.take 20) : node a = first20 d := by
  apply Vector.toArray_inj.mp
  apply Array.ext
  · simp [node]
  · intro i h1 h2
    simp [node, ofArray, ofList, first20, h]

/-- The Rust personalization of derived siblings is the specification's. -/
theorem pruned_node_personalization :
    ofArray layout.PRUNED_NODE_PERSONALIZATION = siblingPersonalization.toArray := by
  simp only [global_simps]
  rfl

/-- `a[..]` of an array is the array as a slice. -/
@[simp] theorem array_index_full {N : Usize} (a : Std.Array U8 N) :
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeFullSlice U8)) a () = ok a.to_slice := by
  simp [core.array.Array.index, core.ops.index.IndexSlice, core.slice.index.Slice.index]

/-! ## The tree of a layer -/

/-- The leftmost node at height `h` of the tree of `p` for the seeds `k`, with the leaves built up
to height `built`: `PrunedExtraction.spine` with the one-time public keys, H at type 2 and the
derived siblings. -/
def treeSpine (k : Seeds) (p : Position) (built h : Nat) : Node :=
  PrunedExtraction.spine (fun i => Id.run (xmssLeaf Hashes.blake2 k p i))
    (fun h i L R => Id.run (treeParent Hashes.blake2 k.S p h i L R))
    (fun h => Id.run (derivedSibling Hashes.blake2 k.S k.skPrf p h)) built h

/-- The levels of a tree below height `h`: below the built height, level `j` holds the
`2^(built - j)` nodes of the full tree over the built leaves; from the built height, level `j`
holds the leftmost node and the derived sibling. -/
def LowerLevels (k : Seeds) (p : Position) (built h : Nat)
    (levels : List (alloc.vec.Vec (Std.Array U8 20#usize))) : Prop :=
  (∀ j < built, (levels[j]!).val.length = 2 ^ (built - j) ∧
    ∀ i < 2 ^ (built - j), node (levels[j]!).val[i]! =
      MerkleExtraction.node (fun i => Id.run (xmssLeaf Hashes.blake2 k p i))
        (fun h i L R => Id.run (treeParent Hashes.blake2 k.S p h i L R)) j i) ∧
  ∀ j, built ≤ j → j < h → ∃ a b, (levels[j]!).val = [a, b] ∧
    node a = treeSpine k p built j ∧
    node b = Id.run (derivedSibling Hashes.blake2 k.S k.skPrf p j)

/-- The loop of `SigningKey::fold_pruned_siblings` over the heights above the built leaves, from a
state whose top level is the leftmost node at height `iter.start`: it ends with the leftmost node
at height `iter.end` as the top level, and it keeps the levels below. -/
theorem fold_pruned_siblings_loop_spec (signer : sign.SigningKey) (k : Seeds)
    (hsk : KeyRel signer k) (hpk : ofList (signer.public_key.val.take 20) = k.S.toArray)
    (key : hash.Position) (p : Position) (hk : PosRel key p) (built : Nat)
    (iter : core.ops.range.Range Usize)
    (levels : alloc.vec.Vec (alloc.vec.Vec (Std.Array U8 20#usize)))
    (hfull : iter.end.val ≤ 16) (hb : built ≤ iter.start.val)
    (hs : iter.start.val ≤ iter.end.val) (hlen : levels.val.length = iter.start.val + 1)
    (htop : ∃ x, (levels.val[iter.start.val]!).val = [x] ∧
      node x = treeSpine k p built iter.start.val)
    (hlow : LowerLevels k p built iter.start.val levels.val) :
    sign.SigningKey.fold_pruned_siblings_loop iter signer key levels ⦃ r =>
      r.val.length = iter.end.val + 1 ∧ (∃ x, (r.val[iter.end.val]!).val = [x] ∧
        node x = treeSpine k p built iter.end.val) ∧
      LowerLevels k p built iter.end.val r.val ⦄ := by
  unfold sign.SigningKey.fold_pruned_siblings_loop
  apply loop.spec_decr_nat
    (measure := fun (q : core.ops.range.Range Usize ×
      alloc.vec.Vec (alloc.vec.Vec (Std.Array U8 20#usize))) => iter.end.val - q.1.start.val)
    (inv := fun (q : core.ops.range.Range Usize ×
      alloc.vec.Vec (alloc.vec.Vec (Std.Array U8 20#usize))) =>
      q.1.end = iter.end ∧ built ≤ q.1.start.val ∧ q.1.start.val ≤ iter.end.val ∧
      q.2.val.length = q.1.start.val + 1 ∧ (∃ x, (q.2.val[q.1.start.val]!).val = [x] ∧
        node x = treeSpine k p built q.1.start.val) ∧
      LowerLevels k p built q.1.start.val q.2.val)
  · rintro ⟨it, levels⟩ ⟨hend, hb, hs, hlen, ⟨x, hx, hnode⟩, hlow⟩
    simp only at hend hb hs hlen hx hnode hlow ⊢
    unfold sign.SigningKey.fold_pruned_siblings_loop.body
    have hS := hsk.hashes
    step as ⟨o, iter1, o_post, o_post1⟩
    have hie : it.end.val = iter.end.val := by rw [hend]
    by_cases hlt : it.start.val < it.end.val
    · simp only [hlt, ↓reduceIte] at o_post
      obtain ⟨rfl, hst⟩ := o_post
      simp only [array_index_full, bind_ok, lift]
      step as ⟨s2, s2_post, s2_len⟩
      · simp [global_simps]
      have hs2 : ofSlice s2 = k.S.toArray := by
        rw [← hpk]
        simp [ofSlice, s2_post, List.slice, global_simps]
      have hmac : backend.KeyedBlake2b.personalized signer.sk_prf.to_slice
          layout.PRUNED_NODE_PERSONALIZATION.to_slice s2 =
          ok (keyedState (ofArray signer.sk_prf) (ofArray layout.PRUNED_NODE_PERSONALIZATION)
            (ofSlice s2)) := by
        have h20 : s2.length = 20 := by simpa [global_simps] using s2_len
        rw [KeyedBlake2b.personalized_eq _ _ _ (by simp) (by omega) (by simp), ofSlice_to_slice,
          ofSlice_to_slice]
      rw [hmac]
      simp only [bind_ok]
      step with Position.tree_node_spec key p hk as ⟨a2, a2_post⟩
      simp only [KeyedBlake2b.update_eq, bind_ok]
      step as ⟨last, last_post⟩
      step as ⟨pair, index_mut_back, pair_post, back_post⟩
      have h20s2 : s2.length = 20 := by simpa [global_simps] using s2_len
      simp only [zeroizing_new, zeroizing_deref_mut, zeroizing_deref, bind_ok]
      step with KeyedBlake2b.finalize_into_spec (ofArray signer.sk_prf)
          (ofArray layout.PRUNED_NODE_PERSONALIZATION) (ofSlice s2 ++ ofSlice a2.to_slice)
          (by simp) (by simp [h20s2])
        as ⟨mac2, tag1, tag1_post⟩
      subst tag1_post
      step as ⟨s4, s4_post, s4_len⟩
      have h20 : s4.length = (20#usize).val := by simpa [global_simps] using s4_len
      simp only [core.array.TryFromArrayCopySlice.try_from, h20, ↓reduceDIte, bind_ok,
        core.result.Result.unwrap]
      generalize ha3 : (Std.Array.from s4.val _ : Std.Array U8 20#usize) = a3
      have ha3v : a3.val = s4.val := by rw [← ha3]; simp
      have hc : (UScalar.cast UScalarTy.U32 it.start).val = it.start.val := by
        rw [UScalar.cast_val_eq]
        simp only [UScalarTy.U32_numBits_eq]
        omega
      have hsib : node a3 = Id.run (derivedSibling Hashes.blake2 k.S k.skPrf p it.start.val) := by
        have h1 : ofArray signer.sk_prf = k.skPrf.toArray := by rw [← hsk.skPrf]; rfl
        rw [node_first20 (BonsaiSpec.Concrete.Blake2.blake2b 64 (ofArray signer.sk_prf)
          (ofArray layout.PRUNED_NODE_PERSONALIZATION) (ofSlice s2 ++ ofSlice a2.to_slice)) a3
          (by rw [ha3v, s4_post]; simp [List.slice, global_simps])]
        show _ = first20 (BonsaiSpec.Concrete.Blake2.blake2b 64 k.skPrf.toArray
          siblingPersonalization.toArray (k.S.toArray ++ (p.treeNode it.start.val 1).encode))
        rw [h1, pruned_node_personalization, hs2, ofSlice_to_slice, a2_post, hc]
      have hll : levels.len.val = levels.val.length := by simp
      have hlastv : last.val = it.start.val := by omega
      have hpair : pair.val = [x] := by
        rw [pair_post, ← hx, getElem!_pos levels.val _ (by omega)]
        simp only [hlastv]
      have hpl : pair.length = 1 := by simp [alloc.vec.Vec.length, hpair]
      step as ⟨pair1, pair1_post⟩
      have hpair1 : pair1.val = [x, a3] := by rw [pair1_post, hpair]; rfl
      step as ⟨i6, i6_post⟩
      step with Position.tree_node_spec key p hk as ⟨a4, a4_post⟩
      step as ⟨a5, a5_post⟩
      step as ⟨a6, a6_post⟩
      step with Hashes.h_spec signer.hashes k.S hS a4 _ a4_post as ⟨parent, parent_post⟩
      have hl1 : (index_mut_back pair1).val = levels.val.set it.start.val pair1 := by
        rw [back_post, alloc.vec.Vec.set_val_eq, hlastv]
      have hl1len : (index_mut_back pair1).val.length = it.start.val + 1 := by
        rw [hl1, List.length_set, hlen]
      step as ⟨levels2, levels2_post⟩
      have ha5 : a5 = x := by rw [a5_post]; simp [hpair1]
      have ha6 : a6 = a3 := by rw [a6_post]; simp [hpair1]
      have hi6 : i6.val = it.start.val + 1 := by rw [i6_post, hc]
      have hkeep : ∀ j < it.start.val, levels2.val[j]! = levels.val[j]! := fun j hj => by
        rw [levels2_post, getElem!_append_lt _ _ _ (by omega), hl1,
          getElem!_set_ne _ _ _ _ (by omega)]
      refine ⟨by rw [o_post1, hend], by omega, by omega, ?_, ⟨parent, ?_, ?_⟩, ⟨?_, ?_⟩,
        by omega⟩
      · rw [levels2_post, List.length_append, hl1len, hst]
        rfl
      · rw [levels2_post, hst, ← hl1len, getElem!_append_self]
        rfl
      · rw [hst, treeSpine, PrunedExtraction.spine_succ_of_le _ _ _ _ hb, parent_post, ha5, ha6,
          hnode, hsib, hi6]
        rfl
      · intro j hj
        rw [hkeep j (by omega)]
        exact hlow.1 j hj
      · intro j hbj hj
        by_cases hje : j = it.start.val
        · subst hje
          refine ⟨x, a3, ?_, hnode, hsib⟩
          rw [levels2_post, getElem!_append_lt _ _ _ (by omega), hl1,
            getElem!_set_self _ _ _ (by omega), hpair1]
        · rw [hkeep j (by omega)]
          exact hlow.2 j hbj (by omega)
    · simp only [hlt, ↓reduceIte] at o_post
      obtain ⟨rfl, hst⟩ := o_post
      simp only [WP.spec_ok]
      have he : it.start.val = iter.end.val := by omega
      rw [← he]
      exact ⟨hlen, ⟨x, hx, hnode⟩, hlow⟩
  · exact ⟨rfl, hb, hs, hlen, htop, hlow⟩

/-- `LIVE_HEIGHTS[layer]` is the live height of the layer. -/
@[step]
theorem live_heights_index_spec (layer : Usize) (h : layer.val < 3) :
    Array.index_usize params.LIVE_HEIGHTS layer ⦃ r => r.val = liveHeight ⟨layer.val, h⟩ ⦄ := by
  simp only [global_simps]
  rcases usize_cases3 layer h with rfl | rfl | rfl <;> step* <;> simp_all

/-- `SigningKey::live_and_full_heights` returns the built height and the full height of the layer.
The built height is the live height for a regular key and the full height for a custody key. -/
theorem live_and_full_heights_spec (signer : sign.SigningKey) (k : Seeds) (hsk : KeyRel signer k)
    (key : hash.Position) (h : key.layer.val < 3) :
    sign.SigningKey.live_and_full_heights signer key ⦃ r =>
      r.1.val = builtHeight k.mode ⟨key.layer.val, h⟩ ∧ r.2.val = height ⟨key.layer.val, h⟩ ⦄ := by
  unfold sign.SigningKey.live_and_full_heights
  rw [heights_eq]
  step with heights_index_spec key.layer h as ⟨full, full_post⟩
  have hm := hsk.mode
  cases hmode : signer.mode with
  | Regular =>
    simp only
    step with live_heights_index_spec key.layer h as ⟨live, live_post⟩
    refine ⟨?_, full_post⟩
    rw [live_post, ← hm, hmode]
    rfl
  | Custody =>
    simp only [WP.spec_ok]
    refine ⟨?_, full_post⟩
    rw [full_post, ← hm, hmode]
    rfl

/-- A lap of the stopwatch without a clock measures nothing. -/
@[simp] theorem stopwatch_lap (stopwatch : trace.NoClock) :
    trace.NoClock.lap stopwatch = ok ((), stopwatch) := rfl

/-- The closure that `SigningKey::tree` passes to `merkle_levels` computes the addresses of tree
nodes. -/
theorem sign_tree_closure_spec (key : hash.Position) (p : Position) (hk : PosRel key p)
    (h i : U32) :
    sign.SigningKey.tree.closure.Insts.CoreOpsFunctionFnPairU32U32ArrayU822.call key (h, i)
      ⦃ a => ofArray a = (p.treeNode h.val i.val).encode ⦄ := by
  unfold sign.SigningKey.tree.closure.Insts.CoreOpsFunctionFnPairU32U32ArrayU822.call
  step*

/-- A node of a tree depends only on the leaves below it. -/
theorem node_congr {α : Type} (leaf leaf' : Nat → α) (par : Nat → Nat → α → α → α) (h i : Nat)
    (hl : ∀ j, i * 2 ^ h ≤ j → j < (i + 1) * 2 ^ h → leaf j = leaf' j) :
    MerkleExtraction.node leaf par h i = MerkleExtraction.node leaf' par h i := by
  induction h generalizing i with
  | zero => exact hl i (by simp) (by simp)
  | succ h ih =>
    rw [MerkleExtraction.node_succ, MerkleExtraction.node_succ, ih (2 * i), ih (2 * i + 1)]
    · intro j h1 h2
      exact hl j (by rw [Nat.pow_succ]; nlinarith) (by rw [Nat.pow_succ]; nlinarith)
    · intro j h1 h2
      exact hl j (by rw [Nat.pow_succ]; nlinarith) (by rw [Nat.pow_succ]; nlinarith)

/-- The leftmost node at the full height is the root of the specification's tree. -/
theorem treeSpine_eq_xmssRoot (k : Seeds) (p : Position) :
    treeSpine k p (builtHeight k.mode p.layer) (height p.layer) =
      Id.run (xmssRoot Hashes.blake2 k p.layer p.tree) := by
  rw [xmssRoot_run, xmssTree_run, prunedSubtree_fst]
  rfl

/-- The levels of the tree at `p` for the seeds `k`: one level for each height up to the height
of the layer, the root of the specification's tree alone in the top level, and the levels below
as `LowerLevels` gives them. -/
def TreeLevels (k : Seeds) (p : Position)
    (levels : List (alloc.vec.Vec (Std.Array U8 20#usize))) : Prop :=
  levels.length = height p.layer + 1 ∧
  (∃ x, (levels[height p.layer]!).val = [x] ∧
    node x = Id.run (xmssRoot Hashes.blake2 k p.layer p.tree)) ∧
  LowerLevels k p (builtHeight k.mode p.layer) (height p.layer) levels

/-- `SigningKey::tree` returns the levels of the tree at `key`, of which the top one is the root
of the specification's tree. -/
theorem tree_spec (signer : sign.SigningKey) (k : Seeds) (hsk : KeyRel signer k)
    (hpk : ofList (signer.public_key.val.take 20) = k.S.toArray) (key : hash.Position)
    (h : key.layer.val < 3) (workers : Usize) (stopwatch : trace.NoClock) :
    sign.SigningKey.tree signer key workers stopwatch ⦃ r =>
      TreeLevels k (positionOf key h) r.1.1.val ⦄ := by
  have hk := posRel_positionOf key h
  have hS := hsk.hashes
  unfold sign.SigningKey.tree
  apply WP.spec_bind (live_and_full_heights_spec signer k hsk key h)
  rintro ⟨live, full⟩ ⟨hlv', full_post'⟩
  have hlv : live.val = builtHeight k.mode ⟨key.layer.val, h⟩ := hlv'
  have full_post : full.val = height ⟨key.layer.val, h⟩ := full_post'
  have hbf : builtHeight k.mode ⟨key.layer.val, h⟩ ≤ height ⟨key.layer.val, h⟩ :=
    builtHeight_le _ _
  have hf16 : height ⟨key.layer.val, h⟩ ≤ 16 := by
    generalize (⟨key.layer.val, h⟩ : Fin 3) = l
    fin_cases l <;> decide
  simp only [stopwatch_lap, bind_ok, sign.SigningKey.fold_pruned_siblings]
  step with leaves_spec signer k hsk key (positionOf key h) hk live workers (by omega)
    as ⟨leaves, hleaves_len, hleaves⟩
  step with merkle_levels_spec
    sign.SigningKey.tree.closure.Insts.CoreOpsFunctionFnPairU32U32ArrayU822
    signer.hashes k.S hS key (fun ht i => (positionOf key h).treeNode ht i)
    (sign_tree_closure_spec key (positionOf key h) hk) leaves live.val (by omega)
    hleaves_len as ⟨levels, hlevels_len, hlevels⟩
  -- The top level after `merkle_levels` is the leftmost node at the built height.
  have hll : levels.val.length = live.val + 1 := hlevels_len
  obtain ⟨htl, htn⟩ := hlevels live.val (by omega)
  rw [Nat.sub_self, Nat.pow_zero] at htl htn
  obtain ⟨x, hx⟩ := List.length_eq_one_iff.mp htl
  have hxn : node x = treeSpine k (positionOf key h) (builtHeight k.mode ⟨key.layer.val, h⟩)
      live.val := by
    have h0 := htn 0 (by omega)
    rw [hx] at h0
    rw [treeSpine, PrunedExtraction.spine_of_le _ _ _ _ (by omega)]
    refine Eq.trans h0 (node_congr _ _ _ _ _ fun j _ hj => ?_)
    exact hleaves j (by simpa using hj)
  step with fold_pruned_siblings_loop_spec signer k hsk hpk key (positionOf key h) hk
    (builtHeight k.mode ⟨key.layer.val, h⟩) { start := live, «end» := full } levels
    (by show full.val ≤ 16; omega) (by show _ ≤ live.val; omega)
    (by show live.val ≤ full.val; omega) hll ⟨x, hx, hxn⟩ ⟨fun j hj => by
        rw [← hlv] at hj ⊢
        obtain ⟨hjl, hjn⟩ := hlevels j (by omega)
        refine ⟨hjl, fun i hi => ?_⟩
        rw [hjn i hi]
        refine node_congr _ _ _ _ _ fun m _ hm => hleaves m ?_
        have e : 2 ^ live.val = 2 ^ (live.val - j) * 2 ^ j := by
          rw [← Nat.pow_add]
          congr 1
          omega
        rw [e]
        calc m < (i + 1) * 2 ^ j := hm
          _ ≤ 2 ^ (live.val - j) * 2 ^ j := Nat.mul_le_mul_right _ (by omega),
      fun j hbj hj => by
        have hj' : j < live.val := hj
        omega⟩
    as ⟨levels1, hlevels1_len, x1, hx1, hx1n, hlow1⟩
  have hfp : full.val = height (positionOf key h).layer := full_post
  refine ⟨by rw [hlevels1_len, hfp], ⟨x1, by rw [← hfp]; exact hx1, ?_⟩,
    by rw [← hfp]; exact hlow1⟩
  rw [hx1n, hfp]
  exact treeSpine_eq_xmssRoot k (positionOf key h)

/-- The levels of a tree are determined by the seeds and the position: two lists of levels that
both hold the nodes of the tree are equal. -/
theorem treeLevels_unique (k : Seeds) (p : Position)
    (l l' : List (alloc.vec.Vec (Std.Array U8 20#usize)))
    (h : TreeLevels k p l) (h' : TreeLevels k p l') : l = l' := by
  obtain ⟨hlen, ⟨x, hx, hxn⟩, hlo, hhi⟩ := h
  obtain ⟨hlen', ⟨x', hx', hxn'⟩, hlo', hhi'⟩ := h'
  have hb := builtHeight_le k.mode p.layer
  apply List.ext_getElem (by rw [hlen, hlen'])
  intro j h1 h2
  rw [← getElem!_pos l j h1, ← getElem!_pos l' j h2, alloc.vec.Vec.eq_iff]
  by_cases hj : j < builtHeight k.mode p.layer
  · obtain ⟨hl, hn⟩ := hlo j hj
    obtain ⟨hl', hn'⟩ := hlo' j hj
    apply List.ext_getElem (by rw [hl, hl'])
    intro i hi1 hi2
    apply node_injective
    have e := hn i (by rw [← hl]; exact hi1)
    have e' := hn' i (by rw [← hl]; exact hi1)
    rw [getElem!_pos _ i hi1] at e
    rw [getElem!_pos _ i hi2] at e'
    rw [e, e']
  · by_cases hjh : j < height p.layer
    · obtain ⟨a, b, hab, ha, hb⟩ := hhi j (by omega) hjh
      obtain ⟨a', b', hab', ha', hb'⟩ := hhi' j (by omega) hjh
      rw [hab, hab', node_injective (ha.trans ha'.symm), node_injective (hb.trans hb'.symm)]
    · obtain rfl : j = height p.layer := by omega
      rw [hx, hx', node_injective (hxn.trans hxn'.symm)]

end Refinement
