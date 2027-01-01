import Refinement.Simd.Hash

/-!
# Refinement of the batched WOTS chain walk

`gather_spec` identifies the active chains and their hash inputs. `scatter_spec`
shows where the digests go. `chain_ends_in_lanes_spec` composes both loops with
the batched F model and proves all 53 endpoints against the specification.
-/

namespace Refinement.Simd

open Aeneas Aeneas.Std Result ControlFlow
open zpq_blake2_160.Simd
open zpq_blake2_160 (hash.Position)

abbrev Values := Std.Array (Std.Array U8 20#usize) 53#usize
abbrev Digests := Std.Array Digest 53#usize
abbrev Chains := Std.Array Usize 53#usize

/-- The first `n` lanes have been written back. The rest of the chain values
are unchanged, regardless of what is in the unused digest slots. -/
def Scattered (before after : Values) (ds : Digests) (cs : Chains) (n : Nat) : Prop :=
  (∀ i < n, after.val[cs.val[i]!.val]!.val = ds.val[i]!.val.take 20) ∧
  (∀ j < 53, (∀ i < n, cs.val[i]!.val ≠ j) → after.val[j]! = before.val[j]!)

abbrev Pairs := core.iter.adapters.zip.Zip (core.slice.iter.Iter Usize)
  (core.slice.iter.Iter Digest)

/-- The second inner loop zips the active chain indices with the full digest
buffer. It stops at the shorter slice, including when no chain is active. -/
theorem scatter_spec (vs : Values) (ds : Digests) (cs : Chains) (count : Usize)
    (ids : Slice Usize) (hid : ids.val = cs.val.take count.val)
    (hc : count.val ≤ 53)
    (bound : ∀ i < count.val, cs.val[i]!.val < 53)
    (distinct : ∀ i < count.val, ∀ j < i, cs.val[i]!.val ≠ cs.val[j]!.val) :
    wots.chain_ends_in_lanes_loop0_loop1 ⟨⟨ids, 0⟩, ⟨ds.to_slice, 0⟩⟩ vs
      ⦃ out => Scattered vs out ds cs count.val ⦄ := by
  have hlen : ids.length = count.val := by simp [Slice.length, hid, Nat.min_eq_left hc]
  unfold wots.chain_ends_in_lanes_loop0_loop1
  apply loop.spec_decr_nat
    (measure := fun (q : Pairs × Values) => count.val - q.1.fst.i)
    (inv := fun (q : Pairs × Values) => ∃ i ≤ count.val,
      q.1 = ⟨⟨ids, i⟩, ⟨ds.to_slice, i⟩⟩ ∧ Scattered vs q.2 ds cs i)
  · rintro ⟨it, cur⟩ ⟨i, hi, heq, inv⟩
    simp only at heq inv ⊢
    subst it
    unfold wots.chain_ends_in_lanes_loop0_loop1.body
    simp only [core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next,
      core.slice.iter.IteratorSliceIter.next,
      Slice.len_val, hlen, Std.Array.length_to_slice]
    by_cases h : i < count.val
    · have h53 : i < 53 := by omega
      have heq : ids[i]'(by scalar_tac) = cs.val[i]! := by
        change ids.val[i]'(by scalar_tac) = _
        simp only [hid, List.getElem_take, getElem!_pos cs.val i (by scalar_tac)]
      have hb := bound i h
      simp [h, h53, bind_ok]
      erw [heq]
      step*
      refine ⟨⟨i + 1, h, rfl, ⟨?_, ?_⟩⟩, by omega⟩
      · intro j hj
        rw [a1_post, Std.Array.set_val_eq]
        by_cases e : j = i
        · subst j
          rw [getElem!_set_self _ _ _ (by scalar_tac), a_post, s_post]
          rw [Std.Array.val_to_slice]
          change (ds.to_slice.val[i]'(by scalar_tac)).val.take 20 = _
          simp only [Std.Array.val_to_slice, getElem!_pos ds.val i (by scalar_tac)]
        · have hj' : j < i := by omega
          rw [getElem!_set_ne _ _ _ _ (distinct i h j hj')]
          exact inv.1 j hj'
      · intro j hj unused
        rw [a1_post, Std.Array.set_val_eq, getElem!_set_ne _ _ _ _ (unused i (by omega))]
        exact inv.2 j hj fun k hk => unused k (by omega)
    · simp [show i = count.val by omega] at inv ⊢
      exact inv
  · exact ⟨0, Nat.zero_le _, rfl, by simp [Scattered]⟩

open Refinement.Bytes
open BonsaiSpec.Scheme

abbrev Inputs := Std.Array Block 53#usize
abbrev Digits := Std.Array U32 53#usize

/-- After visiting the first `seen` chains, the active lanes contain all and
only the chains ready for this step, without duplicates, at the right addresses. -/
structure Gathered (p : Position) (digits : Digits) (vs : Values) (st : U32)
    (seen : Nat) (ins : Inputs) (cs : Chains) (n : Nat) : Prop where
  size : n ≤ seen
  bound : ∀ i < n, cs.val[i]!.val < seen
  distinct : ∀ i < n, ∀ j < i, cs.val[i]!.val ≠ cs.val[j]!.val
  active : ∀ i < n, digits.val[cs.val[i]!.val]!.val ≤ st.val
  covers : ∀ j < seen, digits.val[j]!.val ≤ st.val → ∃ i < n, cs.val[i]!.val = j
  packed : ∀ i < n, ofList (ins.val[i]!.val.take 42) =
    (p.chainStep cs.val[i]!.val st.val).encode ++ ofArray vs.val[cs.val[i]!.val]!

private theorem Gathered.skip {p : Position} {digits : Digits} {vs : Values} {st : U32}
    {seen : Nat} {ins : Inputs} {cs : Chains} {n : Nat}
    (g : Gathered p digits vs st seen ins cs n) (h : ¬ digits.val[seen]!.val ≤ st.val) :
    Gathered p digits vs st (seen + 1) ins cs n := by
  refine ⟨Nat.le.step g.size, fun i hi => Nat.lt_succ_of_lt (g.bound i hi),
    g.distinct, g.active, ?_, g.packed⟩
  intro j hj hd
  have hne : j ≠ seen := by rintro rfl; exact h hd
  exact g.covers j (by omega) hd

private theorem Gathered.push {p : Position} {digits : Digits} {vs : Values} {st : U32}
    {seen n : Usize} {ins : Inputs} {cs : Chains} (b : Block)
    (g : Gathered p digits vs st seen.val ins cs n.val)
    (hseen : seen.val < 53) (hd : digits.val[seen.val]!.val ≤ st.val)
    (hb : ofList (b.val.take 42) = (p.chainStep seen.val st.val).encode ++ ofArray vs.val[seen.val]!) :
    Gathered p digits vs st (seen.val + 1) (ins.set n b) (cs.set n seen) (n.val + 1) := by
  have hn := g.size
  have last : (cs.set n seen).val[n.val]! = seen := by
    rw [Std.Array.set_val_eq, getElem!_set_self _ _ _ (by scalar_tac)]
  have prev (i : Nat) (hi : i < n.val) : (cs.set n seen).val[i]! = cs.val[i]! := by
    rw [Std.Array.set_val_eq, getElem!_set_ne _ _ _ _ (by omega)]
  refine ⟨by omega, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h | rfl
    · rw [prev i h]; exact Nat.lt_succ_of_lt (g.bound i h)
    · rw [last]; omega
  · intro i hi j hj
    have hj' : j < n.val := by omega
    rw [prev j hj']
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h | rfl
    · rw [prev i h]; exact g.distinct i h j hj
    · rw [last]; exact (g.bound j hj').ne'
  · intro i hi
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h | rfl
    · rw [prev i h]; exact g.active i h
    · rwa [last]
  · intro j hj h
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hj' | rfl
    · obtain ⟨i, hi, e⟩ := g.covers j hj' h
      exact ⟨i, by omega, by rw [prev i hi, e]⟩
    · exact ⟨n.val, by omega, by rw [last]⟩
  · intro i hi
    rw [Std.Array.set_val_eq]
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h | rfl
    · rw [prev i h, getElem!_set_ne _ _ _ _ (by omega)]
      exact g.packed i h
    · rw [last, getElem!_set_self _ _ _ (by scalar_tac)]
      exact hb

/-- The first inner loop builds the active prefix of the batch from scratch. -/
theorem gather_spec (k : hash.Position) (p : Position)
    (hk : PosRel k p) (digits : Digits)
    (vs : Values) (ins : Inputs) (cs : Chains) (st : U32) :
    wots.chain_ends_in_lanes_loop0_loop0 {start := 0#usize, «end» := 53#usize}
      k digits vs ins cs st 0#usize ⦃ key blocks chains count =>
        key = k ∧ Gathered p digits vs st 53 blocks chains count.val ⦄ := by
  unfold wots.chain_ends_in_lanes_loop0_loop0
  apply loop.spec_decr_nat
    (measure := fun (q : core.ops.range.Range Usize × Inputs × Chains × Usize) =>
      53 - q.1.start.val)
    (inv := fun (q : core.ops.range.Range Usize × Inputs × Chains × Usize) =>
      q.1.end = 53#usize ∧ q.1.start.val ≤ 53 ∧
      Gathered p digits vs st q.1.start.val q.2.1 q.2.2.1 q.2.2.2.val)
  · rintro ⟨it, blocks, chains, n⟩ ⟨hend, hle, inv⟩
    simp only at hend hle inv ⊢
    unfold wots.chain_ends_in_lanes_loop0_loop0.body
    step
    by_cases hlt : it.start.val < it.end.val
    · simp only [hlt, ↓reduceIte] at o_post
      obtain ⟨rfl, hst⟩ := o_post
      have hn := inv.size
      have hi : it.start.val < 53 := by scalar_tac
      step as ⟨i, i_post⟩
      have hd : i = digits.val[it.start.val]! := by
        rw [i_post, getElem!_pos digits.val _ (by scalar_tac)]
      step*
      · step with write_f_input a address s1 s (by simp [s1_post]) (by simp [s_post])
          as ⟨b, hb⟩
        step*
        refine ⟨by rw [o_post1, hend], by scalar_tac, ?_, by scalar_tac⟩
        rw [hst, count1_post, index_mut_back_post, a3_post]
        apply inv.push b hi (by rw [← hd]; scalar_tac)
        rw [hb, ofList_append, s_post, Std.Array.val_to_slice, ← ofArray, address_post,
          a1_post, getElem!_pos vs.val _ (by scalar_tac)]
        simp [i1_post, Refinement.u32_cast_usize, Position.chainStep, toUInt32_val, hk.leaf, addrType,
          ofArray]
      · refine ⟨by rw [o_post1, hend], by scalar_tac, ?_, by scalar_tac⟩
        rw [hst]
        exact inv.skip (by rw [← hd]; scalar_tac)
    · simp only [hlt, ↓reduceIte] at o_post
      obtain ⟨rfl, _⟩ := o_post
      have heq : it.start.val = 53 := by scalar_tac
      rw [heq] at inv
      step*
  · refine ⟨rfl, by simp, ?_⟩
    constructor <;> simp

/-- Completing the unfinished suffix of each chain would give the same
endpoints as completing all the original signature values. -/
def Endpoints (seed : Node) (p : Position) (digits : Digits) (initial cur : Values)
    (st : Nat) : Prop :=
  ∀ j < 53, Id.run (chain Hashes.blake2 seed p j (node cur.val[j]!)
      (max st digits.val[j]!.val) 7) =
    Id.run (chain Hashes.blake2 seed p j (node initial.val[j]!) digits.val[j]!.val 7)

private theorem Endpoints.advance {s : hash.Hashes} {seed : Node} {p : Position}
    {digits : Digits} {initial cur next : Values} {st : U32} {n : Nat}
    {ins : Inputs} {cs : Chains} {ds : Digests}
    (inv : Endpoints seed p digits initial cur st.val)
    (hs : HashesRel s seed) (hlt : st.val < 7)
    (g : Gathered p digits cur st 53 ins cs n)
    (hashed : ∀ i < n, ds.val[i]! = lanes.Prefix.digest s.lanes 42 ins.val[i]!)
    (sc : Scattered cur next ds cs n) :
    Endpoints seed p digits initial next (st.val + 1) := by
  intro j hj
  rw [← inv j hj]
  by_cases h : digits.val[j]!.val ≤ st.val
  · obtain ⟨i, hi, rfl⟩ := g.covers j hj h
    have he := sc.1 i hi
    rw [hashed i hi] at he
    have hf := lane_f s seed hs _ (node cur.val[cs.val[i]!.val]!) _ (g.packed i hi)
    have eq := node_eq_nodeAt next.val[cs.val[i]!.val]!
      (lanes.Prefix.digest s.lanes 42 ins.val[i]!).val 0 he
    rw [eq.trans (truncated _ _ hf), max_eq_left h, max_eq_left (Nat.le.step h),
      chain_succ _ _ _ _ _ _ hlt]
  · have unchanged := sc.2 j hj fun i hi he => h (he ▸ g.active i hi)
    rw [unchanged, max_eq_right (by omega), max_eq_right (by omega)]

/-- The batch output overwrites a prefix of the digest array. No constraint
is needed on the suffix, even when the next step selects more chains. -/
private theorem digest_at (s : hash.Hashes) (blocks : Inputs) (ds out : Digests) (n : Nat)
    (hn : n ≤ 53)
    (he : out.val = ds.val.setSlice! 0 ((blocks.val.take n).map (lanes.Prefix.digest s.lanes 42))) :
    ∀ i < n, out.val[i]! = lanes.Prefix.digest s.lanes 42 blocks.val[i]! := by
  intro i hi
  have hb : i < blocks.val.length := by scalar_tac
  rw [he, getElem!_pos _ _ (by simp [List.setSlice!]; omega), getElem!_pos blocks.val i hb]
  simp [List.setSlice!, Nat.min_eq_left hn]
  rw [List.getElem_append_left (by simp; omega)]
  simp

/-- All 53 chain ends from the SIMD walk agree with the specification,
including steps where no digit is active. -/
theorem chain_ends_in_lanes_spec (s : hash.Hashes) (seed : Node) (hs : HashesRel s seed)
    (k : hash.Position) (p : Position) (hk : PosRel k p)
    (digits : Digits) (vs : Values) :
    wots.chain_ends_in_lanes s k digits vs ⦃ out =>
      ∀ j < 53, node out.val[j]! =
        Id.run (chain Hashes.blake2 seed p j (node vs.val[j]!) digits.val[j]!.val 7) ⦄ := by
  unfold wots.chain_ends_in_lanes
  simp only [wots_max_digit, bind_ok]
  unfold wots.chain_ends_in_lanes_loop0
  apply loop.spec_decr_nat
    (measure := fun (q : core.ops.range.Range U32 × hash.Position × Values × Inputs × Digests ×
      Chains) => 7 - q.1.start.val)
    (inv := fun (q : core.ops.range.Range U32 × hash.Position × Values × Inputs × Digests ×
      Chains) => q.1.end = 7#u32 ∧ q.2.1 = k ∧ Endpoints seed p digits vs q.2.2.1 q.1.start.val)
  · rintro ⟨it, key, cur, ins, ds, cs⟩ ⟨hend, rfl, inv⟩
    simp only at hend inv ⊢
    unfold wots.chain_ends_in_lanes_loop0.body
    simp only [wots_chains, bind_ok, core.slice.Slice.iter,
      core.iter.traits.iterator.Iterator.zip.trait_default,
      core.iter.traits.iterator.Iterator.zip.default,
      SharedArray.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter]
    step
    by_cases hlt : it.start.val < it.end.val
    · simp only [hlt, ↓reduceIte] at o_post
      obtain ⟨rfl, hst⟩ := o_post
      step with gather_spec key p hk digits cur ins cs it.start as ⟨key1, blocks, chains, n, hkey, g⟩
      have hn := g.size
      step*
      have slice_eq (a : Digests) (h : a.val.length ≤ Usize.max) :
          Slice.from a.val h = a.to_slice := by simp [Slice.eq_iff]
      simp only [slice_eq]
      step with scatter_spec cur (index_mut_back s2) chains n s3
        (by simp [s3_post, List.slice]) hn g.bound g.distinct
        as ⟨next, sc⟩
      refine ⟨by rw [o_post1, hend], hkey, ?_, by scalar_tac⟩
      rw [hst]
      apply inv.advance hs (by scalar_tac) g _ sc
      apply digest_at _ blocks ds _ _ hn
      simp [s1_post2, s2_post, s_post, List.slice]
    · simp only [hlt, ↓reduceIte] at o_post
      obtain ⟨rfl, _⟩ := o_post
      step*
      intro j hj
      rw [← inv j hj, chain_done _ _ _ _ _ _ (by scalar_tac)]
  · simp [Endpoints]

abbrev ChainIter := core.slice.iter.IterMut (Std.Array U8 20#usize)

/-- Reading into the mutable iterator fills the prefix already visited.
The delayed writes leave the unvisited suffix untouched. -/
theorem read_chains (it : ChainIter) (hi : it.i = 0) (hl : it.slice.length = 53)
    (sig : Slice U8) (hs : 1060 ≤ sig.length) :
    wots.public_key_from_digits_loop0 it (fun x => x) sig ⦃ rest out =>
      rest.val = sig.val.drop 1060 ∧ out.slice.length = 53 ∧
      ∀ j < 53, node out.slice.val[j]! = nodeAt (ofSlice sig) (20 * j) ⦄ := by
  unfold wots.public_key_from_digits_loop0
  apply loop.spec_decr_nat
    (measure := fun (q : ChainIter × (ChainIter → ChainIter) × Slice U8) => 53 - q.1.i)
    (inv := fun (q : ChainIter × (ChainIter → ChainIter) × Slice U8) =>
      q.1.slice.length = 53 ∧ q.1.i ≤ 53 ∧ q.2.2.val = sig.val.drop (20 * q.1.i) ∧
      ∀ a : ChainIter, a.slice.length = 53 → (q.2.1 a).slice.length = 53 ∧
        ∀ j < 53, node (q.2.1 a).slice.val[j]! =
          if j < q.1.i then nodeAt (ofSlice sig) (20 * j) else node a.slice.val[j]!)
  · rintro ⟨cur, back, reader⟩ ⟨hc, hn, hr, hb⟩
    simp only at hc hn hr hb ⊢
    unfold wots.public_key_from_digits_loop0.body
    apply WP.spec_bind (core.slice.iter.IteratorIterMut.next.spec cur)
    rintro ⟨o, next, write⟩ ⟨hsl, hnone, ho⟩
    simp only [uncurry]
    cases o with
    | none =>
      have he : cur.i = 53 := by omega
      obtain ⟨hl', hf⟩ := hb next (by rw [hsl, hc])
      simp only [WP.spec_ok, hnone]
      exact ⟨by rw [hr, he], hl', fun j hj => by simpa [he, hj] using hf j hj⟩
    | some x =>
      obtain ⟨hlt, -, hnext, hw⟩ := ho
      have hlen : reader.length = sig.length - 20 * cur.i := by simp [Slice.length, hr]
      step as ⟨v, rest, hv, hrest⟩
      · omega
      simp only [hw]
      refine ⟨by rw [hsl, hc], by omega, ?_, ?_, by omega⟩
      · rw [hrest, hr, hnext, List.drop_drop]
        congr 1
      · intro a ha
        obtain ⟨hlen', hf⟩ := hb { a with slice := a.slice.setAtNat cur.i v } (by simp [ha])
        refine ⟨hlen', fun j hj => ?_⟩
        rw [hf j hj, hnext]
        simp only [Slice.getElem!_Nat_setAtNat _ _ _ _ (by omega : cur.i < a.slice.length)]
        have hv' := node_eq_nodeAt v sig.val (20 * cur.i) (by rw [hv, hr])
        rcases lt_trichotomy j cur.i with h | rfl | h
        · simp [h, Nat.lt_succ_of_lt h]
        · simp [hv', ofSlice]
        · simp [h.not_ge, h.ne', h.not_gt]
  · exact ⟨hl, by simp [hi], by simp [hi], fun _ ha => ⟨ha, by simp [hi]⟩⟩

theorem digits_eq (d : Dispatch) (s : hash.Hashes) (seed : Node) (hs : HashesRel s seed)
    (k : hash.Position) (p : Position) (hk : PosRel k p) (ds : Digits)
    (sig : Slice U8) (hlen : 1060 ≤ sig.length) :
    @wots.public_key_from_digits d s k ds sig =
      zpq_blake2_160.wots.public_key_from_digits (scalar s) k ds sig := by
  unfold wots.public_key_from_digits
  simp only [lanes.available, bind_ok]
  split
  · apply key_eq (public_key_from_digits_spec _ _ hs.base k p hk ds
      (fun i => ds.val[i]!.val) (fun _ _ => rfl) sig hlen)
    simp only [lift, Std.Array.to_slice_mut, core.slice.Slice.iter_mut, bind_ok]
    step with read_chains as ⟨rest, out, hr, hl, hv⟩
    step with chain_ends_in_lanes_spec s seed hs k p hk ds as ⟨eps, he⟩
    apply WP.spec_bind (compress_endpoints_spec _ _ hs.base k p hk eps)
    intro r h
    simp only [WP.spec_ok]
    refine ⟨?_, hr⟩
    simp only [Std.Array.from_slice_val (n := 53#usize) _ out.slice (by simpa using hl)] at he
    rw [h, nodes_eq_ofFn eps _ (fun j hj => (he j hj).trans (by rw [hv j hj]))]
    rfl
  · rfl

/-- Includes rejection at either digit check, with the same reader position. -/
theorem wots_eq (d : Dispatch) (s : hash.Hashes) (seed : Node) (hs : HashesRel s seed)
    (k : hash.Position) (p : Position) (hk : PosRel k p) (m : Std.Array U8 20#usize)
    (sig : Slice U8) (hlen : 1064 ≤ sig.length) :
    @wots.public_key_from_signature d s k m sig =
      zpq_blake2_160.wots.public_key_from_signature (scalar s) k m sig := by
  unfold wots.public_key_from_signature zpq_blake2_160.wots.public_key_from_signature
  obtain ⟨⟨ctr, rest⟩, e, -, hr⟩ := exists_ok_of_spec
    (Reader.take_spec sig zpq_blake2_160.layout.WOTS_COUNTER_BYTES (by simp [global_simps]; scalar_tac))
  have hl : 1060 ≤ rest.length := by simp [Slice.length, hr, global_simps]; scalar_tac
  have hd : ∀ ds, @wots.public_key_from_digits d s k ds rest =
      zpq_blake2_160.wots.public_key_from_digits (scalar s) k ds rest :=
    fun ds => digits_eq d s seed hs k p hk ds rest hl
  simp only [e, bind_ok, uncurry, hd]
  rfl

end Refinement.Simd
