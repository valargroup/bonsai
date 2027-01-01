import Refinement.Simd.Hash

/-! # Batched FORS verification

After each height, completing each lane with the unread siblings of that tree
gives its scalar root. This invariant also covers the initial leaf hashes.
-/

namespace Refinement.Simd
open Aeneas Aeneas.Std Result ControlFlow
open Refinement.Bytes BonsaiSpec.Scheme
open zpq_blake2_160.Simd
open zpq_blake2_160 (hash.Position hash.Reader hash.MessageDigest)

namespace Fors

abbrev Blocks := Std.Array Block 18#usize
abbrev Batch := Std.Array Digest 18#usize
abbrev Indices := Std.Array U32 18#usize

structure Forest where
  seed : Node
  pos : Position
  sig : Slice U8
  leaves : Nat → Nat

def Forest.root (f : Forest) (t : Nat) :=
  Id.run (forsRootFromProof Hashes.blake2 f.seed f.pos t (f.leaves t)
    (ForsProof.read (ofSlice f.sig) (220 * t)))

def Finish (f : Forest) (h t : Nat) (i : U32) (d : Digest) : Prop :=
  Id.run (rootFromPath (forsParent Hashes.blake2 f.seed f.pos) h i.val
    (nodeAt (ofArray d) 0) ((ForsProof.read (ofSlice f.sig) (220 * t)).path.toList.drop h)) =
    f.root t

/-- The first `count` blocks will satisfy `Finish` after the next batch hash. -/
def Packed (f : Forest) (s : hash.Hashes) (h n count : Nat) (bs : Blocks) (is : Indices) :=
  ∀ t < count, Finish f h t is.val[t]! (lanes.Prefix.digest s.lanes n bs.val[t]!)

theorem Packed.push {f : Forest} {s : hash.Hashes} {h n : Nat} {bs : Blocks} {is : Indices}
    {t : Usize} (prev : Packed f s h n t.val bs is) (ht : t.val < 18)
    (b : Block) (i : U32) (next : Finish f h t.val i (lanes.Prefix.digest s.lanes n b)) :
    Packed f s h n (t.val + 1) (bs.set t b) (is.set t i) := by
  intro j hj
  rw [Std.Array.set_val_eq, Std.Array.set_val_eq]
  by_cases e : j = t.val
  · subst j
    rw [getElem!_set_self _ _ _ (by scalar_tac), getElem!_set_self _ _ _ (by scalar_tac)]
    exact next
  · rw [getElem!_set_ne _ _ _ _ (Ne.symm e), getElem!_set_ne _ _ _ _ (Ne.symm e)]
    exact prev _ (by omega)

theorem read_node {sig proofs x : Slice U8} (hp : proofs.val = sig.val.take 3960)
    (k : Nat) (hk : k + 20 ≤ 3960) (hx : x.val = List.slice k (k + 20) proofs.val)
    (hl : x.val.length = 20) : ofSlice x = (nodeAt (ofSlice sig) k).toArray := by
  rw [show ofSlice sig = ofList sig.val from rfl, ← nodeAt_take _ 3960 _ hk, ← hp,
    toArray_nodeAt]
  · simp [ofSlice, hx, List.slice]
  · simp [hx, List.slice] at hl
    omega

theorem leaves (f : Forest) (s : hash.Hashes) (hs : HashesRel s f.seed)
    (k : hash.Position) (hk : PosRel k f.pos)
    (lv : Indices) (hlv : ∀ t < 18, lv.val[t]!.val = f.leaves t)
    (hb : ∀ t, f.leaves t < 1024) (rest : hash.Reader)
    (ins : Blocks) (idx : Indices) (proofs : Slice U8)
    (hp : proofs.val = f.sig.val.take 3960) (hlen : proofs.length = 3960) :
    fors.public_key_in_lanes_loop0 220#usize ⟨0#usize, 18#usize⟩ lv rest k ins idx proofs
      ⦃ r bs is => r = rest ∧ Packed f s 0 42 18 bs is ⦄ := by
  unfold fors.public_key_in_lanes_loop0
  apply loop.spec_decr_nat
    (measure := fun (q : core.ops.range.Range Usize × hash.Reader × Blocks × Indices) =>
      18 - q.1.start.val)
    (inv := fun (q : core.ops.range.Range Usize × hash.Reader × Blocks × Indices) =>
      q.1.end = 18#usize ∧ q.1.start.val ≤ 18 ∧ q.2.1 = rest ∧
      Packed f s 0 42 q.1.start.val q.2.2.1 q.2.2.2)
  · rintro ⟨it, r, bs, is⟩ ⟨hend, hle, hr, prev⟩
    simp only at hend hle hr prev ⊢
    subst r
    unfold fors.public_key_in_lanes_loop0.body
    simp only [global_simps]
    step
    by_cases hlt : it.start.val < it.end.val
    · simp only [hlt, ↓reduceIte] at o_post
      obtain ⟨rfl, hn⟩ := o_post
      have ht : it.start.val < 18 := by scalar_tac
      have hv := hlv _ ht
      rw [getElem!_pos lv.val _ (by scalar_tac)] at hv
      have := hb it.start.val
      step*
      step with write_f_input a1 address s1 s (by simp [s1_post]) (by scalar_tac)
        as ⟨b, he⟩
      refine ⟨by rw [o_post1, hend], by scalar_tac, ?_, by scalar_tac⟩
      rw [hn, index_mut_back_post, indices1_post]
      apply prev.push ht
      have hi : i4 = i3 := by simp [i4_post, indices1_post, Std.Array.set_val_eq]
      have hx := read_node hp (220 * it.start.val) (by omega)
        (x := s) (by rw [s_post, i5_post, start_post, Nat.mul_comm]) (by scalar_tac)
      unfold Finish Forest.root
      rw [truncated _ _ (lane_f _ _ hs (f.pos.forsNode 0 i3.val) (nodeAt (ofSlice f.sig) (220 * it.start.val)) _
        (by rw [he, ofList_append, ← ofArray, address_post, hi, ← hx]; rfl))]
      rw [i3_post, i1_post, i2_post, hv]
      rfl
    · simp only [hlt, ↓reduceIte] at o_post
      obtain ⟨rfl, -⟩ := o_post
      rw [show it.start.val = 18 by scalar_tac] at prev
      step*
  · exact ⟨rfl, by simp, rfl, by simp [Packed]⟩

/-- One tree moves to its parent. The low bit determines which input is
the sibling. The remaining path loses exactly its first element. -/
theorem Finish.parent {f : Forest} {s : hash.Hashes} (hs : HashesRel s f.seed)
    {t h : Nat} {i : U32} {d : Digest} (prev : Finish f h t i d) (hh : h < 10)
    (z : U32) (hz : z.val = i.val / 2) (b : Block)
    (packed : ofList (b.val.take 62) = (f.pos.forsNode (h + 1) z.val).encode ++
      (if i.val % 2 = 0 then (nodeAt (ofArray d) 0).toArray ++
        (nodeAt (ofSlice f.sig) (220 * t + 20 * (1 + h))).toArray
       else (nodeAt (ofSlice f.sig) (220 * t + 20 * (1 + h))).toArray ++
        (nodeAt (ofArray d) 0).toArray)) :
    Finish f (h + 1) t z (lanes.Prefix.digest s.lanes 62 b) := by
  unfold Finish at prev ⊢
  have hl : h < (ForsProof.read (ofSlice f.sig) (220 * t)).path.toList.length := by
    simpa [forsHeight] using hh
  rw [List.drop_eq_getElem_cons hl, rootFromPath_cons, ← hz] at prev
  simp only [ForsProof.read, Vector.getElem_toList, Vector.getElem_ofFn, nodeBytes,
    forsParent] at prev ⊢
  by_cases he : i.val % 2 = 0 <;> simp only [he, ↓reduceIte, ← Array.append_assoc] at packed prev <;>
    rw [truncated _ _ (lane_h _ _ hs _ _ _ _ packed)] <;> exact prev

theorem parents (f : Forest) (s : hash.Hashes) (hs : HashesRel s f.seed)
    (k : hash.Position) (hk : PosRel k f.pos) (ins : Blocks) (ds : Batch) (idx : Indices)
    (proofs : Slice U8) (hp : proofs.val = f.sig.val.take 3960) (hlen : proofs.length = 3960)
    (height : U32) (offset : Usize) (h : Nat) (hh : h < 10)
    (he : height.val = h + 1) (ho : offset.val = 20 * (1 + h))
    (before : ∀ j < 18, Finish f h j idx.val[j]! ds.val[j]!) :
    fors.public_key_in_lanes_loop1_loop0 220#usize ⟨0#usize, 18#usize⟩ k ins ds idx proofs
      height offset ⦃ bs is => Packed f s (h + 1) 62 18 bs is ⦄ := by
  unfold fors.public_key_in_lanes_loop1_loop0
  apply loop.spec_decr_nat
    (measure := fun (q : core.ops.range.Range Usize × Blocks × Indices) => 18 - q.1.start.val)
    (inv := fun (q : core.ops.range.Range Usize × Blocks × Indices) =>
      q.1.end = 18#usize ∧ q.1.start.val ≤ 18 ∧
      Packed f s (h + 1) 62 q.1.start.val q.2.1 q.2.2 ∧
      ∀ j, q.1.start.val ≤ j → j < 18 → Finish f h j q.2.2.val[j]! ds.val[j]!)
  · rintro ⟨it, bs, is⟩ ⟨hend, hle, prev, rem⟩
    simp only at hend hle prev rem ⊢
    unfold fors.public_key_in_lanes_loop1_loop0.body
    simp only [global_simps]
    step
    by_cases hlt : it.start.val < it.end.val
    · simp only [hlt, ↓reduceIte] at o_post
      obtain ⟨rfl, hn⟩ := o_post
      have ht : it.start.val < 18 := by scalar_tac
      step as ⟨a, ha⟩
      step as ⟨nd, hnd, _⟩
      step*
      have cur := rem _ (Nat.le_refl _) ht
      rw [getElem!_pos is.val _ (by scalar_tac), ← i3_post,
        getElem!_pos ds.val _ (by scalar_tac), ← ha] at cur
      have hx : ofSlice nd = (nodeAt (ofArray a) 0).toArray := by
        rw [ofArray, toArray_nodeAt _ _ (by simp)]
        simp [ofSlice, hnd, List.slice]
      have hy := read_node hp (220 * it.start.val + 20 * (1 + h)) (by omega)
        (x := sibling) (by rw [sibling_post, i2_post, start_post, i1_post, ho, Nat.mul_comm _ 220])
        (by scalar_tac)
      have parity : (i4 = 0#u32) ↔ i3.val % 2 = 0 := by
        rw [UScalar.eq_equiv, i4_post, UScalar.val_and]
        simp
      by_cases even : i4 = 0#u32 <;> simp only [even, ↓reduceIte, bind_ok] <;>
      · step*
        subst s2
        apply WP.spec_bind (write_h_input _ _ _ _ _ rfl (by scalar_tac) (by scalar_tac))
        intro b hb
        simp only [WP.spec_ok, hn, indices1_post, index_mut_back_post]
        refine ⟨by rw [o_post1, hend], by omega, prev.push ht _ _ ?_, ?_, by omega⟩
        · have hi : i6 = i5 := by simp [i6_post, indices1_post, Std.Array.set_val_eq]
          apply Finish.parent hs cur hh _ (by simp [i5_post, Nat.shiftRight_eq_div_pow])
          rw [hb, ofList_append, ofList_append, ← ofArray, a1_post, he, hi, Array.append_assoc]
          simp only [← parity, even, ↓reduceIte]
          simp only [ofSlice] at hx hy
          rw [hx, hy]
          rfl
        · intro j hj hj'
          rw [Std.Array.set_val_eq, getElem!_set_ne _ _ _ _ (by omega)]
          exact rem j (by omega) hj'
    · simp only [hlt, ↓reduceIte] at o_post
      obtain ⟨rfl, -⟩ := o_post
      rw [show it.start.val = 18 by scalar_tac] at prev
      step*
  · exact ⟨rfl, by simp, by simp [Packed], fun j _ => before j⟩

abbrev Levels := core.iter.adapters.zip.Zip (core.ops.range.RangeFrom U32)
  (core.iter.adapters.step_by.StepBy (core.ops.range.Range Usize))

/-- After `h` parent hashes the next sibling follows the secret and `h` nodes. -/
def Level (it : Levels) (h : Nat) : Prop :=
  it.fst.start.val = h + 1 ∧ it.snd.iter.start.val = 20 * (1 + h) ∧
  it.snd.iter.end = 220#usize ∧ it.snd.step_by = 20#usize

private theorem skip (n : Nat) (r : core.ops.range.Range Usize)
    (h : r.start.val + n ≤ r.end.val) :
    core.iter.adapters.step_by.skipN (core.iter.traits.iterator.IteratorRange
      core.iter.range.StepUsize) r n ⦃ q => q.start.val = r.start.val + n ∧ q.end = r.end ⦄ := by
  induction n generalizing r with
  | zero => simp [core.iter.adapters.step_by.skipN]
  | succ n ih =>
    rw [core.iter.adapters.step_by.skipN]
    simp only [core.iter.traits.iterator.IteratorRange]
    step as ⟨o, r1, o_post, hend⟩
    simp only [show r.start.val < r.end.val by omega, ↓reduceIte] at o_post
    obtain ⟨rfl, hn⟩ := o_post
    step with ih
    scalar_tac

theorem next_level (it : Levels) (h : Nat) (hi : Level it h) (hh : h ≤ 10) :
    core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next
      (core.ops.range.RangeFrom.Insts.CoreIterTraitsIteratorIterator core.iter.range.StepU32)
      (core.iter.traits.iterator.IteratorStepBy
        (core.iter.traits.iterator.IteratorRange core.iter.range.StepUsize)) it ⦃ o it' =>
        if h < 10 then o = some (it.fst.start, it.snd.iter.start) ∧ Level it' (h + 1)
        else o = none ⦄ := by
  obtain ⟨ht, ho, he, hs⟩ := hi
  unfold core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next
  apply WP.spec_bind (rangeFrom_next_spec it.fst (by scalar_tac))
  rintro ⟨oa, a'⟩ ⟨rfl, ha'⟩
  simp only [uncurry,
    core.iter.adapters.step_by.IteratorStepBy.next, core.iter.traits.iterator.IteratorRange,
    hs, Std.bind_assoc]
  step
  rcases x with ⟨o, r⟩
  simp only at x_post x_post1 ⊢
  by_cases hlt : h < 10
  · simp only [show it.snd.iter.start.val < it.snd.iter.end.val by scalar_tac, ↓reduceIte] at x_post
    obtain ⟨rfl, hn⟩ := x_post
    simp only [Std.bind_assoc]
    step with skip
    simp only [hlt, ↓reduceIte, Level]
    scalar_tac
  · simp only [show ¬it.snd.iter.start.val < it.snd.iter.end.val by scalar_tac, ↓reduceIte] at x_post
    obtain ⟨rfl, -⟩ := x_post
    simp [hlt]

theorem Packed.hashed {f : Forest} {s : hash.Hashes} {h n : Nat} {bs : Blocks} {is : Indices}
    (p : Packed f s h n 18 bs is) (ds : Batch) (out : Slice Digest)
    (ho : out.val = bs.val.map (lanes.Prefix.digest s.lanes n)) :
    ∀ j < 18, Finish f h j is.val[j]! (Std.Array.from_slice ds out).val[j]! := by
  intro j hj
  rw [Std.Array.from_slice_val ds out (by simp [ho]), ho,
    getElem!_pos (bs.val.map _) _ (by simp [hj]), List.getElem_map,
    ← getElem!_pos bs.val _ (by scalar_tac)]
  exact p j hj

theorem levels (f : Forest) (s : hash.Hashes) (hs : HashesRel s f.seed)
    (k : hash.Position) (hk : PosRel k f.pos) (ins : Blocks) (ds : Batch) (idx : Indices)
    (proofs : Slice U8) (hp : proofs.val = f.sig.val.take 3960) (hlen : proofs.length = 3960)
    (it : Levels) (hi : Level it 0) (base : ∀ j < 18, Finish f 0 j idx.val[j]! ds.val[j]!) :
    fors.public_key_in_lanes_loop1 220#usize it s k ins ds idx proofs ⦃ out =>
      ∀ j < 18, nodeAt (ofArray out.val[j]!) 0 = f.root j ⦄ := by
  unfold fors.public_key_in_lanes_loop1
  apply loop.spec_decr_nat
    (measure := fun (q : Levels × Blocks × Batch × Indices) => 11 - q.1.fst.start.val)
    (inv := fun (q : Levels × Blocks × Batch × Indices) => ∃ h ≤ 10, Level q.1 h ∧
      ∀ j < 18, Finish f h j q.2.2.2.val[j]! q.2.2.1.val[j]!)
  · rintro ⟨iter, bs, dig, is⟩ ⟨h, hh, hi, inv⟩
    simp only at hi inv ⊢
    unfold fors.public_key_in_lanes_loop1.body
    step with next_level iter h hi hh as ⟨o, next, hn⟩
    by_cases hlt : h < 10
    · simp only [hlt, ↓reduceIte] at hn
      obtain ⟨rfl, hn⟩ := hn
      simp only [global_simps]
      step with parents f s hs k hk bs dig is proofs hp hlen _ _ h hlt hi.1 hi.2.1 inv
        as ⟨blocks, indices, packed⟩
      step*
      refine ⟨⟨h + 1, hlt, hn, ?_⟩, by have := hi.1; have := hn.1; omega⟩
      rw [to_slice_mut_back_post]
      apply packed.hashed
      simp [s2_post, s_post]
    · simp only [hlt, ↓reduceIte] at hn
      subst o
      have he : h = 10 := by omega
      simp only [WP.spec_ok]
      intro j hj
      have hd : (ForsProof.read (ofSlice f.sig) (220 * j)).path.toList.drop 10 = [] :=
        List.drop_eq_nil_of_le (by simp [forsHeight])
      simpa only [Finish, he, hd, rootFromPath_nil, Id.run_pure] using inv j hj
  · exact ⟨0, by decide, hi, base⟩

theorem proof_bytes : zpq_blake2_160.layout.FORS_PROOF_BYTES = ok 220#usize := by
  apply eq_ok_of_spec
  simp only [global_simps]
  step*

/-- Both dispatch outcomes recover the scalar key and leave the same reader. -/
theorem fors_eq (d : Dispatch) (s : hash.Hashes) (seed : Node) (hs : HashesRel s seed)
    (digest : hash.MessageDigest) (lv : Nat → Nat)
    (hlv : ∀ i < 18, digest.fors_leaves.val[i]!.val = lv i) (hb : ∀ i, lv i < 1024)
    (sig : Slice U8) (hlen : 3960 ≤ sig.length) :
    @fors.public_key_from_signature d s digest sig =
      zpq_blake2_160.fors.public_key_from_signature (scalar s) digest sig := by
  unfold fors.public_key_from_signature
  simp only [lanes.available, bind_ok]
  split
  · apply key_eq (fors_public_key_from_signature_spec _ _ hs.base digest lv hlv hb sig hlen)
    unfold fors.public_key_in_lanes
    simp only [proof_bytes, bind_ok, global_simps]
    step as ⟨key, hk⟩
    step as ⟨n, hn⟩
    step as ⟨proofs, rest, hp, hr⟩
    have hproofs : proofs.length = 3960 := by simp [Slice.length, hp, hn]; scalar_tac
    rw [hn] at hp hr
    let f : Forest := ⟨seed, position 0 (u32 digest.index), sig, lv⟩
    step with leaves f s hs key hk _ hlv hb rest _ _ proofs hp hproofs as ⟨r, bs, is, er, packed⟩
    step*
    simp only [core.iter.traits.collect.IntoIterator.Blanket.into_iter, ok.injEq] at iter_post
    have hi : Level iter 0 := by simp [Level, iter_post1, other'_post, ← iter_post, sb_post, sb_post1]
    rw [to_slice_mut_back_post]
    step with levels f s hs key hk bs _ is proofs hp hproofs iter hi as ⟨out, hout⟩
    · exact packed.hashed _ _ (by simp [s3_post, s1_post])
    step with core.array.from_fn.spec_stateless_getElem!
      (post := fun j (v : Std.Array U8 20#usize) => node v = f.root j) as ⟨roots, hrts⟩
    · intro i h
      unfold fors.public_key_in_lanes.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayU820
        fors.public_key_in_lanes.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayU820.call_mut
      step*
      rw [← hout i.val h]
      apply node_eq_nodeAt
      simp [a1_post, s_post, a_post, getElem!_pos out.val i.val (by scalar_tac)]
    · apply WP.spec_bind (compress_roots_spec _ _ hs.base key _ hk roots)
      intro a ha
      simp only [Std.Array.getElem!_Nat_eq] at hrts
      simp only [WP.spec_ok, er]
      refine ⟨?_, hr⟩
      rw [ha, nodes_eq_ofFn roots _ hrts]
      simp [forsPublicKeyFromSig, forsPublicKey]
      rfl
  · rfl

end Fors
end Refinement.Simd
