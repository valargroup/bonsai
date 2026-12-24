import Refinement.Search
import Refinement.Paths
import Refinement.Randomizer
import Refinement.SignFors

/-!
# The three layers of a signature

The loop of `SigningKey::sign_choosing` in `src/common/sign.rs` appends one layer of the signature per
iteration: the one-time signature of the node below under the smallest qualifying counter
(`SigningKey::wots_sign`), then the authentication path of its one-time key, from the levels of a
tree that it rebuilds (`SigningKey::tree`) or, in the top layer, from the levels that the key
holds (`TopLevels`). The root of that tree is the node that the next layer signs.

- `wots_sign_spec` and `wots_sign_fail`: `SigningKey::wots_sign` appends the counter of
  `otsCounter` and the 53 chain values at their digits (`wots_sign_loop_spec` for the loop over
  the chains), or panics at its `expect` when that search is exhausted.
- `path_loop_spec`: the loop over the heights appends the authentication path of the leaf.
- `sign_layer_spec`, `sign_layer_fail` and `sign_layer`: one iteration of the layer loop
  appends the encoding of the layer of `xmssSign` and continues with the root that `xmssSign`
  returns, or panics when the counter search of `xmssSign` is exhausted.
- `sign_layers_spec`: the whole loop appends the three layers of `signLayers` and gives the
  buffer back, or panics.
-/

namespace Refinement

open Aeneas Aeneas.Std Result ControlFlow
open Refinement.Bytes
open BonsaiSpec.Scheme BonsaiProof.Scheme BonsaiProof.Scheme.SpecLemmas BonsaiProof.Generic
open zpq_blake2_160

/-! ## The one-time signature -/

/-- The bytes of `nodesBytes`: 20 for each node. -/
theorem size_nodesBytes (f : Nat → Node) (n : Nat) : (nodesBytes f n).size = 20 * n := by
  induction n with
  | zero => simp [nodesBytes]
  | succ n ih => simp [nodesBytes, ih]; omega

/-- The bytes of a vector of nodes: 20 for each node. -/
theorem size_concatNodes {n : Nat} (v : Vector Node n) :
    (concatNodes v.toArray).size = 20 * n := by
  rw [concatNodes_eq_nodesBytes v (fun j : Nat => v[j]?.getD (Vector.replicate 20 (0 : UInt8)))
      (fun j hj => by simp [hj]),
    size_nodesBytes]

/-- `next` of the iterator `digits.into_iter().enumerate()` of `wots_sign`: the next digit comes
with its index, and the iterator ends after the last digit. -/
theorem digits_next_spec
    (iter : core.iter.adapters.enumerate.Enumerate (core.array.iter.IntoIter U32 53#usize))
    (hc : iter.count.val ≤ 53) :
    core.iter.adapters.enumerate.IteratorEnumerate.next
      (core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator U32 53#usize) iter
      ⦃ o iter1 =>
        match iter.iter.rest with
        | [] => o = none
        | h :: rest => o = some (iter.count, h) ∧ iter1.count.val = iter.count.val + 1 ∧
            iter1.iter.rest = rest ⦄ := by
  unfold core.iter.adapters.enumerate.IteratorEnumerate.next
  simp only [core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.next]
  rcases h : iter.iter.rest with _ | ⟨x, rest⟩
  · simp
  · simp only [bind_ok]
    step*

/-- The loop of `SigningKey::wots_sign` over the chains, from a state that has appended the
first chain values: chain `j` is advanced from its secret to the step of digit `j`. -/
theorem wots_sign_loop_spec (signer : sign.SigningKey) (k : Seeds) (hsk : KeyRel signer k)
    (key : hash.Position) (p : Position) (hk : PosRel key p)
    (digits : List U32) (hd : digits.length = 53) (dv : Nat → Nat)
    (hdv : ∀ j < 53, digits[j]!.val = dv j)
    (iter : core.iter.adapters.enumerate.Enumerate (core.array.iter.IntoIter U32 53#usize))
    (back : Slice U8 → Slice U8) (out : Slice U8)
    (hcount : iter.count.val ≤ 53) (hrest : iter.iter.rest = digits.drop iter.count.val)
    (w : List U8) (hw : Writer back w out.length)
    (hwb : ofList w = nodesBytes
      (fun j => Id.run (otsChainValue Hashes.blake2 k p j (dv j))) iter.count.val)
    (hout : 20 * (53 - iter.count.val) ≤ out.length) :
    sign.SigningKey.wots_sign_loop iter back signer.mode signer.sk_seed signer.sk_prf
      signer.public_key signer.hashes signer.top key out ⦃ out' back' =>
      out'.length = out.length - 20 * (53 - iter.count.val) ∧
      ∃ w', Writer back' w' out'.length ∧ ofList w' = nodesBytes
        (fun j => Id.run (otsChainValue Hashes.blake2 k p j (dv j))) 53 ⦄ := by
  unfold sign.SigningKey.wots_sign_loop
  apply loop.spec_decr_nat
    (measure := fun (q : core.iter.adapters.enumerate.Enumerate
      (core.array.iter.IntoIter U32 53#usize) × (Slice U8 → Slice U8) × Slice U8) =>
      53 - q.1.count.val)
    (inv := fun (q : core.iter.adapters.enumerate.Enumerate
      (core.array.iter.IntoIter U32 53#usize) × (Slice U8 → Slice U8) × Slice U8) =>
      q.1.count.val ≤ 53 ∧ q.1.iter.rest = digits.drop q.1.count.val ∧
      q.2.2.length + 20 * (53 - iter.count.val) = out.length + 20 * (53 - q.1.count.val) ∧
      20 * (53 - q.1.count.val) ≤ q.2.2.length ∧
      ∃ w', Writer q.2.1 w' q.2.2.length ∧ ofList w' = nodesBytes
        (fun j => Id.run (otsChainValue Hashes.blake2 k p j (dv j))) q.1.count.val)
  · rintro ⟨it, back, out'⟩ ⟨hcount, hrest, hlen, hout, w', hw, hwb⟩
    simp only at hcount hrest hlen hout hw hwb ⊢
    unfold sign.SigningKey.wots_sign_loop.body
    step with digits_next_spec it hcount as ⟨o, iter1, o_post⟩
    by_cases hlt : it.count.val < 53
    · have hdrop : digits.drop it.count.val =
          digits[it.count.val]! :: digits.drop (it.count.val + 1) := by
        rw [getElem!_pos digits _ (by omega)]
        exact List.drop_eq_getElem_cons (by omega)
      rw [hrest, hdrop] at o_post
      obtain ⟨rfl, hcnt, hrest1⟩ := o_post
      simp only [zeroizing_deref, array_index_full, bind_ok]
      step with secret_chain_spec signer k hsk key p hk it.count digits[it.count.val]!
        as ⟨z, hz⟩
      have hz20 : z.to_slice.length = 20 := by simp
      step with append_spec out' z.to_slice (by rw [hz20]; omega)
        as ⟨out1, append_back, hout1, hw1⟩
      refine ⟨by omega, by rw [hrest1, hcnt], by omega, by omega, ?_, by omega⟩
      refine ⟨w' ++ z.to_slice.val, ?_, ?_⟩
      · have e : z.to_slice.val.length + out1.length = out'.length := by
          show z.to_slice.length + out1.length = out'.length
          omega
        exact Writer.comp (f := back) (g := append_back) (by rw [e]; exact hw) hw1
      · rw [hcnt, nodesBytes, ofList_append, hwb, Std.Array.val_to_slice, ofList_node, hz,
          hdv _ hlt]
    · have h53 : it.count.val = 53 := by omega
      have hnil : digits.drop it.count.val = [] := by
        rw [h53]
        exact List.drop_of_length_le (by omega)
      rw [hrest, hnil] at o_post
      subst o_post
      simp only [WP.spec_ok]
      rw [h53] at hwb
      exact ⟨by omega, w', hw, hwb⟩
  · exact ⟨hcount, hrest, rfl, hout, w, hw, hwb⟩

/-- The counter search of the specification is the smallest-counter search with the honest
rule. -/
theorem otsCounter_eq (S : Node) (p : Position) (V : Node) :
    (otsCounter Hashes.blake2 S p V).run =
      Id.run (smallestCounter (attemptWith honestRule S p V)) := by
  rw [otsCounter, otsAttempt_eq]

/-- `SigningKey::wots_sign`, when the counter search of the specification finds the counter `c`
with the digits `ds`: it appends `be32 c` and the 53 chain values at their digits. -/
theorem wots_sign_spec {T0 : Type}
    (inst : core.ops.function.Fn T0 (Bool × U32) Bool) (sum_ok : T0)
    (hacc : ∀ clear sum, inst.call sum_ok (clear, sum) ⦃ b => b = honestRule clear sum.val ⦄)
    (signer : sign.SigningKey) (k : Seeds) (hsk : KeyRel signer k)
    (key : hash.Position) (p : Position) (hk : PosRel key p)
    (message : Std.Array U8 20#usize) (out : Slice U8) (stopwatch : trace.NoClock)
    (c : UInt32) (ds : Vector Nat 53)
    (hc : (otsCounter Hashes.blake2 k.S p (node message)).run = some (c, ds))
    (hout : 1064 ≤ out.length) :
    sign.SigningKey.wots_sign inst signer key message sum_ok out stopwatch ⦃ _ out1 back _ =>
      out1.length = out.length - 1064 ∧
      ∃ w, w.length = 1064 ∧ Writer back w out1.length ∧
        ofList w = be32 c ++ concatNodes (Vector.ofFn fun i : Fin 53 =>
          (otsChainValue Hashes.blake2 k p i ds[i]).run).toArray ⦄ := by
  unfold sign.SigningKey.wots_sign digits.find_counter
  simp only [core.ops.range.RangeInclusive.new, bind_ok, Std.bind_assoc]
  apply WP.spec_bind (counter_search_spec inst sum_ok honestRule hacc signer.hashes k.S
    hsk.hashes.pk_seed key p hk message)
  rintro ⟨o, it⟩ ⟨hsome, hnone⟩
  rw [otsCounter_eq] at hc
  cases o with
  | none =>
    rw [hnone rfl] at hc
    cases hc
  | some x =>
    obtain ⟨counter, words⟩ := x
    obtain ⟨c', hc', hbytes, hw⟩ := hsome counter words rfl
    rw [hc] at hc'
    obtain ⟨rfl, rfl⟩ : c = c' ∧ ds = digitsOf (digestOf k.S p (node message) c') := by
      simpa using hc'
    simp only [uncurry, core.option.Option.expect, Result.ofOption, bind_ok]
    step with digits_from_words_spec words as ⟨a, ha⟩
    simp only [bind_ok, stopwatch_lap, lift]
    have hc4 : counter.to_slice.length = 4 := by simp
    step with append_spec out counter.to_slice (by rw [hc4]; omega)
      as ⟨out1, append_back, hout1, hw1⟩
    simp only [Array.Insts.CoreIterTraitsCollectIntoIteratorTIntoIter.into_iter, bind_ok,
      core.iter.traits.iterator.Iterator.enumerate.trait_default,
      core.iter.traits.iterator.Iterator.enumerate.default]
    step with wots_sign_loop_spec signer k hsk key p hk a.val (by simp)
      (fun j => (digitsOf (digestOf k.S p (node message) c))[j]?.getD 0)
      (fun j hj => by
        rw [ha j hj, hw.digit j hj]
        simp [digitsOf, hj])
      ⟨⟨a.val⟩, 0#usize⟩ (fun s1 => s1) out1 (by simp) (by simp) [] (Writer.id _)
      (by simp [nodesBytes, ofList]) (by show 20 * (53 - 0) ≤ out1.length; omega)
      as ⟨out2, back, hout2, w2, hw2, hw2b⟩
    have hout2' : out2.length = out1.length - 1060 := hout2
    have h1 : w2.length = 1060 := by
      have h1 : (ofList w2).size = 1060 := by rw [hw2b, size_nodesBytes]
      rwa [size_ofList] at h1
    refine ⟨by rw [hout2', hout1, hc4, Nat.sub_sub], counter.to_slice.val ++ w2, ?_, ?_, ?_⟩
    · rw [List.length_append, h1]
      show counter.to_slice.length + 1060 = 1064
      rw [hc4]
    · have e : w2.length + out2.length = out1.length := by
        omega
      exact Writer.comp (f := append_back) (g := back) (by rw [e]; exact hw1) hw2
    · rw [ofList_append, hw2b, Std.Array.val_to_slice, show ofList counter.val = ofArray counter
        from rfl, hbytes]
      rw [concatNodes_eq_nodesBytes (Vector.ofFn fun i : Fin 53 =>
          (otsChainValue Hashes.blake2 k p i
            (digitsOf (digestOf k.S p (node message) c))[i]).run)
        (fun j => Id.run (otsChainValue Hashes.blake2 k p j
          ((digitsOf (digestOf k.S p (node message) c))[j]?.getD 0)))
        (fun j hj => by simp [hj])]

/-- `SigningKey::wots_sign` panics when the counter search of the specification is
exhausted. -/
theorem wots_sign_fail {T0 : Type}
    (inst : core.ops.function.Fn T0 (Bool × U32) Bool) (sum_ok : T0)
    (hacc : ∀ clear sum, inst.call sum_ok (clear, sum) ⦃ b => b = honestRule clear sum.val ⦄)
    (signer : sign.SigningKey) (k : Seeds) (hsk : KeyRel signer k)
    (key : hash.Position) (p : Position) (hk : PosRel key p)
    (message : Std.Array U8 20#usize) (out : Slice U8) (stopwatch : trace.NoClock)
    (hc : (otsCounter Hashes.blake2 k.S p (node message)).run = none) :
    sign.SigningKey.wots_sign inst signer key message sum_ok out stopwatch = fail .panic := by
  obtain ⟨⟨o, it⟩, hfm, hsome, hnone⟩ := exists_ok_of_spec (counter_search_spec inst sum_ok
    honestRule hacc signer.hashes k.S hsk.hashes.pk_seed key p hk message)
  rw [otsCounter_eq] at hc
  cases o with
  | some x =>
    obtain ⟨counter, words⟩ := x
    obtain ⟨c', hc', -, -⟩ := hsome counter words rfl
    rw [hc] at hc'
    cases hc'
  | none =>
    unfold sign.SigningKey.wots_sign digits.find_counter
    simp [core.ops.range.RangeInclusive.new, hfm, core.option.Option.expect]

/-! ## The authentication path -/

/-- The loop of `SigningKey::sign_choosing` that appends the authentication path of a built
leaf, from a state that has appended the first siblings. -/
theorem path_loop_spec (k : Seeds) (p : Position) (built full : Nat)
    (levels : alloc.vec.Vec (alloc.vec.Vec (Std.Array U8 20#usize))) (key : hash.Position)
    (hlen : levels.val.length = full + 1) (hfull : full ≤ 16)
    (hlow : LowerLevels k p built full levels.val) (hx : key.leaf.val < 2 ^ built)
    (back0 : Slice U8 → Slice U8) (iter : core.ops.range.Range Usize)
    (back : Slice U8 → Slice U8) (out : Slice U8)
    (hend : iter.end.val = full) (hstart : iter.start.val ≤ full)
    (w : List U8) (hw : Writer back w out.length)
    (hwb : ofList w = nodesBytes (pathNode k p built key.leaf.val) iter.start.val)
    (hout : 20 * (full - iter.start.val) ≤ out.length) :
    sign.SigningKey.sign_choosing_loop0_loop0 back0 iter back out key levels
      ⦃ out' key' back0' back' =>
      key' = key ∧ back0' = back0 ∧
      out'.length = out.length - 20 * (full - iter.start.val) ∧
      ∃ w', Writer back' w' out'.length ∧
        ofList w' = nodesBytes (pathNode k p built key.leaf.val) full ⦄ := by
  unfold sign.SigningKey.sign_choosing_loop0_loop0
  apply loop.spec_decr_nat
    (measure := fun (q : core.ops.range.Range Usize × (Slice U8 → Slice U8) × Slice U8) =>
      full - q.1.start.val)
    (inv := fun (q : core.ops.range.Range Usize × (Slice U8 → Slice U8) × Slice U8) =>
      q.1.end.val = full ∧ q.1.start.val ≤ full ∧
      q.2.2.length + 20 * (full - iter.start.val) = out.length + 20 * (full - q.1.start.val) ∧
      20 * (full - q.1.start.val) ≤ q.2.2.length ∧
      ∃ w', Writer q.2.1 w' q.2.2.length ∧
        ofList w' = nodesBytes (pathNode k p built key.leaf.val) q.1.start.val)
  · rintro ⟨it, back, out'⟩ ⟨hend, hstart, hlen', hout, w', hw, hwb⟩
    simp only at hend hstart hlen' hout hw hwb ⊢
    unfold sign.SigningKey.sign_choosing_loop0_loop0.body
    step as ⟨o, iter1, o_post, o_post1⟩
    by_cases hlt : it.start.val < it.end.val
    · simp only [hlt, ↓reduceIte] at o_post
      obtain ⟨rfl, hst⟩ := o_post
      simp only [lift, bind_ok]
      step with sibling_spec k p built full levels it.start key.leaf hlen hfull hlow hx
        (by omega) as ⟨a, ha⟩
      have ha20 : a.to_slice.length = 20 := by simp
      step with append_spec out' a.to_slice (by rw [ha20]; omega)
        as ⟨out1, append_back, hout1, hw1⟩
      refine ⟨by rw [o_post1]; exact hend, by omega, by omega, by omega, ?_, by omega⟩
      refine ⟨w' ++ a.to_slice.val, ?_, ?_⟩
      · have e : a.to_slice.val.length + out1.length = out'.length := by
          show a.to_slice.length + out1.length = out'.length
          omega
        exact Writer.comp (f := back) (g := append_back) (by rw [e]; exact hw) hw1
      · rw [hst, nodesBytes, ofList_append, hwb, Std.Array.val_to_slice, ofList_node, ha]
    · simp only [hlt, ↓reduceIte] at o_post
      obtain ⟨rfl, hst⟩ := o_post
      simp only [WP.spec_ok]
      have he : it.start.val = full := by omega
      rw [he] at hwb
      exact ⟨trivial, trivial, by omega, w', hw, hwb⟩
  · exact ⟨hend, hstart, rfl, hout, w, hw, hwb⟩

/-! ## One iteration of the layer loop -/

/-- The position of a Rust key is the specification position it is related to. -/
theorem positionOf_eq (key : hash.Position) (p : Position) (hk : PosRel key p)
    (h : key.layer.val < 3) : positionOf key h = p := by
  obtain ⟨layer, tree, leaf⟩ := p
  obtain ⟨hl, ht, hf⟩ := hk
  simp only at hl ht hf
  simp only [positionOf, Position.mk.injEq]
  exact ⟨Fin.ext hl, ht, hf⟩

/-- The levels of a tree depend on the layer and the tree of the position only. -/
theorem treeLevels_congr (k : Seeds) (p p' : Position) (hl : p.layer = p'.layer)
    (ht : p.tree = p'.tree) (levels : List (alloc.vec.Vec (Std.Array U8 20#usize)))
    (h : TreeLevels k p levels) : TreeLevels k p' levels := by
  obtain ⟨layer, tree, leaf⟩ := p
  obtain ⟨layer', tree', leaf'⟩ := p'
  simp only at hl ht
  subst hl ht
  exact h

/-- The key `signer` holds the levels of the top tree for the seeds `k`: tree 0 of layer 2. -/
def TopLevels (signer : sign.SigningKey) (k : Seeds) : Prop :=
  TreeLevels k { layer := 2, tree := 0, leaf := 0 } signer.top.val

/-- `TOP_LAYER` evaluates to 2. -/
theorem top_layer : sign.TOP_LAYER = ok 2#usize := by
  apply eq_ok_of_spec
  simp only [global_simps]
  step*

/-- `xmssSign` is exhausted exactly when `otsCounter` is. -/
theorem xmssSign_eq_none (k : Seeds) (p : Position) (V : Node) :
    (xmssSign Hashes.blake2 k p V).run = none ↔
      (otsCounter Hashes.blake2 k.S p V).run = none := by
  rw [← otsSign_eq_none]
  unfold xmssSign
  rw [Id.run_bind]
  cases hc : (otsSign Hashes.blake2 k p V).run with
  | none => simp
  | some r =>
    obtain ⟨c, values⟩ := r
    simp

/-- The closure that `sign_choosing` passes to `wots_sign` applies the counter rule at its
layer. -/
theorem layer_rule_spec {T0 : Type}
    (inst : core.ops.function.Fn T0 (Usize × Bool × U32) Bool) (sum_ok : T0)
    (hacc : ∀ layer clear sum,
      inst.call sum_ok (layer, clear, sum) ⦃ b => b = honestRule clear sum.val ⦄)
    (layer : Usize) (clear : Bool) (sum : U32) :
    (sign.SigningKey.sign_choosing.closure.Insts.CoreOpsFunctionFnPairBoolU32Bool inst).call
      (sum_ok, layer) (clear, sum) ⦃ b => b = honestRule clear sum.val ⦄ :=
  hacc layer clear sum

/-- One iteration of the layer loop of `sign_choosing` at layer `l`, when `xmssSign` returns the
layer `sig` and the root `root`. It appends the encoding of `sig` and continues with `root` as
the node to sign and with the number of the tree as the index. The top layer reads the levels
that the key holds, and the lower layers rebuild their tree. -/
theorem sign_layer_spec {T0 : Type}
    (inst : core.ops.function.Fn T0 (Usize × Bool × U32) Bool) (sum_ok : T0)
    (hacc : ∀ layer clear sum,
      inst.call sum_ok (layer, clear, sum) ⦃ b => b = honestRule clear sum.val ⦄)
    (signer : sign.SigningKey) (k : Seeds) (hsk : KeyRel signer k)
    (hpk : ofList (signer.public_key.val.take 20) = k.S.toArray) (htop : TopLevels signer k)
    (iter : core.ops.range.Range Usize) (l : Fin 3) (hstart : iter.start.val = l.val)
    (hend : iter.end = 3#usize)
    (back : Slice U8 → Slice U8) (stopwatch : trace.NoClock)
    (a : Std.Array trace.Nanos 3#usize) (a1 : Std.Array U32 3#usize)
    (a2 : Std.Array trace.Nanos 3#usize) (a3 : Std.Array trace.TreeTrace 2#usize)
    (n : trace.Nanos) (out : Slice U8) (signed : Std.Array U8 20#usize) (index : U32)
    (hlive : (position l (u32 index)).leaf.toNat < 2 ^ builtHeight k.mode l)
    (htree : l.val = 2 → (position l (u32 index)).tree = 0)
    (sig : XmssSig (height l)) (root : Node)
    (hx : (xmssSign Hashes.blake2 k (position l (u32 index)) (node signed)).run =
      some (sig, root))
    (w0 : List U8) (hw : Writer back w0 out.length)
    (hout : 1064 + 20 * height l ≤ out.length) :
    sign.SigningKey.sign_choosing_loop0.body inst signer sum_ok iter back stopwatch a a1 a2 a3 n
      out signed index ⦃ r =>
      ∃ iter' back' sw a4 a5 a6 a7 n' out' signed1 index1,
        r = cont (iter', back', sw, a4, a5, a6, a7, n', out', signed1, index1) ∧
        iter'.start.val = l.val + 1 ∧ iter'.end = 3#usize ∧
        u32 index1 = (position l (u32 index)).tree ∧ node signed1 = root ∧
        out'.length = out.length - (1064 + 20 * height l) ∧
        ∃ wl, wl.length = 1064 + 20 * height l ∧ Writer back' (w0 ++ wl) out'.length ∧
          ofList wl = sig.encode ⦄ := by
  have hh16 : height l ≤ 16 := (by decide : ∀ l : Fin 3, height l ≤ 16) l
  obtain ⟨hots, hpath, hroot⟩ := (xmssSign_eq_some Hashes.blake2 k (position l (u32 index))
    (node signed) sig root).mp hx
  obtain ⟨ds, hc, hchains⟩ := (otsSign_eq_some Hashes.blake2 k (position l (u32 index))
    (node signed) sig.counter sig.chains).mp hots
  unfold sign.SigningKey.sign_choosing_loop0.body
  step as ⟨o, iter1, o_post, o_post1⟩
  have hlt : iter.start.val < iter.end.val := by rw [hstart, hend]; simp
  simp only [hlt, ↓reduceIte] at o_post
  obtain ⟨rfl, hst⟩ := o_post
  simp only
  step with Position.new_spec iter.start index (by omega) as ⟨key, hkey⟩
  have hl : (⟨iter.start.val, by omega⟩ : Fin 3) = l := Fin.ext hstart
  rw [hl] at hkey
  have hkl : key.layer.val < 3 := by rw [hkey.layer]; exact l.isLt
  have hp : positionOf key hkl = position l (u32 index) := positionOf_eq key _ hkey _
  have hleaf : key.leaf.val < 2 ^ builtHeight k.mode l := by
    have : (position l (u32 index)).leaf.toNat = key.leaf.val := by rw [← hkey.leaf]; rfl
    rw [← this]; exact hlive
  step with wots_sign_spec
    (sign.SigningKey.sign_choosing.closure.Insts.CoreOpsFunctionFnPairBoolU32Bool inst)
    (sum_ok, iter.start) (layer_rule_spec inst sum_ok hacc iter.start) signer k hsk key
    (position l (u32 index)) hkey signed out stopwatch sig.counter ds hc (by omega)
    as ⟨rt, out1, wots_sign_back, hout1, ww, hwwlen, hww, hwwb⟩
  obtain ⟨search_ns, tries⟩ := rt
  show (do
    let a4 ← a.update iter.start search_ns
    _) ⦃ _ ⦄
  step as ⟨a4, ha4⟩
  step as ⟨a5, ha5⟩
  simp only [stopwatch_lap, bind_ok]
  step as ⟨a6, ha6⟩
  simp only [top_layer, bind_ok]
  apply WP.spec_bind (Pₘ := fun (r : trace.NoClock × Std.Array trace.TreeTrace 2#usize ×
      Option (alloc.vec.Vec (alloc.vec.Vec (Std.Array U8 20#usize))) ×
      (Slice U8 → Slice U8)) =>
    r.2.2.2 = wots_sign_back ∧
    TreeLevels k (position l (u32 index)) (core.option.Option.unwrap_or r.2.2.1 signer.top).val)
  · by_cases htl : iter.start = 2#usize
    · simp only [htl, ↓reduceIte]
      obtain rfl : l = 2 := Fin.ext (by rw [← hstart, htl]; rfl)
      refine (WP.spec_ok _).mpr ⟨rfl, ?_⟩
      exact treeLevels_congr k { layer := 2, tree := 0, leaf := 0 } (position 2 (u32 index)) rfl
        (htree rfl).symm signer.top.val htop
    · simp only [htl, ↓reduceIte]
      have hl2 : iter.start.val < 2 := by
        have : iter.start.val ≠ 2 := fun e => htl (by scalar_tac)
        omega
      obtain ⟨⟨⟨levels, tree⟩, sw4⟩, heq, hrt⟩ := exists_ok_of_spec
        (tree_spec signer k hsk hpk key hkl 1#usize ())
      rw [heq]
      simp only [bind_ok]
      step as ⟨a8, ha8⟩
      rw [core.option.Option.unwrap_or_some, ← hp]
      exact hrt
  rintro ⟨stopwatch3, a7, rebuilt, back1⟩ ⟨hback1, hlevels⟩
  simp only at hback1 hlevels ⊢
  subst hback1
  simp only [as_ref_eq, bind_ok, lift]
  obtain ⟨hlen, ⟨x, hxtop, hxn⟩, hlow⟩ := hlevels
  have hlen' : (core.option.Option.unwrap_or rebuilt signer.top).val.length = height l + 1 :=
    hlen
  have hll : (core.option.Option.unwrap_or rebuilt signer.top).len.val = height l + 1 := by
    simp [hlen']
  step as ⟨i2, hi2⟩
  have hi2v : i2.val = height l := by omega
  step with path_loop_spec k (position l (u32 index)) (builtHeight k.mode l) (height l)
    (core.option.Option.unwrap_or rebuilt signer.top)
    key hlen' hh16 hlow hleaf back { start := 0#usize, «end» := i2 } (fun s => s) out1
    hi2v (by simp) [] (Writer.id _) (by simp [nodesBytes, ofList])
    (by show 20 * (height l - 0) ≤ out1.length; omega)
    as ⟨out2, key1, back2, back3, hkey1, hback2, hout2, wp, hwp, hwpb⟩
  subst hkey1 hback2
  step with root_spec (core.option.Option.unwrap_or rebuilt signer.top) (height l) x hlen' hxtop
    as ⟨signed1, hsigned1⟩
  simp only [bind_ok, trace.Nanos.Insts.CoreOpsArithAddAssignNanos.add_assign, WP.spec_ok]
  have hwplen : wp.length = 20 * height l := by
    have h1 : (ofList wp).size = 20 * height l := by rw [hwpb, size_nodesBytes]
    rwa [size_ofList] at h1
  have hout2' : out2.length = out1.length - 20 * height l := by simpa using hout2
  refine ⟨iter1, _, _, a4, a5, a6, a7, _, out2, signed1, key1.tree, rfl, by omega,
    by rw [o_post1, hend], hkey.tree, ?_, by omega, ww ++ wp, ?_, ?_, ?_⟩
  · rw [hsigned1, hxn, hroot, xmssTree_fst]
  · rw [List.length_append, hwwlen, hwplen]
  · have e1 : wp.length + out2.length = out1.length := by omega
    have e2 : (ww ++ wp).length + out2.length = out.length := by
      rw [List.length_append]; omega
    have h12 : Writer (fun s => back1 (back3 s)) (ww ++ wp) out2.length :=
      Writer.comp (f := back1) (g := back3) (by rw [e1]; exact hww) hwp
    exact Writer.comp (f := back2) (g := fun s => back1 (back3 s))
      (by rw [e2]; exact hw) h12
  · rw [ofList_append, hwwb, hwpb, XmssSig.encode, hchains, hpath]
    rw [concatNodes_eq_nodesBytes (xmssTree Hashes.blake2 k (position l (u32 index))).run.2
      (pathNode k (position l (u32 index)) (builtHeight k.mode l) key1.leaf.val)
      (fun j hj => by
        rw [xmssTree_path k _ hlive j hj]
        congr 1
        rw [← hkey.leaf]; rfl)]
    rfl

/-- One iteration of the layer loop of `sign_choosing` panics when the counter search of its
layer is exhausted. -/
theorem sign_layer_fail {T0 : Type}
    (inst : core.ops.function.Fn T0 (Usize × Bool × U32) Bool) (sum_ok : T0)
    (hacc : ∀ layer clear sum,
      inst.call sum_ok (layer, clear, sum) ⦃ b => b = honestRule clear sum.val ⦄)
    (signer : sign.SigningKey) (k : Seeds) (hsk : KeyRel signer k)
    (iter : core.ops.range.Range Usize) (l : Fin 3) (hstart : iter.start.val = l.val)
    (hend : iter.end = 3#usize)
    (back : Slice U8 → Slice U8) (stopwatch : trace.NoClock)
    (a : Std.Array trace.Nanos 3#usize) (a1 : Std.Array U32 3#usize)
    (a2 : Std.Array trace.Nanos 3#usize) (a3 : Std.Array trace.TreeTrace 2#usize)
    (n : trace.Nanos) (out : Slice U8) (signed : Std.Array U8 20#usize) (index : U32)
    (hx : (xmssSign Hashes.blake2 k (position l (u32 index)) (node signed)).run = none) :
    sign.SigningKey.sign_choosing_loop0.body inst signer sum_ok iter back stopwatch a a1 a2 a3 n
      out signed index = fail .panic := by
  have hlt : iter.start.val < iter.end.val := by rw [hstart, hend]; simp
  obtain ⟨⟨o, iter1⟩, hn, ho, -, -⟩ := exists_ok_of_spec
    (core.iter.range.IteratorRange.next_Usize_some_spec iter hlt)
  subst ho
  obtain ⟨key, hk, hkey⟩ := exists_ok_of_spec (Position.new_spec iter.start index (by omega))
  have hl : (⟨iter.start.val, by omega⟩ : Fin 3) = l := Fin.ext hstart
  rw [hl] at hkey
  have hf := wots_sign_fail
    (sign.SigningKey.sign_choosing.closure.Insts.CoreOpsFunctionFnPairBoolU32Bool inst)
    (sum_ok, iter.start) (layer_rule_spec inst sum_ok hacc iter.start) signer k hsk key
    (position l (u32 index)) hkey signed out stopwatch
    ((xmssSign_eq_none k (position l (u32 index)) (node signed)).mp hx)
  unfold sign.SigningKey.sign_choosing_loop0.body
  simp [hn, hk, hf]

/-- The iteration of the layer loop of `sign_choosing` after the last layer ends the loop: it
gives the buffer back from the part that is not written. -/
theorem sign_layer_done {T0 : Type}
    (inst : core.ops.function.Fn T0 (Usize × Bool × U32) Bool) (sum_ok : T0)
    (signer : sign.SigningKey)
    (iter : core.ops.range.Range Usize) (hstart : iter.start.val = 3) (hend : iter.end = 3#usize)
    (back : Slice U8 → Slice U8) (stopwatch : trace.NoClock)
    (a : Std.Array trace.Nanos 3#usize) (a1 : Std.Array U32 3#usize)
    (a2 : Std.Array trace.Nanos 3#usize) (a3 : Std.Array trace.TreeTrace 2#usize)
    (n : trace.Nanos) (out : Slice U8) (signed : Std.Array U8 20#usize) (index : U32) :
    sign.SigningKey.sign_choosing_loop0.body inst signer sum_ok iter back stopwatch a a1 a2 a3 n
      out signed index = ok (done (stopwatch, a, a1, a2, a3, n, out, back out)) := by
  have hge : iter.start.val ≥ iter.end.val := by rw [hstart, hend]; simp
  obtain ⟨⟨o, iter1⟩, hn, ho, -⟩ := exists_ok_of_spec
    (core.iter.range.IteratorRange.next_Usize_none_spec iter hge)
  subst ho
  unfold sign.SigningKey.sign_choosing_loop0.body
  simp [hn]

/-- The layer loop of `sign_choosing` runs one iteration, then continues or ends. -/
theorem sign_layers_unfold {T0 : Type}
    (inst : core.ops.function.Fn T0 (Usize × Bool × U32) Bool) (sum_ok : T0)
    (signer : sign.SigningKey) (iter : core.ops.range.Range Usize)
    (back : Slice U8 → Slice U8) (stopwatch : trace.NoClock)
    (a : Std.Array trace.Nanos 3#usize) (a1 : Std.Array U32 3#usize)
    (a2 : Std.Array trace.Nanos 3#usize) (a3 : Std.Array trace.TreeTrace 2#usize)
    (n : trace.Nanos) (out : Slice U8) (signed : Std.Array U8 20#usize) (index : U32) :
    sign.SigningKey.sign_choosing_loop0 inst iter back signer sum_ok stopwatch a a1 a2 a3 n out
      signed index = (do
        let r ← sign.SigningKey.sign_choosing_loop0.body inst signer sum_ok iter back stopwatch
          a a1 a2 a3 n out signed index
        match r with
        | cont (iter1, back1, sw, a4, a5, a6, a7, n1, out1, signed1, index1) =>
          sign.SigningKey.sign_choosing_loop0 inst iter1 back1 signer sum_ok sw a4 a5 a6 a7 n1
            out1 signed1 index1
        | done x => ok x) := by
  unfold sign.SigningKey.sign_choosing_loop0
  rw [loop]
  congr 1
  funext r
  cases r <;> rfl

/-- One iteration of the layer loop of `sign_choosing` at layer `l`: it appends the layer of
`xmssSign` and continues with its root, or panics when `xmssSign` is exhausted. -/
theorem sign_layer {T0 : Type}
    (inst : core.ops.function.Fn T0 (Usize × Bool × U32) Bool) (sum_ok : T0)
    (hacc : ∀ layer clear sum,
      inst.call sum_ok (layer, clear, sum) ⦃ b => b = honestRule clear sum.val ⦄)
    (signer : sign.SigningKey) (k : Seeds) (hsk : KeyRel signer k)
    (hpk : ofList (signer.public_key.val.take 20) = k.S.toArray) (htop : TopLevels signer k)
    (iter : core.ops.range.Range Usize) (l : Fin 3) (hstart : iter.start.val = l.val)
    (hend : iter.end = 3#usize)
    (back : Slice U8 → Slice U8) (stopwatch : trace.NoClock)
    (a : Std.Array trace.Nanos 3#usize) (a1 : Std.Array U32 3#usize)
    (a2 : Std.Array trace.Nanos 3#usize) (a3 : Std.Array trace.TreeTrace 2#usize)
    (n : trace.Nanos) (out : Slice U8) (signed : Std.Array U8 20#usize) (index : U32)
    (hlive : (position l (u32 index)).leaf.toNat < 2 ^ builtHeight k.mode l)
    (htree : l.val = 2 → (position l (u32 index)).tree = 0)
    (w0 : List U8) (hw : Writer back w0 out.length)
    (hout : 1064 + 20 * height l ≤ out.length) :
    match (xmssSign Hashes.blake2 k (position l (u32 index)) (node signed)).run with
    | none =>
      sign.SigningKey.sign_choosing_loop0.body inst signer sum_ok iter back stopwatch a a1 a2 a3
        n out signed index = fail .panic
    | some (sig, root) =>
      ∃ iter' back' sw a4 a5 a6 a7 n' out' signed1 index1,
        sign.SigningKey.sign_choosing_loop0.body inst signer sum_ok iter back stopwatch a a1 a2
          a3 n out signed index =
          ok (cont (iter', back', sw, a4, a5, a6, a7, n', out', signed1, index1)) ∧
        iter'.start.val = l.val + 1 ∧ iter'.end = 3#usize ∧
        u32 index1 = (position l (u32 index)).tree ∧ node signed1 = root ∧
        out'.length = out.length - (1064 + 20 * height l) ∧
        ∃ wl, wl.length = 1064 + 20 * height l ∧ Writer back' (w0 ++ wl) out'.length ∧
          ofList wl = sig.encode := by
  cases hx : (xmssSign Hashes.blake2 k (position l (u32 index)) (node signed)).run with
  | none =>
    exact sign_layer_fail inst sum_ok hacc signer k hsk iter l hstart hend back stopwatch a a1 a2
      a3 n out signed index hx
  | some x =>
    obtain ⟨sig, root⟩ := x
    obtain ⟨r, hr, iter', back', sw, a4, a5, a6, a7, n', out', signed1, index1, rfl, h⟩ :=
      exists_ok_of_spec (sign_layer_spec inst sum_ok hacc signer k hsk hpk htop iter l hstart
        hend back stopwatch a a1 a2 a3 n out signed index hlive htree sig root hx w0 hw hout)
    exact ⟨iter', back', sw, a4, a5, a6, a7, n', out', signed1, index1, hr, h⟩

/-! ## The three layers -/

/-- The three layers of a signature at the position `J`, from the node `V0` that the one-time
key of layer 0 signs: each layer signs the root of the tree below. `none` if a one-time counter
search is exhausted. -/
def signLayers (k : Seeds) (J : UInt32) (V0 : Node) :
    Option (XmssSig (height 0) × XmssSig (height 1) × XmssSig (height 2)) :=
  match (xmssSign Hashes.blake2 k (position 0 J) V0).run with
  | none => none
  | some (layer0, V1) =>
    match (xmssSign Hashes.blake2 k (position 1 (position 0 J).tree) V1).run with
    | none => none
    | some (layer1, V2) =>
      match (xmssSign Hashes.blake2 k (position 2 (position 1 (position 0 J).tree).tree)
        V2).run with
      | none => none
      | some (layer2, _) => some (layer0, layer1, layer2)

/-- The layer loop of `sign_choosing` appends the three layers of `signLayers` and gives the
buffer back, or panics when a one-time counter search is exhausted. -/
theorem sign_layers_spec {T0 : Type}
    (inst : core.ops.function.Fn T0 (Usize × Bool × U32) Bool) (sum_ok : T0)
    (hacc : ∀ layer clear sum,
      inst.call sum_ok (layer, clear, sum) ⦃ b => b = honestRule clear sum.val ⦄)
    (signer : sign.SigningKey) (k : Seeds) (hsk : KeyRel signer k)
    (hpk : ofList (signer.public_key.val.take 20) = k.S.toArray) (htop : TopLevels signer k)
    (J : UInt32) (hJ : acceptsPosition k.mode J = true)
    (back : Slice U8 → Slice U8) (stopwatch : trace.NoClock)
    (a : Std.Array trace.Nanos 3#usize) (a1 : Std.Array U32 3#usize)
    (a2 : Std.Array trace.Nanos 3#usize) (a3 : Std.Array trace.TreeTrace 2#usize)
    (n : trace.Nanos) (out : Slice U8) (signed : Std.Array U8 20#usize) (index : U32)
    (hindex : u32 index = J) (w0 : List U8) (hw : Writer back w0 out.length)
    (hout : out.length = 3832) :
    match signLayers k J (node signed) with
    | none =>
      sign.SigningKey.sign_choosing_loop0 inst { start := 0#usize, «end» := 3#usize } back signer
        sum_ok stopwatch a a1 a2 a3 n out signed index = fail .panic
    | some (l0, l1, l2) =>
      ∃ sw a4 a5 a6 a7 n' out' r,
        sign.SigningKey.sign_choosing_loop0 inst { start := 0#usize, «end» := 3#usize } back
          signer sum_ok stopwatch a a1 a2 a3 n out signed index =
          ok (sw, a4, a5, a6, a7, n', out', r) ∧
        out'.length = 0 ∧
        ∃ wl, wl.length = 3832 ∧ r.val = w0 ++ wl ∧
          ofList wl = l0.encode ++ l1.encode ++ l2.encode := by
  subst hindex
  have hlive := acceptsPosition_leaf_lt k.mode (u32 index) hJ
  unfold signLayers
  rw [sign_layers_unfold]
  have h0 := sign_layer inst sum_ok hacc signer k hsk hpk htop
    { start := 0#usize, «end» := 3#usize } 0 rfl rfl back stopwatch a a1 a2 a3 n out signed index
    (hlive 0) (fun h => by cases h) w0 hw (by rw [hout]; decide)
  cases hx0 : (xmssSign Hashes.blake2 k (position 0 (u32 index)) (node signed)).run with
  | none =>
    rw [hx0] at h0
    simp only at h0 ⊢
    simp [h0]
  | some x =>
    obtain ⟨sig0, V1⟩ := x
    rw [hx0] at h0
    obtain ⟨it1, back1, sw1, b, b1, b2, b3, n1, out1, signed1, index1, heq1, hs1, he1, hidx1,
      hV1, hlen1, wl0, hwl0, hw1, hwb0⟩ := h0
    rw [heq1]
    simp only [bind_ok]
    rw [sign_layers_unfold]
    have h1 := sign_layer inst sum_ok hacc signer k hsk hpk htop it1 1 hs1 he1 back1 sw1 b b1 b2
      b3 n1 out1 signed1 index1 (by rw [hidx1]; exact hlive 1) (fun h => by cases h)
      (w0 ++ wl0) hw1 (by rw [hlen1, hout]; decide)
    rw [hidx1, hV1] at h1
    cases hx1 : (xmssSign Hashes.blake2 k (position 1 (position 0 (u32 index)).tree) V1).run with
    | none =>
      rw [hx1] at h1
      simp only at h1 ⊢
      simp [h1]
    | some x =>
      obtain ⟨sig1, V2⟩ := x
      rw [hx1] at h1
      obtain ⟨it2, back2, sw2, c, c1, c2, c3, n2, out2, signed2, index2, heq2, hs2, he2, hidx2,
        hV2, hlen2, wl1, hwl1, hw2, hwb1⟩ := h1
      rw [heq2]
      simp only [bind_ok]
      rw [sign_layers_unfold]
      have h2 := sign_layer inst sum_ok hacc signer k hsk hpk htop it2 2 hs2 he2 back2 sw2 c c1
        c2 c3 n2 out2 signed2 index2 (by rw [hidx2]; exact hlive 2)
        (fun _ => by rw [hidx2]; exact pathPos_two_tree (u32 index))
        (w0 ++ wl0 ++ wl1) hw2 (by rw [hlen2, hlen1, hout]; decide)
      rw [hidx2, hV2] at h2
      cases hx2 : (xmssSign Hashes.blake2 k
          (position 2 (position 1 (position 0 (u32 index)).tree).tree) V2).run with
      | none =>
        rw [hx2] at h2
        simp only at h2 ⊢
        simp [h2]
      | some x =>
        obtain ⟨sig2, V3⟩ := x
        rw [hx2] at h2
        obtain ⟨it3, back3, sw3, d, d1, d2, d3, n3, out3, signed3, index3, heq3, hs3, he3,
          hidx3, hV3, hlen3, wl2, hwl2, hw3, hwb2⟩ := h2
        rw [heq3]
        simp only [bind_ok]
        rw [sign_layers_unfold, sign_layer_done inst sum_ok signer it3 hs3 he3]
        simp only [bind_ok]
        have hz : out3.length = 0 := by
          rw [hlen3, hlen2, hlen1, hout]
          decide
        have hnil : out3.val = [] := List.eq_nil_of_length_eq_zero hz
        refine ⟨sw3, d, d1, d2, d3, n3, out3, back3 out3, rfl, hz, wl0 ++ wl1 ++ wl2, ?_, ?_, ?_⟩
        · rw [List.length_append, List.length_append, hwl0, hwl1, hwl2]
          decide
        · rw [hw3 out3 rfl, hnil, List.append_nil]
          simp only [List.append_assoc]
        · rw [ofList_append, ofList_append, hwb0, hwb1, hwb2]
          rfl

end Refinement
