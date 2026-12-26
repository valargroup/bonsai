import Refinement.Fors

/-!
# Refinement of the verifier

`zpq_blake2_160.verify.verify` is the Lean model of the Rust verifier `src/common/verify.rs`, generated
by Aeneas (`Extracted/Funs.lean`). The theorem `verify_eq` proves the statement `VerifyRefines`
of `Refinement/Theorems.lean`, which declares the released theorem `verify_refines` from it: for
every public key `pk`, message `m`, context `ctx` and signature `sig`,

```lean
zpq_blake2_160.verify.verify pk m ctx sig =
  .ok (BonsaiSpec.Concrete.verify (ofSlice pk) (ofSlice ctx) (ofSlice m) (ofSlice sig))
```

The equation says that the Rust verifier returns the specification's verdict on every input, and
that it never panics, overflows or diverges.

This file has the lemmas for `src/common/verify.rs`: one layer of the hypertree loop, the loop, the
`debug_assert!` after it, `verify_sized` and `verify`. The lemmas for the functions they call are
in `Hash.lean`, `Wots.lean` and `Fors.lean`. The BLAKE2 calls of `src/blake2_core.rs` are the
definitions of `Extracted/FunsExternal.lean`, which are the functions of
`BonsaiSpec/Concrete/Blake2.lean`.
-/

namespace Refinement

open Aeneas Aeneas.Std Result ControlFlow
open Refinement.Bytes
open BonsaiSpec.Scheme
open zpq_blake2_160

/-! ## The specification's side

Lemmas about `BonsaiSpec.Scheme` only: reads at an offset, the layout of a layer, the three layers
of `verifySignature` as the recursive function `layersFrom`, and the length checks of `verify`. -/

/-- A bit of a suffix is the bit of the whole list at the shifted position. -/
theorem bit_drop (l : List U8) (k i : Nat) :
    bit (ofList (l.drop k)) i = bit (ofList l) (8 * k + i) := by
  simp only [bit, getD_ofList_drop]
  rw [show (8 * k + i) / 8 = k + i / 8 by omega, show (8 * k + i) % 8 = i % 8 by omega]

/-- Bits of a suffix are the bits of the whole list at the shifted position. -/
theorem bits_drop (l : List U8) (k start count : Nat) :
    bits (ofList (l.drop k)) start count = bits (ofList l) (8 * k + start) count := by
  induction count with
  | zero => simp
  | succ n ih => rw [bits_succ, bits_succ, ih, bit_drop, Nat.add_assoc]

/-- A word read in a suffix is the word of the whole list at the shifted offset. -/
theorem be32At_drop (l : List U8) (k j : Nat) :
    be32At (ofList (l.drop k)) j = be32At (ofList l) (k + j) := by
  simp only [be32At, bits_drop, Nat.mul_add]

/-- A FORS proof read in a suffix is the proof of the whole list at the shifted offset. -/
theorem ForsProof_read_drop (l : List U8) (k off : Nat) :
    ForsProof.read (ofList (l.drop k)) off = ForsProof.read (ofList l) (k + off) := by
  simp only [ForsProof.read, nodeAt_drop, Nat.add_assoc]

/-- `xmssRootFromSig` with BLAKE2: the one-time public key, then the path fold. -/
theorem xmssRootFromSig_eq (S : Node) (p : Position) (V : Node)
    (layer : XmssSig (height p.layer)) :
    Id.run (xmssRootFromSig Hashes.blake2 S p V layer) =
      match Id.run (otsPublicKeyFromSig Hashes.blake2 S p V layer.counter layer.chains) with
      | none => none
      | some leaf => some (Id.run (rootFromPath (treeParent Hashes.blake2 S p) 0 p.leaf.toNat leaf
          layer.path.toList)) := by
  simp only [xmssRootFromSig, Id.run_bind]
  generalize Id.run (otsPublicKeyFromSig Hashes.blake2 S p V layer.counter layer.chains) = o
  cases o <;> rfl

/-- A public key is 40 bytes. -/
theorem publicKeyBytes_val : publicKeyBytes = 40 := rfl

/-- A signature is 7,812 bytes. -/
theorem signatureBytes_val : signatureBytes = 7812 := rfl

/-- A FORS proof is 220 bytes. -/
theorem forsProofBytes_val : forsProofBytes = 220 := rfl

/-- The FORS proofs start at byte 20 of a signature. -/
theorem offsetFors_val : offsetFors = 20 := rfl

/-- The layout of one layer: the path follows the 1,064 bytes of the one-time signature, and the
layer ends inside the signature. -/
theorem layer_offsets (l : Fin 3) :
    offsetPath l = offsetOts l + 1064 ∧ offsetPath l + 20 * height l ≤ 7812 ∧ height l ≤ 16 := by
  fin_cases l <;> decide

/-- The offset in a signature of the fields of layer `l`, and the signature size for `l = 3`. -/
def layerOffset : Nat → Nat
  | 0 => 3980
  | 1 => 5204
  | 2 => 6428
  | _ => 7812

/-- `layerOffset` at a layer is the offset of its one-time signature, and at the next layer the
end of its path. -/
theorem layerOffset_eq (l : Fin 3) :
    layerOffset l.val = offsetOts l ∧ layerOffset (l.val + 1) = offsetPath l + 20 * height l := by
  fin_cases l <;> decide

/-- The last `k` layers of `verifySignature`: from the node `V` signed at layer `3 - k` and the
index `J` in that layer, whether the root of layer 2 is `root`. -/
def layersFrom (S root : Node) (data : Bytes) : (k : Nat) → UInt32 → Node → Bool
  | 0, _, V => V == root
  | k + 1, J, V =>
    let l : Fin 3 := ⟨2 - k, by omega⟩
    match Id.run (xmssRootFromSig Hashes.blake2 S (position l J) V (XmssSig.read data l)) with
    | none => false
    | some V' => layersFrom S root data k (position l J).tree V'

/-- The first of the remaining layers of `layersFrom`, for layer `l`. -/
theorem layersFrom_succ (S root : Node) (data : Bytes) (l : Fin 3) (J : UInt32) (V : Node) :
    layersFrom S root data (3 - l.val) J V =
      match Id.run (xmssRootFromSig Hashes.blake2 S (position l J) V (XmssSig.read data l)) with
      | none => false
      | some V' => layersFrom S root data (3 - (l.val + 1)) (position l J).tree V' := by
  fin_cases l <;> rfl

/-- `layersFrom` for three layers starts with layer 0. -/
theorem layersFrom_three (S root : Node) (data : Bytes) (J : UInt32) (V : Node) :
    layersFrom S root data 3 J V =
      match Id.run (xmssRootFromSig Hashes.blake2 S (position 0 J) V (XmssSig.read data 0)) with
      | none => false
      | some V' => layersFrom S root data 2 (position 0 J).tree V' := rfl

/-- `layersFrom` for two layers starts with layer 1. -/
theorem layersFrom_two (S root : Node) (data : Bytes) (J : UInt32) (V : Node) :
    layersFrom S root data 2 J V =
      match Id.run (xmssRootFromSig Hashes.blake2 S (position 1 J) V (XmssSig.read data 1)) with
      | none => false
      | some V' => layersFrom S root data 1 (position 1 J).tree V' := rfl

/-- `layersFrom` for one layer is layer 2 and the comparison with the root. -/
theorem layersFrom_one (S root : Node) (data : Bytes) (J : UInt32) (V : Node) :
    layersFrom S root data 1 J V =
      match Id.run (xmssRootFromSig Hashes.blake2 S (position 2 J) V (XmssSig.read data 2)) with
      | none => false
      | some V' => V' == root := rfl

/-- `verifySignature` on a decoded signature, with its three layers as `layersFrom`. -/
theorem verifySignature_eq (pk : PublicKey) (M data : Bytes) (sig : Signature)
    (h : Signature.decode data = some sig) :
    Id.run (verifySignature Hashes.blake2 pk M sig) =
      layersFrom pk.S pk.root data 3
        (positionJ (Id.run (messageDigest Hashes.blake2 (nodeAt data 0) pk M)))
        (Id.run (forsPublicKeyFromSig Hashes.blake2 pk.S
          (position 0 (positionJ (Id.run (messageDigest Hashes.blake2 (nodeAt data 0) pk M))))
          (forsIndices (Id.run (messageDigest Hashes.blake2 (nodeAt data 0) pk M)))
          (Vector.ofFn fun t : Fin 18 => ForsProof.read data (20 + 220 * t)))) := by
  unfold Signature.decode at h
  split at h
  · simp only [Option.some.injEq] at h
    subst h
    simp only [verifySignature, Id.run_bind, layersFrom_three, layersFrom_two, layersFrom_one,
      offsetR, offsetFors_val, forsProofBytes_val]
    split
    · rename_i V1 h1
      simp only [h1, Id.run_bind]
      split
      · rename_i V2 h2
        simp only [h2, Id.run_bind]
        split
        · rename_i V3 h3
          simp only [h3]
          rfl
        · rename_i h3
          split
          · rfl
          · rename_i V' hV
            exact absurd hV (h3 V')
      · rename_i h2
        split
        · rfl
        · rename_i V' hV
          exact absurd hV (h2 V')
    · rename_i h1
      split
      · rfl
      · rename_i V' hV
        exact absurd hV (h1 V')
  · simp at h

/-- A Rust public key decodes to `pkOf`. -/
theorem decode_pk (a : Std.Array U8 40#usize) :
    PublicKey.decode (ofArray a) = some (pkOf a) := by
  simp [PublicKey.decode, publicKeyBytes_val, pkOf, nodeBytes]

/-- A slice of other than 40 bytes does not decode to a public key. -/
theorem decode_pk_none (pk : Slice U8) (h : pk.length ≠ 40) :
    PublicKey.decode (ofSlice pk) = none := by
  simp [PublicKey.decode, publicKeyBytes_val, h]

/-- A slice of other than 7,812 bytes does not decode to a signature. -/
theorem decode_sig_none (sig : Slice U8) (h : sig.length ≠ 7812) :
    Signature.decode (ofSlice sig) = none := by
  simp [Signature.decode, signatureBytes_val, h]

/-- A context of at most 255 bytes gives the message with its context. -/
theorem messageWithContext_some (ctx M : Bytes) (h : ctx.size ≤ 255) :
    messageWithContext ctx M = some (#[0, ctx.size.toUInt8] ++ ctx ++ M) := by
  simp [messageWithContext, maxContextBytes, h]

/-- A context of more than 255 bytes has no message with its context. -/
theorem messageWithContext_none (ctx M : Bytes) (h : ¬ ctx.size ≤ 255) :
    messageWithContext ctx M = none := by
  simp [messageWithContext, maxContextBytes, h]

/-- The specification's `verify` on inputs that decode is `verifySignature` on the decoded
values. -/
theorem concrete_verify_eq (pk ctx M data : Bytes) (pkv : PublicKey) (M' : Bytes)
    (sg : Signature) (hpk : PublicKey.decode pk = some pkv)
    (hM : messageWithContext ctx M = some M') (hsg : Signature.decode data = some sg) :
    BonsaiSpec.Concrete.verify pk ctx M data =
      Id.run (verifySignature Hashes.blake2 pkv M' sg) := by
  simp only [BonsaiSpec.Concrete.verify, BonsaiSpec.Scheme.verify, hpk, hM, hsg, Id.run]

/-- The specification's `verify` rejects a public key or a signature of the wrong length, and a
context of more than 255 bytes. -/
theorem verify_false (pk ctx m sig : Slice U8)
    (h : pk.length ≠ 40 ∨ ¬ ctx.length ≤ 255 ∨ sig.length ≠ 7812) :
    BonsaiSpec.Concrete.verify (ofSlice pk) (ofSlice ctx) (ofSlice m) (ofSlice sig) = false := by
  unfold BonsaiSpec.Concrete.verify BonsaiSpec.Scheme.verify
  rcases h with h | h | h
  · rw [decode_pk_none pk h]; rfl
  · rw [messageWithContext_none _ _ (by simpa using h)]
    cases PublicKey.decode (ofSlice pk) <;> rfl
  · rw [decode_sig_none sig h]
    cases PublicKey.decode (ofSlice pk) <;>
      cases messageWithContext (ofSlice ctx) (ofSlice m) <;> rfl

/-! ## One layer -/

/-- The closure that `verify_sized` passes to `fold_path` computes the addresses of tree
nodes. -/
theorem tree_closure_spec (key : hash.Position) (p : Position) (hk : PosRel key p)
    (h i : U32) :
    verify.verify_sized.closure.Insts.CoreOpsFunctionFnPairU32U32ArrayU822.call key
      (h, i) ⦃ a => ofArray a = (p.treeNode h.val i.val).encode ⦄ := by
  unfold verify.verify_sized.closure.Insts.CoreOpsFunctionFnPairU32U32ArrayU822.call
  step*

/-- The heights of the three layers, as `HEIGHTS.into_iter()` returns them. -/
def heightsList : List Usize := [8#usize, 8#usize, 16#usize]

/-- The heights left at layer `l`: the height of the layer, then the heights of the layers
above it. -/
theorem heightsList_drop (l : Fin 3) :
    ∃ h, heightsList.drop l.val = h :: heightsList.drop (l.val + 1) ∧ h.val = height l := by
  fin_cases l <;> simp [heightsList]

/-- `next` of the iterator `HEIGHTS.into_iter().enumerate()`: the next height comes with its
index, and the iterator ends after the last height. -/
theorem heights_next_spec
    (iter : core.iter.adapters.enumerate.Enumerate (core.array.iter.IntoIter Usize 3#usize))
    (hc : iter.count.val ≤ 3) :
    core.iter.adapters.enumerate.IteratorEnumerate.next
      (core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator Usize 3#usize) iter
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

/-- One iteration of the layer loop of `verify_sized` at layer `l`, with the reader at the fields
of layer `l`: it equals `xmssRootFromSig` on these fields. On acceptance the next state holds
the root, the tree number and the reader after the path. -/
theorem layer_body_spec (root : Slice U8) (hashes : hash.Hashes) (S : Node)
    (hS : HashesRel hashes S) (sig : Slice U8) (hlen : sig.length = 7812) (l : Fin 3)
    (iter : core.iter.adapters.enumerate.Enumerate (core.array.iter.IntoIter Usize 3#usize))
    (hcount : iter.count.val = l.val) (hrest : iter.iter.rest = heightsList.drop l.val)
    (signature : hash.Reader) (hsig : signature.val = sig.val.drop (offsetOts l))
    (signed : Std.Array U8 20#usize) (index : U32) :
    verify.verify_sized_loop.body root hashes iter signature signed index ⦃ r =>
      match Id.run (xmssRootFromSig Hashes.blake2 S (position l (u32 index)) (node signed)
        (XmssSig.read (ofSlice sig) l)) with
      | none => r = done false
      | some V => ∃ iter1 signature2 signed1 index1,
          r = cont (iter1, signature2, signed1, index1) ∧
          iter1.count.val = l.val + 1 ∧ iter1.iter.rest = heightsList.drop (l.val + 1) ∧
          signature2.val = sig.val.drop (offsetPath l + 20 * height l) ∧ node signed1 = V ∧
          u32 index1 = (position l (u32 index)).tree ⦄ := by
  obtain ⟨hoff1, hoff2, hh⟩ := layer_offsets l
  obtain ⟨h, hdrop, hheight⟩ := heightsList_drop l
  obtain ⟨lv, hl⟩ := l
  simp only at hcount hdrop hheight hoff1 hoff2 hh
  subst hcount
  unfold verify.verify_sized_loop.body
  step with heights_next_spec
  rw [hrest, hdrop] at o_post
  obtain ⟨rfl, hcnt, hrest1⟩ := o_post
  have hslen : signature.length = 7812 - offsetOts ⟨iter.count.val, hl⟩ := by
    simp [Slice.length, hsig]; scalar_tac
  simp only
  step as ⟨key, key_post⟩
  step
  · rw [hslen]; omega
  · have hx := xmssRootFromSig_eq S (position ⟨iter.count.val, hl⟩ (u32 index)) (node signed)
      (XmssSig.read (ofSlice sig) ⟨iter.count.val, hl⟩)
    rw [hx]
    have hc : be32At (ofSlice signature) 0 =
        (XmssSig.read (ofSlice sig) ⟨iter.count.val, hl⟩).counter := by
      rw [show ofSlice signature = ofList signature.val from rfl, hsig, be32At_drop]
      rfl
    have hv : (Vector.ofFn fun i : Fin 53 => nodeAt (ofSlice signature) (4 + 20 * i)) =
        (XmssSig.read (ofSlice sig) ⟨iter.count.val, hl⟩).chains := by
      rw [show ofSlice signature = ofList signature.val from rfl, hsig]
      simp only [nodeAt_drop, XmssSig.read, Nat.add_assoc]
      rfl
    rw [hc, hv] at o1_post
    cases o1 with
    | none =>
      simp only [Option.map_none] at o1_post
      simp [← o1_post]
    | some leaf =>
      simp only [Option.map_some] at o1_post
      simp only [← o1_post]
      have hs1 := o1_post1 rfl
      have hN : params.N = 20#usize := by simp [global_simps]
      have hs1len : signature1.length = 7812 - offsetOts ⟨iter.count.val, hl⟩ - 1064 := by
        simp [Slice.length, hs1, hsig]; scalar_tac
      simp only [hN]
      step*
      · rw [hs1len, i_post, hheight]; scalar_tac
      · have hplen : path.length = 20 * BonsaiSpec.Scheme.height ⟨iter.count.val, hl⟩ := by
          simp [Slice.length, path_post, hs1, hsig, i_post, hheight]; scalar_tac
        step with fold_path_spec
          verify.verify_sized.closure.Insts.CoreOpsFunctionFnPairU32U32ArrayU822
          hashes S hS key (fun h i => (position ⟨iter.count.val, hl⟩ (u32 index)).treeNode h i)
          (tree_closure_spec key _ key_post) leaf key.leaf path _ hplen (by omega)
        have hleaf : key.leaf.val =
            (position ⟨iter.count.val, hl⟩ (u32 index)).leaf.toNat := by
          rw [← key_post.leaf]; rfl
        have hpath : (List.ofFn fun j : Fin (BonsaiSpec.Scheme.height ⟨iter.count.val, hl⟩) =>
            nodeAt (ofSlice path) (20 * j)) =
            (XmssSig.read (ofSlice sig) ⟨iter.count.val, hl⟩).path.toList := by
          simp only [XmssSig.read, Vector.toList_ofFn, nodeBytes]
          refine congrArg List.ofFn (funext fun j => ?_)
          have := j.isLt
          rw [show ofSlice path = ofList path.val from rfl, path_post,
            nodeAt_take _ _ _ (by rw [i_post, hheight]; omega), hs1, nodeAt_drop, hsig,
            nodeAt_drop, hoff1]
          congr 1; omega
        refine ⟨iter1, signature2, signed1, key.tree, rfl, hcnt, hrest1, ?_, ?_,
          key_post.tree⟩
        · rw [path_post1, hs1, hsig, i_post, hheight, List.drop_drop, List.drop_drop, hoff1]
          congr 1; omega
        · rw [signed1_post, hleaf, hpath]
          rfl

/-! ## The layer loop -/

/-- Two Rust nodes are equal as specification nodes exactly when their bytes are equal. -/
theorem node_beq (a b : Std.Array U8 20#usize) : (node a == node b) = decide (a.val = b.val) := by
  by_cases hab : a = b
  · subst hab; simp
  · have h1 : node a ≠ node b := fun h => hab (node_injective h)
    have h2 : a.val ≠ b.val := fun h => hab (by rwa [Std.Array.eq_iff])
    simp [h1, h2]

abbrev LayerIter := core.iter.adapters.enumerate.Enumerate (core.array.iter.IntoIter Usize 3#usize)
abbrev LayerState := LayerIter × hash.Reader × Std.Array U8 20#usize × U32

/-- The layer loop of `verify_sized`, from layer `iter.count`: it equals the remaining layers
of `verifySignature`. The `debug_assert!` holds because the reader is empty after layer 2. The
slice `root` holds the bytes of the node `rootA`. Both extractions use this proof. They need
only agree on a single step at each reachable reader and iterator position. -/
theorem verify_sized_loop_spec (root : Slice U8) (rootA : Std.Array U8 20#usize)
    (hroot : root.val = rootA.val) (hashes : hash.Hashes) (S : Node)
    (hS : HashesRel hashes S) (sig : Slice U8) (hlen : sig.length = 7812)
    (iter : core.iter.adapters.enumerate.Enumerate (core.array.iter.IntoIter Usize 3#usize))
    (hcount : iter.count.val ≤ 3) (hrest : iter.iter.rest = heightsList.drop iter.count.val)
    (signature : hash.Reader)
    (hsig : signature.val = sig.val.drop (layerOffset iter.count.val))
    (signed : Std.Array U8 20#usize) (index : U32)
    (body : LayerState → Result (ControlFlow LayerState Bool))
    (step_eq : ∀ (it : LayerIter) (r : hash.Reader) v i, it.count.val ≤ 3 →
      it.iter.rest = heightsList.drop it.count.val →
      r.val = sig.val.drop (layerOffset it.count.val) →
      body (it, r, v, i) = verify.verify_sized_loop.body root hashes it r v i) :
    loop body (iter, signature, signed, index) ⦃ r =>
      r = layersFrom S (node rootA) (ofSlice sig) (3 - iter.count.val) (u32 index)
        (node signed) ⦄ := by
  apply loop.spec_decr_nat
    (measure := fun (q : LayerState) =>
      3 - q.1.count.val)
    (inv := fun (q : LayerState) =>
      q.1.count.val ≤ 3 ∧ q.1.iter.rest = heightsList.drop q.1.count.val ∧
      q.2.1.val = sig.val.drop (layerOffset q.1.count.val) ∧
      layersFrom S (node rootA) (ofSlice sig) (3 - q.1.count.val) (u32 q.2.2.2)
          (node q.2.2.1) =
        layersFrom S (node rootA) (ofSlice sig) (3 - iter.count.val) (u32 index) (node signed))
  · rintro ⟨iter, signature, signed, index⟩ ⟨hcount, hrest, hsig, heq⟩
    simp only at hcount hrest hsig heq ⊢
    rw [step_eq iter signature signed index hcount hrest hsig]
    by_cases hlt : iter.count.val < 3
    · obtain ⟨ho1, ho2⟩ := layerOffset_eq ⟨iter.count.val, hlt⟩
      simp only at ho1 ho2
      rw [layersFrom_succ S (node rootA) (ofSlice sig) ⟨iter.count.val, hlt⟩] at heq
      apply WP.spec_mono (layer_body_spec root hashes S hS sig hlen ⟨iter.count.val, hlt⟩ iter
        rfl hrest signature (by rw [hsig, ho1]) signed index)
      intro r hr
      generalize Id.run (xmssRootFromSig Hashes.blake2 S
        (position ⟨iter.count.val, hlt⟩ (u32 index)) (node signed)
        (XmssSig.read (ofSlice sig) ⟨iter.count.val, hlt⟩)) = X at hr heq
      cases X with
      | none =>
        simp only at hr heq
        subst hr
        simp only
        exact heq
      | some V =>
        simp only at hr heq
        obtain ⟨iter1, signature2, signed1, index1, rfl, h1, h2, h3, h4, h5⟩ := hr
        simp only
        refine ⟨⟨by omega, by rw [h2, h1], by rw [h3, h1, ho2], ?_⟩, by omega⟩
        rw [h1, h4, h5]
        exact heq
    · have h3 : iter.count.val = 3 := by omega
      unfold verify.verify_sized_loop.body
      step with heights_next_spec
      rw [hrest, h3] at o_post
      simp only [heightsList, List.drop_succ_cons, List.drop_nil] at o_post
      subst o_post
      have hempty : signature.length = 0 := by
        simp [Slice.length, hsig, h3, layerOffset]; scalar_tac
      simp only [array_eq_slice_spec]
      step*
      rw [← heq, h3, hroot, ← node_beq]
      rfl
  · exact ⟨hcount, hrest, hsig, rfl⟩

/-! ## `verify_sized` and `verify` -/

/-- `Hashes::new` holds the public seed and the two BLAKE2 states after the seed block. -/
@[step]
theorem Hashes.new_spec (pk_seed : Std.Array U8 20#usize) :
    hash.Hashes.new pk_seed ⦃ r => HashesRel r (node pk_seed) ⦄ := by
  unfold hash.Hashes.new
  have hN : params.N = 20#usize := by simp [global_simps]
  simp only [hN]
  step*
  have h64 : s5.len = 64#usize := by scalar_tac
  simp only [core.array.TryFromSharedArraySlice.try_from, h64, ↓reduceDIte, bind_ok,
    core.result.Result.unwrap]
  step*
  have hz : ∀ n, ofList (List.replicate n 0#u8) = zeros n := by
    intro n; simp [ofList, zeros, byte]
  have hblock : (index_mut_back s2).val = pk_seed.val ++ List.replicate 108 0#u8 := by
    have hl : pk_seed.val.length = 20 := by simp
    simp [s_post2, s2_post, s1_post, List.setSlice!, hl]
  have h64 : s5.val = pk_seed.val ++ List.replicate 44 0#u8 := by
    have hl : pk_seed.val.length = 20 := by simp
    simp [s5_post, hblock, List.slice, List.take_append, hl]
  refine ⟨rfl, ?_, ?_, long1_post.keyLen, ?_, ?_, long1_post.buffer, long1_post.finalized⟩
  · rw [short1_post, short_post, s3_post]
    rfl
  · rw [short1_post1, short_post1]
    simp only [ofArray, Std.Array.from_val]
    rw [h64, ofList_append, hz, Array.empty_append]
    rfl
  · rw [long1_post.person, s4_post]
    rfl
  · rw [long1_post.input]
    simp only [ofArray]
    rw [hblock, ofList_append, hz, Array.empty_append]
    rfl

/-- `HEIGHTS.into_iter()` holds the three heights. -/
@[step]
theorem heights_into_iter_spec :
    Array.Insts.CoreIterTraitsCollectIntoIteratorTIntoIter.into_iter params.HEIGHTS
      ⦃ r => r.rest = heightsList ⦄ := by
  simp [Array.Insts.CoreIterTraitsCollectIntoIteratorTIntoIter.into_iter, global_simps,
    heightsList]

/-- `verify_sized` equals `verifySignature` on the decoded public key, the bytes of the message
with its context and the decoded signature. -/
theorem verify_sized_spec (public_key : Std.Array U8 40#usize) (mwc : hash.MessageWithContext)
    (signature : Std.Array U8 7812#usize) (sg : Signature)
    (hsg : Signature.decode (ofArray signature) = some sg) :
    verify.verify_sized public_key mwc signature ⦃ r =>
      r = Id.run (verifySignature Hashes.blake2 (pkOf public_key) (mwcBytes mwc) sg) ⦄ := by
  unfold verify.verify_sized
  have hN : params.N = 20#usize := by simp [global_simps]
  simp only [hN]
  step as ⟨pk_seed, pk_seed_post, pk_seed_len⟩
  step as ⟨root, root_post, root_len⟩
  have hlen20 : pk_seed.len = 20#usize := by scalar_tac
  simp only [core.array.TryFromSharedArraySlice.try_from, hlen20, ↓reduceDIte, bind_ok,
    core.result.Result.expect]
  step as ⟨hashes, hashes_post⟩
  step as ⟨s, s_post⟩
  step as ⟨a1, signature1, a1_post, signature1_post⟩
  step as ⟨digest, digest_leaves, digest_grind, digest_index⟩
  have hg : (digest.grind != 0#u32) = false := by simp [digest_grind]
  simp only [hg, Bool.false_eq_true, ↓reduceIte]
  step with fors_public_key_from_signature_spec hashes _ hashes_post digest _ digest_leaves
    (fun t => bits_lt _ _ 10) as ⟨signed, signature2, signed_post, signature2_post⟩
  · simp [Slice.length, signature1_post, s_post]
  step as ⟨ii, ii_post⟩
  step as ⟨iter, iter_iter, iter_count⟩
  have hsl : pk_seed.val.length = (20#usize).val := by scalar_tac
  have hrl : root.val.length = (20#usize).val := by simp [root_post]
  have hS : node (Std.Array.from pk_seed.val hsl) = (pkOf public_key).S :=
    node_eq_nodeAt _ public_key.val 0 (by simp [pk_seed_post, List.slice])
  have hroot : node (Std.Array.from root.val hrl) = (pkOf public_key).root :=
    node_eq_nodeAt _ public_key.val 20 (by simp [root_post])
  have hR : node a1 = nodeAt (ofArray signature) 0 :=
    node_eq_nodeAt a1 signature.val 0 (by simp [a1_post, s_post])
  rw [hS] at hashes_post signed_post
  apply WP.spec_mono (verify_sized_loop_spec root (Std.Array.from root.val hrl) (by simp) hashes
    _ hashes_post signature.to_slice (by simp) iter (by simp [iter_count])
    (by simp [iter_iter, ii_post, iter_count]) signature2 ?_ signed digest.index
    (fun q => verify.verify_sized_loop.body root hashes q.1 q.2.1 q.2.2.1 q.2.2.2) (by intros; rfl))
  · intro r hr
    have hproofs : (Vector.ofFn fun t : Fin 18 => ForsProof.read (ofSlice signature1)
        (220 * t)) = Vector.ofFn fun t : Fin 18 => ForsProof.read (ofArray signature)
        (20 + 220 * t) := by
      rw [show ofSlice signature1 = ofList signature1.val from rfl, signature1_post, s_post]
      simp only [Std.Array.val_to_slice, ForsProof_read_drop]
      rfl
    rw [verifySignature_eq _ _ _ _ hsg, hr, signed_post, hproofs, hroot, ← hR, ← digest_index,
      ofSlice_to_slice, iter_count]
    rfl
  · rw [signature2_post, signature1_post, s_post, List.drop_drop]
    simp [layerOffset, iter_count]

/-- The bytes of the message with its context that `MessageWithContext::new` builds, for a
context of at most 255 bytes. -/
theorem mwcBytes_new (context message : Slice U8) :
    mwcBytes
        { header := Std.Array.make 2#usize [ 0#u8, UScalar.cast .U8 (Slice.len context) ]
          context
          message } =
      #[0, (ofSlice context).size.toUInt8] ++ ofSlice context ++ ofSlice message := by
  have h : byte (UScalar.cast .U8 (Slice.len context)) = (ofSlice context).size.toUInt8 := by
    rw [layer_byte]; simp
  simp [mwcBytes, ofArray, ofList, h]
  rfl

/-- The Rust verifier equals the specification's verifier on every input: the statement
`VerifyRefines` of `Refinement/Theorems.lean`, written out. -/
theorem verify_eq : ∀ pk m ctx sig : Slice U8,
    zpq_blake2_160.verify.verify pk m ctx sig =
      Result.ok
        (BonsaiSpec.Concrete.verify (ofSlice pk) (ofSlice ctx) (ofSlice m) (ofSlice sig)) := by
  intro pk m ctx sig
  unfold verify.verify core.array.TryFromSharedArraySlice.try_from
  simp only [MessageWithContext.new_eq]
  by_cases hpk : pk.len = 40#usize
  · by_cases hctx : ctx.length ≤ 255
    · by_cases hsig : sig.len = 7812#usize
      · simp only [hpk, hctx, hsig, ↓reduceDIte, ↓reduceIte, bind_ok]
        obtain ⟨sg, hsg⟩ : ∃ sg, Signature.decode (ofSlice sig) = some sg := by
          have : sig.length = 7812 := by scalar_tac
          simp [Signature.decode, signatureBytes_val, this]
        rw [eq_ok_of_spec (verify_sized_spec _ _ _ sg (by simpa [ofArray, ofSlice] using hsg))]
        have h40 : pk.val.length = (40#usize).val := by scalar_tac
        have hpkd : PublicKey.decode (ofSlice pk) = some (pkOf (Std.Array.from pk.val h40)) := by
          have e : ofArray (Std.Array.from pk.val h40) = ofSlice pk := by
            simp [ofArray, ofSlice]
          rw [← e]
          exact decode_pk _
        rw [concrete_verify_eq (ofSlice pk) (ofSlice ctx) (ofSlice m) (ofSlice sig) _ _ sg hpkd
          (messageWithContext_some _ _ (by simpa using hctx)) hsg, mwcBytes_new]
      · simp only [hpk, hctx, hsig, ↓reduceDIte, ↓reduceIte, bind_ok]
        rw [verify_false pk ctx m sig (Or.inr (Or.inr fun h => hsig (by scalar_tac)))]
    · by_cases hsig : sig.len = 7812#usize <;>
        simp only [hpk, hctx, hsig, ↓reduceDIte, ↓reduceIte, bind_ok] <;>
        rw [verify_false pk ctx m sig (Or.inr (Or.inl hctx))]
  · by_cases hctx : ctx.length ≤ 255 <;> by_cases hsig : sig.len = 7812#usize <;>
      simp only [hpk, hctx, hsig, ↓reduceDIte, ↓reduceIte, bind_ok] <;>
      rw [verify_false pk ctx m sig (Or.inl fun h => hpk (by scalar_tac))]

end Refinement
