import Refinement.Sign

/-!
# Refinement of key generation

`SigningKey::build` in `src/sign.rs` derives SK.seed and SK.prf from the 40-byte secret, wipes the
secret, and builds the top tree, whose root ends the public key.

- `parameter_block_spec`: the hand-written `PARAMETER_BLOCK` is the parameter block P of the
  specification.
- `derive_secrets_spec`: `derive_secrets` hashes P with unkeyed BLAKE2b-512, and derives SK.seed
  and SK.prf with keyed BLAKE2b-512 under the secret, as `deriveSeeds` of the specification does.
- `build_spec`, `key_gen_eq`: `build` returns the key of `BonsaiSpec.Concrete.keyGen`, satisfies
  `KeyBuilt` of `Refinement/Theorems.lean`, and leaves 40 zero bytes in the secret.
-/

namespace Refinement

open Aeneas Aeneas.Std Result ControlFlow
open Refinement.Bytes
open BonsaiSpec.Scheme BonsaiProof.Scheme BonsaiProof.Scheme.SpecLemmas BonsaiProof.Generic
open zpq_blake2_160

/-! ## The seeds -/

set_option maxRecDepth 100000 in
/-- The hand-written `PARAMETER_BLOCK` is the parameter block P of the specification. -/
theorem parameter_block_spec :
    params.PARAMETER_BLOCK ⦃ a => ofArray a = parameterBlock ⦄ := by
  simp only [params.PARAMETER_BLOCK, WP.spec_ok]
  decide

/-- The seed derivation of the specification with BLAKE2: both seeds are the first 20 bytes of
BLAKE2b-512 keyed with `K`, of the mode byte, the role byte and BLAKE2b-512 of P. -/
theorem deriveSeeds_run (K : MasterKey) (mode : Mode) :
    Id.run (deriveSeeds Hashes.blake2 K mode) =
      (first20 (BonsaiSpec.Concrete.Blake2.blake2b 64 K.bytes.toArray (Array.replicate 16 0)
        (#[mode.byte, 0] ++ (BonsaiSpec.Concrete.Blake2.blake2b 64 #[] (Array.replicate 16 0)
          parameterBlock).toArray)),
       first20 (BonsaiSpec.Concrete.Blake2.blake2b 64 K.bytes.toArray (Array.replicate 16 0)
        (#[mode.byte, 1] ++ (BonsaiSpec.Concrete.Blake2.blake2b 64 #[] (Array.replicate 16 0)
          parameterBlock).toArray))) := rfl

/-- The mode byte of the model is the mode byte of the specification. -/
theorem mode_byte (mode : sign.KeyMode) :
    byte (UScalar.cast UScalarTy.U8 (read_discriminant mode)) = (modeOf mode).byte := by
  cases mode <;> rfl

/-- The closure `derive` of `derive_secrets`, for the role byte `role`, returns the first 20 bytes
of BLAKE2b-512 keyed with the secret, of the mode byte, the role byte and the 64 bytes
`parameters`. -/
theorem derive_closure_spec (secret : Std.Array U8 40#usize) (mode : sign.KeyMode)
    (parameters : Std.Array U8 64#usize) (role : U8) :
    sign.derive_secrets.closure.Insts.CoreOpsFunctionFnTupleU8ZeroizingArrayU820.call
      (secret, mode, parameters) role ⦃ r =>
      node r = first20 (BonsaiSpec.Concrete.Blake2.blake2b 64 (ofArray secret) #[]
        (#[(modeOf mode).byte, byte role] ++ ofArray parameters)) ⦄ := by
  unfold sign.derive_secrets.closure.Insts.CoreOpsFunctionFnTupleU8ZeroizingArrayU820.call
  simp only [array_index_full, bind_ok, lift]
  have hmac : ∀ pre : Std.Array U8 2#usize,
      backend.KeyedBlake2b.new secret.to_slice pre.to_slice ⦃ r =>
        r = keyedState (ofArray secret) #[] (ofArray pre) ⦄ := by
    intro pre
    unfold backend.KeyedBlake2b.new
    simp only [lift, bind_ok]
    rw [KeyedBlake2b.personalized_eq _ _ _ (by simp) (by simp) (by simp), ofSlice_to_slice,
      ofSlice_to_slice]
    simp [ofArray, ofList, Std.Array.empty]
  step with hmac as ⟨mac, mac_post⟩
  subst mac_post
  simp only [KeyedBlake2b.update_eq, bind_ok, zeroizing_new, zeroizing_deref_mut, zeroizing_deref]
  step with KeyedBlake2b.finalize_into_spec as ⟨mac2, tag1, tag1_post⟩
  · simp
  · simp
  subst tag1_post
  have hpre : ofArray (Std.Array.make 2#usize
      [UScalar.cast UScalarTy.U8 (read_discriminant mode), role] (by simp)) =
      #[(modeOf mode).byte, byte role] := by
    rw [← mode_byte]
    rfl
  rw [hpre, ofSlice_to_slice]
  simp only [Array.to_slice_mut]
  step as ⟨s4, s4_post, s4_len⟩
  · simp [global_simps]
  have hN : params.N.val = 20 := by simp [global_simps]
  step as ⟨s5, s5_post⟩
  apply node_first20
  rw [Std.Array.from_slice_val _ _ (by simp [s5_post, s4_len, hN]), s5_post, s4_post, hN]
  simp [List.slice]

/-- `derive_secrets` returns SK.seed and SK.prf of the specification. -/
theorem derive_secrets_spec (secret : Std.Array U8 40#usize) (mode : sign.KeyMode) :
    sign.derive_secrets secret mode ⦃ seed prf =>
      (node seed, node prf) =
        Id.run (deriveSeeds Hashes.blake2 (secretOf secret) (modeOf mode)) ⦄ := by
  unfold sign.derive_secrets
  simp only [lift, bind_ok]
  step with Blake2b.new_spec as ⟨h0, h0_post⟩
  step with parameter_block_spec as ⟨pb, pb_post⟩
  step with Blake2b.update_spec as ⟨h1, h1_post⟩
  have hpb : 0 < (#[] ++ ofSlice pb.to_slice : Bytes).size := by
    simp [ofSlice_to_slice]
  step with Blake2b.finalize_into_spec h1 _ _ _ h1_post hpb as ⟨h2, params1, params1_post⟩
  step with derive_closure_spec as ⟨seed, seed_post⟩
  step with derive_closure_spec as ⟨prf, prf_post⟩
  have hempty : ofSlice (Std.Array.empty U8).to_slice = #[] := by
    simp [ofSlice_to_slice, ofArray, ofList, Std.Array.empty]
  have hp : ofArray params1 = (BonsaiSpec.Concrete.Blake2.blake2b 64 #[] (Array.replicate 16 0)
      parameterBlock).toArray := by
    rw [params1_post, hempty, ofSlice_to_slice, pb_post, blake2b_empty_person]
    simp [noPersonalization]
  rw [deriveSeeds_run, seed_post, prf_post, hp, blake2b_empty_person, blake2b_empty_person]
  have hb0 : byte 0#u8 = 0 := rfl
  have hb1 : byte 1#u8 = 1 := rfl
  simp [noPersonalization, secretOf, hb0, hb1]

/-! ## The key -/

/-- `boxed` returns a copy of the seed. -/
theorem boxed_spec (secret : Std.Array U8 20#usize) : sign.boxed secret ⦃ r => r = secret ⦄ := by
  unfold sign.boxed
  step*
  rw [to_slice_mut_back_post, s2_post, s1_post]
  rw [Std.Array.eq_iff]
  simp [Std.Array.from_slice]

/-- The key of the specification with BLAKE2: the seeds of `deriveSeeds`, and the root of the top
tree. -/
theorem keyGen_eq (K : MasterKey) (S : Node) (mode : Mode) :
    BonsaiSpec.Concrete.keyGen K S mode =
      { mode := mode, S := S
        skSeed := (Id.run (deriveSeeds Hashes.blake2 K mode)).1
        skPrf := (Id.run (deriveSeeds Hashes.blake2 K mode)).2
        root := Id.run (xmssRoot Hashes.blake2
          { mode := mode, S := S
            skSeed := (Id.run (deriveSeeds Hashes.blake2 K mode)).1
            skPrf := (Id.run (deriveSeeds Hashes.blake2 K mode)).2 } 2 0) } := rfl

/-- `SigningKey::build` returns the key of the specification, and leaves the secret wiped. The
field `top` of the key holds the levels that `SigningKey::tree` returns for the top tree. -/
theorem build_spec {T1 T2 : Type} (workersInst : core.ops.function.FnOnce T1 Unit Usize)
    (startInst : core.ops.function.FnOnce T2 Unit trace.NoClock)
    (mode : sign.KeyMode) (secret : Std.Array U8 40#usize) (pk_seed : Std.Array U8 20#usize)
    (workers : T1) (start : T2) (w : Usize) (clock : trace.NoClock)
    (hw : workersInst.call_once workers () = ok w)
    (hs : startInst.call_once start () = ok clock) :
    sign.SigningKey.build workersInst startInst mode secret pk_seed workers start ⦃ r =>
      r.2 = Std.Array.repeat 40#usize 0#u8 ∧
      hash.Hashes.new r.1.1.hashes.pk_seed = ok r.1.1.hashes ∧
      nodeAt (ofArray r.1.1.public_key) 0 = node r.1.1.hashes.pk_seed ∧
      (∃ (workers : Usize) (stopwatch : trace.NoClock) (timings : trace.TreeTrace)
          (stopwatch' : trace.NoClock),
        sign.SigningKey.tree
            { r.1.1 with top := alloc.vec.Vec.new (alloc.vec.Vec (Std.Array U8 20#usize)) }
            { layer := 2#usize, tree := 0#u32, leaf := 0#u32 } workers stopwatch =
          ok ((r.1.1.top, timings), stopwatch')) ∧
      secretKeyOf r.1.1 =
        BonsaiSpec.Concrete.keyGen (secretOf secret) (node pk_seed) (modeOf mode) ∧
      ofArray r.1.1.public_key =
        (BonsaiSpec.Concrete.keyGen (secretOf secret) (node pk_seed)
          (modeOf mode)).publicKey.encode ⦄ := by
  unfold sign.SigningKey.build
  simp only [hw, hs, bind_ok, core.mem.drop, stopwatch_lap, zeroizing_deref, top_layer]
  step with derive_secrets_spec secret mode as ⟨seed, prf, hseeds⟩
  obtain ⟨h, h_new, h_post⟩ := exists_ok_of_spec (Hashes.new_spec pk_seed)
  simp only [h_new, bind_ok]
  step with boxed_spec seed as ⟨a1, a1_post⟩
  step with boxed_spec prf as ⟨a3, a3_post⟩
  step with Position.new_spec 2#usize 0#u32 (by decide) as ⟨top, top_post⟩
  step as ⟨s, index_mut_back, s_post, s_len, back_post⟩
  · simp [global_simps]
  have hN : params.N.val = 20 := by simp [global_simps]
  simp only [lift, bind_ok, sign.KeyMode.Insts.CoreCmpPartialEqKeyMode.eq]
  step as ⟨s2, s2_post⟩
  generalize decide (read_discriminant mode = read_discriminant sign.KeyMode.Custody) = b
  have hif : (if b = true then (ok (index_mut_back s2, w) : Result (Std.Array U8 40#usize × Usize))
      else ok (index_mut_back s2, 1#usize)) =
      ok (index_mut_back s2, if b = true then w else 1#usize) := by
    cases b <;> rfl
  rw [hif]
  simp only [bind_ok]
  generalize ha5 : index_mut_back s2 = a5
  have ha5v : a5.val = pk_seed.val ++ List.replicate 20 0#u8 := by
    rw [← ha5, back_post, s2_post]
    simp [List.setSlice!]
  have hpk : ofList (a5.val.take 20) = (node pk_seed).toArray := by
    rw [ha5v]
    simp [node, ofArray]
  have htop3 : top.layer.val < 3 := by rw [top_post.layer]; decide
  have hrel : KeyRel
      { mode := mode, sk_seed := a1, sk_prf := a3, public_key := a5, hashes := h,
        top := alloc.vec.Vec.new (alloc.vec.Vec (Std.Array U8 20#usize)) }
      { mode := modeOf mode, S := node pk_seed, skSeed := node seed, skPrf := node prf } :=
    ⟨h_post, by rw [a1_post], by rw [a3_post], rfl⟩
  step with tree_spec _ _ hrel hpk top htop3 as ⟨levels, top1, hTL⟩
  have hTL0 := hTL
  obtain ⟨hlen, ⟨x, hx, hxn⟩, hlow⟩ := hTL
  have hlayer : (positionOf top htop3).layer = 2 := Fin.ext top_post.layer
  have htree : (positionOf top htop3).tree = 0 := top_post.tree
  rw [hlayer] at hlen hx hxn hlow
  rw [htree] at hxn
  step as ⟨s3, index_mut_back1, s3_post, s3_len, back1_post⟩
  step with root_spec levels 16 x hlen hx as ⟨a6, a6_post⟩
  step as ⟨s5, s5_post⟩
  have hpkv : (index_mut_back1 s5).val = pk_seed.val ++ x.val := by
    rw [back1_post, s5_post, a6_post, ha5v, hN]
    simp [List.setSlice!]
  have hsd : Id.run (deriveSeeds Hashes.blake2 (secretOf secret) (modeOf mode)) =
      (node seed, node prf) := hseeds.symm
  have hroot : nodeAt (ofArray (index_mut_back1 s5)) 20 = node x :=
    (node_eq_nodeAt x _ 20 (by rw [hpkv]; simp)).symm
  have hseed0 : nodeAt (ofArray (index_mut_back1 s5)) 0 = node pk_seed :=
    (node_eq_nodeAt pk_seed _ 0 (by rw [hpkv]; simp)).symm
  have hpos : positionOf top htop3 =
      positionOf { layer := 2#usize, tree := 0#u32, leaf := 0#u32 } (by decide) := by
    have h1 : u32 top.tree = u32 0#u32 := top_post.tree
    have h2 : u32 top.leaf = u32 0#u32 := top_post.leaf
    simp only [positionOf, h1, h2]
    congr 1
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have hp : h.pk_seed = pk_seed := node_injective h_post.pk_seed
    rw [hp]
    exact h_new
  · rw [hseed0, h_post.pk_seed]
  · obtain ⟨r, hr, hTL'⟩ := exists_ok_of_spec (tree_spec
      { mode := mode, sk_seed := a1, sk_prf := a3, public_key := index_mut_back1 s5, hashes := h,
        top := alloc.vec.Vec.new (alloc.vec.Vec (Std.Array U8 20#usize)) }
      { mode := modeOf mode, S := node pk_seed, skSeed := node seed, skPrf := node prf }
      ⟨h_post, by rw [a1_post], by rw [a3_post], rfl⟩
      (by rw [hpkv]; simp [node, ofArray])
      { layer := 2#usize, tree := 0#u32, leaf := 0#u32 } (by decide)
      (if b = true then w else 1#usize) ())
    obtain ⟨⟨levels', tim⟩, sw'⟩ := r
    have hl : levels' = levels := by
      rw [alloc.vec.Vec.eq_iff]
      exact treeLevels_unique _ _ _ _ hTL' (hpos ▸ hTL0)
    refine ⟨if b = true then w else 1#usize, (), tim, sw', ?_⟩
    rw [hr, hl]
  · rw [keyGen_eq, hsd]
    simp only [secretKeyOf, seedsOf, h_post.pk_seed, a1_post, a3_post, hroot, hxn]
  · rw [keyGen_eq, hsd]
    simp only [SecretKey.publicKey, PublicKey.encode, ← hxn]
    simp [ofArray, hpkv, node]

/-- **Refinement of key generation.** For every mode, secret and public seed, and every pair of
closures `workers` and `start` that return, `SigningKey::build` returns a key and leaves 40 zero
bytes in the secret. The hashes of the key are `Hashes::new` of its public seed, its public key
starts with that seed, and its field `top` holds the levels that `SigningKey::tree` returns for
the top tree. The key is the key of the specification, and its public key is the encoding of
the specification's public key. -/
theorem key_gen_eq (T1 T2 : Type) (workersInst : core.ops.function.FnOnce T1 Unit Usize)
    (startInst : core.ops.function.FnOnce T2 Unit trace.NoClock)
    (mode : sign.KeyMode) (secret : Std.Array U8 40#usize) (pk_seed : Std.Array U8 20#usize)
    (workers : T1) (start : T2) (w : Usize) (clock : trace.NoClock)
    (hw : workersInst.call_once workers () = ok w)
    (hs : startInst.call_once start () = ok clock) :
    ∃ key timings,
      sign.SigningKey.build workersInst startInst mode secret pk_seed workers start =
        ok ((key, timings), Std.Array.repeat 40#usize 0#u8) ∧
      (hash.Hashes.new key.hashes.pk_seed = ok key.hashes ∧
        nodeAt (ofArray key.public_key) 0 = node key.hashes.pk_seed ∧
        ∃ (workers : Usize) (stopwatch : trace.NoClock) (timings : trace.TreeTrace)
          (stopwatch' : trace.NoClock),
          sign.SigningKey.tree
              { key with top := alloc.vec.Vec.new (alloc.vec.Vec (Std.Array U8 20#usize)) }
              { layer := 2#usize, tree := 0#u32, leaf := 0#u32 } workers stopwatch =
            ok ((key.top, timings), stopwatch')) ∧
      secretKeyOf key =
        BonsaiSpec.Concrete.keyGen (secretOf secret) (node pk_seed) (modeOf mode) ∧
      ofArray key.public_key =
        (BonsaiSpec.Concrete.keyGen (secretOf secret) (node pk_seed)
          (modeOf mode)).publicKey.encode := by
  obtain ⟨⟨⟨key, timings⟩, secret'⟩, hr, hz, h1, h2, h3, h4, h5⟩ := exists_ok_of_spec
    (build_spec workersInst startInst mode secret pk_seed workers start w clock hw hs)
  simp only at hz h1 h2 h3 h4 h5
  subst hz
  exact ⟨key, timings, hr, ⟨h1, h2, h3⟩, h4, h5⟩

end Refinement
