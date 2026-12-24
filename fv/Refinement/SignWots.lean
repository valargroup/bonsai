import Refinement.Verify
import BonsaiProof.Scheme.SpecLemmas

/-!
# Refinement of the signer's one-time keys

The one-time keys of `SigningKey` in `src/common/sign.rs`. `KeyRel signer k` says that the Rust key
`signer` holds the seeds `k` of the specification: its hashes are prepared from the public seed,
and its SK.seed, SK.prf and mode are those of `k`.

- `keyedState`, `KeyedBlake2b.personalized_eq`, `KeyedBlake2b.update_eq` and
  `KeyedBlake2b.finalize_into_spec`: `KeyedBlake2b` of `src/common/backend.rs` compresses its key padded
  to one block, writes its input, and computes keyed BLAKE2b-512 of the bytes written.
- `secret_node_spec`: `SigningKey::secret_node`, which `fors_secret` and `wots_secret` return, is
  F of SK.seed at an address: it writes the digest into a buffer with `Hashes::f_into` and copies
  its first 20 bytes.
- `secret_chain_spec`: `SigningKey::secret_chain`, the secret of a chain advanced by its loop over
  the steps (`secret_chain_loop_spec`), which writes each step into one digest buffer with
  `Hashes::f_into` and copies its first 20 bytes, computes `otsChainValue`.
- `wots_public_key_spec`: `SigningKey::wots_public_key` computes `otsLeaf`, the one-time public
  key at a position, which is a leaf of the hypertree.
-/

namespace Refinement

open Aeneas Aeneas.Std Result ControlFlow
open Refinement.Bytes
open BonsaiSpec.Scheme BonsaiProof.Scheme.SpecLemmas
open zpq_blake2_160

/-- The Rust signing key `signer` holds the seeds `k`: its hashes are prepared from the public
seed, and its secret seeds and mode are those of `k`. -/
structure KeyRel (signer : sign.SigningKey) (k : Seeds) : Prop where
  hashes : HashesRel signer.hashes k.S
  skSeed : node signer.sk_seed = k.skSeed
  skPrf : node signer.sk_prf = k.skPrf
  mode : modeOf signer.mode = k.mode

/-! ## The keyed BLAKE2b of `src/common/backend.rs` -/

/-- The state of a `KeyedBlake2b` with the key `key`, the personalization `person` and the bytes
`bytes` written after the key block: a keyed `Blake2b` that has compressed the key padded with
zero bytes to one block. -/
def keyedState (key person bytes : Bytes) : blake2_core.Blake2b :=
  { keyLen := key.size
    person
    input := key ++ zeros (128 - key.size)
    buffer := bytes
    finalized := false }

/-- `KeyedBlake2b::personalized` with a key of 20 or 40 bytes, a nonempty prefix and a
personalization of at most 16 bytes has compressed the key block and written the prefix. -/
theorem KeyedBlake2b.personalized_eq (key personalization «prefix» : Slice U8)
    (hk : key.length = 20 ∨ key.length = 40) (hpre : 0 < «prefix».length)
    (hp : personalization.length ≤ 16) :
    backend.KeyedBlake2b.personalized key personalization «prefix» =
      ok (keyedState (ofSlice key) (ofSlice personalization) (ofSlice «prefix»)) := by
  apply eq_ok_of_spec
  unfold backend.KeyedBlake2b.personalized
  have hlen : key.len.val = key.length := by simp
  have hk64 : key.len.val ≤ 64 := by omega
  have hkv : key.val.length = key.len.val := by simp
  have hb : (key.len.val = 20 ∨ key.len.val = 40) := by omega
  have hN : params.N = 20#usize := by simp [global_simps]
  have hcheck : (if key.len = params.N then ok () else do
      let n ← 2#usize * params.N
      massert (key.len = n)) = ok () := by
    rcases hb with hb | hb
    · have h : key.len = params.N := UScalar.eq_of_val_eq (by simp [hb, hN])
      simp [h]
    · have h : key.len = 40#usize := UScalar.eq_of_val_eq hb
      rw [h, hN, ite_eq_right (by scalar_tac)]
      apply eq_ok_of_spec
      step*
  simp only [hcheck, bind_ok]
  step*
  have hnew : blake2_core.Blake2b.new key.len personalization =
      ok
        { keyLen := key.length
          person := ofSlice personalization
          input := #[]
          buffer := #[]
          finalized := false } := by
    have : key.val.length ≤ 64 := by omega
    simp [blake2_core.Blake2b.new, this, hp]
  simp only [hnew, zeroizing_new, zeroizing_deref_mut, zeroizing_deref, bind_ok,
    blake2_core.Blake2b.compress, backend.KeyedBlake2b.update, blake2_core.Blake2b.update]
  simp only [Bool.false_eq_true, false_or, Array.size_empty, ne_eq, not_true_eq_false,
    ↓reduceIte, bind_ok]
  step*
  have hz : ∀ n, ofList (List.replicate n 0#u8) = zeros n := by
    intro n; simp [ofList, zeros, byte]
  have hl : key.val.length ≤ 128 := by
    have : key.val.length = key.length := rfl
    omega
  have hblock : (index_mut_back s1).val = key.val ++ List.replicate (128 - key.length) 0#u8 := by
    obtain hl' | hl' : key.val.length = 20 ∨ key.val.length = 40 := by omega
    all_goals simp [s_post2, s1_post, List.setSlice!, hl']
  have hsize : (ofSlice key).size = key.length := by simp
  have hin : ofArray (index_mut_back s1) = ofSlice key ++ zeros (128 - key.length) := by
    simp only [ofArray, hblock, ofList_append, hz]
    rfl
  simp only [keyedState, hsize, Array.empty_append, hin]

/-- The derived `clone` of a keyed hash copies its state. -/
theorem KeyedBlake2b.clone_spec (mac : backend.KeyedBlake2b) :
    backend.KeyedBlake2b.Insts.CoreCloneClone.clone mac ⦃ r => r = mac ⦄ := by
  simp [backend.KeyedBlake2b.Insts.CoreCloneClone.clone,
    blake2_core.Blake2b.Insts.CoreCloneClone.clone]

/-- `KeyedBlake2b::update` appends the input to the bytes written. -/
theorem KeyedBlake2b.update_eq (key person bytes : Bytes) (input : Slice U8) :
    backend.KeyedBlake2b.update (keyedState key person bytes) input =
      ok (keyedState key person (bytes ++ ofSlice input)) := by
  simp [backend.KeyedBlake2b.update, blake2_core.Blake2b.update, keyedState]

/-- `KeyedBlake2b::finalize_into` with a key of 20 or 40 bytes and bytes written writes keyed
BLAKE2b-512, with the personalization, of the bytes written. -/
theorem KeyedBlake2b.finalize_into_spec (key person bytes : Bytes)
    (hk : key.size = 20 ∨ key.size = 40) (hb : 0 < bytes.size) (tag : Std.Array U8 64#usize) :
    backend.KeyedBlake2b.finalize_into (keyedState key person bytes) tag ⦃ _ tag1 =>
      tag1 = toArray (BonsaiSpec.Concrete.Blake2.blake2b 64 key person bytes) rfl ⦄ := by
  have hb' : ¬ bytes.size = 0 := by omega
  rcases hk with hk | hk
  all_goals
    have e1 : key.extract 0 key.size = key := by simp
    have e2 : key.extract 128 key.size = #[] := by simp [hk]
    rw [hk] at e1 e2
    simp [backend.KeyedBlake2b.finalize_into, blake2_core.Blake2b.finalize_into, keyedState, hk,
      hb', zeros, Array.extract_append, e1, e2]

/-! ## Secret nodes -/

/-- `SigningKey::secret_node` is F, at the address, of SK.seed: the first 20 bytes of the digest
that `Hashes::f_into` writes. -/
theorem secret_node_spec (signer : sign.SigningKey) (S : Node) (hS : HashesRel signer.hashes S)
    (address : Std.Array U8 22#usize) (A : Address) (hA : ofArray address = A.encode) :
    sign.SigningKey.secret_node signer address ⦃ r =>
      node r = Id.run (Hashes.blake2.F S A (node signer.sk_seed)) ⦄ := by
  unfold sign.SigningKey.secret_node
  simp only [zeroizing_new, zeroizing_deref_mut, zeroizing_deref, bind_ok]
  step*
  · simp [global_simps]
  · simp_all [global_simps]
  · apply Refinement.Hashes.node_f_into signer.hashes S hS address A hA signer.sk_seed a2 a2_post
    simp [to_slice_mut_back_post, s2_post, s1_post, global_simps]

/-! ## Chains from the secret -/

/-- The loop of `SigningKey::secret_chain` equals `chain`, for every start and end and every
digest buffer. -/
theorem secret_chain_loop_spec (signer : sign.SigningKey) (S : Node)
    (hS : HashesRel signer.hashes S) (key : hash.Position) (p : Position) (hk : PosRel key p)
    (chain : Usize) (value : Std.Array U8 20#usize) (digest : Std.Array U8 32#usize)
    (lo hi : U32) :
    sign.SigningKey.secret_chain_loop { start := lo, «end» := hi } signer key chain value digest
      ⦃ r => node r = Id.run (BonsaiSpec.Scheme.chain Hashes.blake2 S p chain.val (node value)
        lo.val hi.val) ⦄ := by
  unfold sign.SigningKey.secret_chain_loop
  apply loop.spec_decr_nat
    (measure := fun (q : core.ops.range.Range U32 × Std.Array U8 20#usize ×
      Std.Array U8 32#usize) => hi.val - q.1.start.val)
    (inv := fun (q : core.ops.range.Range U32 × Std.Array U8 20#usize ×
      Std.Array U8 32#usize) =>
      q.1.end = hi ∧
      Id.run (BonsaiSpec.Scheme.chain Hashes.blake2 S p chain.val (node q.2.1) q.1.start.val
          hi.val) =
        Id.run (BonsaiSpec.Scheme.chain Hashes.blake2 S p chain.val (node value) lo.val hi.val))
  · rintro ⟨iter, v, d⟩ ⟨hend, heq⟩
    simp only at hend heq ⊢
    unfold sign.SigningKey.secret_chain_loop.body
    simp only [zeroizing_deref, zeroizing_deref_mut, bind_ok]
    step*
    · have hlt : ¬ iter.start.val < iter.end.val := by
        intro h; simp [h] at o_post; simp_all
      rw [← heq, chain_done _ _ _ _ _ _ (by scalar_tac)]
    · simp [global_simps]
    · simp_all [global_simps]
    · have hlt : iter.start.val < iter.end.val := by
        by_contra h; simp [h] at o_post; simp_all
      simp only [hlt, ↓reduceIte] at o_post
      obtain ⟨ho, hst⟩ := o_post
      obtain rfl : step = iter.start := by simp_all
      have hv := Refinement.Hashes.node_f_into signer.hashes S hS address _ address_post v a2
        a2_post (to_slice_mut_back s2) (by
          simp [to_slice_mut_back_post, s2_post, s1_post, global_simps])
      refine ⟨by simp_all, ?_, by scalar_tac⟩
      rw [← heq, Refinement.chain_succ S p chain.val (node v) iter.start.val hi.val
        (by scalar_tac), hst, hv]
      simp [Position.chainStep, hk.leaf, i_post, u32_cast_usize, toUInt32_val, addrType]
  · exact ⟨rfl, rfl⟩

/-- `SigningKey::secret_chain` returns the value of a chain at step `stop`: the secret of the
chain advanced through the steps 0 to `stop - 1`. -/
@[step]
theorem secret_chain_spec (signer : sign.SigningKey) (k : Seeds) (hsk : KeyRel signer k)
    (key : hash.Position) (p : Position) (hk : PosRel key p) (chain : Usize) (stop : U32) :
    sign.SigningKey.secret_chain signer key chain stop ⦃ r =>
      node r = Id.run (otsChainValue Hashes.blake2 k p chain.val stop.val) ⦄ := by
  unfold sign.SigningKey.secret_chain sign.SigningKey.wots_secret
  have hS := hsk.hashes
  simp only [zeroizing_new]
  step as ⟨i, i_post⟩
  step with Position.address_spec key p hk as ⟨address, address_post⟩
  step with secret_node_spec signer k.S hS address _ address_post as ⟨a, a_post⟩
  step with secret_chain_loop_spec signer k.S hS key p hk chain a _ 0#u32 stop as ⟨r, r_post⟩
  rw [r_post, a_post, otsChainValue_run]
  simp [otsSecret, Position.otsSecret, hk.leaf, i_post, u32_cast_usize, addrType, hsk.skSeed]

/-- The closure of `SigningKey::wots_public_key` returns the end of a chain. -/
theorem wots_public_key_closure_spec (signer : sign.SigningKey) (k : Seeds)
    (hsk : KeyRel signer k) (key : hash.Position) (p : Position) (hk : PosRel key p)
    (i : Usize) :
    sign.SigningKey.wots_public_key.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayU820.call_mut
      (signer, key) i ⦃ v g =>
        node v = Id.run (otsChainValue Hashes.blake2 k p i.val 7) ∧ g = (signer, key) ⦄ := by
  unfold
    sign.SigningKey.wots_public_key.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayU820.call_mut
  simp only [wots_max_digit, zeroizing_deref, bind_ok]
  step with secret_chain_spec signer k hsk key p hk i 7#u32 as ⟨z, z_post⟩
  exact ⟨z_post, rfl⟩

/-- `SigningKey::wots_public_key` is the one-time public key at the position, a leaf of the
hypertree. -/
@[step]
theorem wots_public_key_spec (signer : sign.SigningKey) (k : Seeds) (hsk : KeyRel signer k)
    (key : hash.Position) (p : Position) (hk : PosRel key p) :
    sign.SigningKey.wots_public_key signer key ⦃ r =>
      node r = Id.run (otsLeaf Hashes.blake2 k p) ⦄ := by
  unfold sign.SigningKey.wots_public_key
  have hS := hsk.hashes
  apply WP.spec_bind (core.array.from_fn.spec_stateless_getElem! 53#usize
    sign.SigningKey.wots_public_key.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayU820
    ((signer, key) : sign.SigningKey.wots_public_key.closure)
    (fun j (v : Std.Array U8 20#usize) => node v = Id.run (otsChainValue Hashes.blake2 k p j 7))
    (fun i _ => wots_public_key_closure_spec signer k hsk key p hk i))
  intro endpoints endpoints_post
  simp only [Std.Array.getElem!_Nat_eq] at endpoints_post
  step with compress_endpoints_spec signer.hashes k.S hS key p hk endpoints as ⟨r, r_post⟩
  rw [r_post, nodes_eq_ofFn endpoints _ endpoints_post, otsLeaf_run]
  rfl

end Refinement
