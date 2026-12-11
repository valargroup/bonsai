import Refinement.Verify
import BonsaiProof.Scheme.SpecLemmas

/-!
# Refinement of the signer's one-time keys

The one-time keys of `SigningKey` in `src/sign.rs`. `KeyRel signer k` says that the Rust key
`signer` holds the seeds `k` of the specification: its hashes are prepared from the public seed,
and its SK.seed, SK.prf and mode are those of `k`.

- `zeroizing_new`, `zeroizing_deref` and `zeroizing_deref_mut`: `Zeroizing`, which the model
  translates from the `zeroize` crate, returns its value unchanged.
- `secret_chain_spec`: `SigningKey::secret_chain`, the secret of a chain advanced by its loop over
  the steps (`secret_chain_loop_spec`), computes `otsChainValue`.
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

/-! ## `Zeroizing` -/

/-- `Zeroizing::new` returns the value. -/
@[simp] theorem zeroizing_new {Z : Type} (inst : zeroize.Zeroize Z) (z : Z) :
    zeroize.Zeroizing.new inst z = ok z := rfl

/-- `Zeroizing::deref` returns the value. -/
@[simp] theorem zeroizing_deref {Z : Type} (inst : zeroize.Zeroize Z) (z : zeroize.Zeroizing Z) :
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref inst z = ok z := rfl

/-- `Zeroizing::deref_mut` returns the value, and writes a value back as it is. -/
@[simp] theorem zeroizing_deref_mut {Z : Type} (inst : zeroize.Zeroize Z)
    (z : zeroize.Zeroizing Z) :
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut inst z = ok (z, fun v => v) := rfl

/-! ## Chains from the secret -/

/-- The loop of `SigningKey::secret_chain` equals `chain`, for every start and end. -/
theorem secret_chain_loop_spec (signer : sign.SigningKey) (S : Node)
    (hS : HashesRel signer.hashes S) (key : hash.Position) (p : Position) (hk : PosRel key p)
    (chain : Usize) (value : Std.Array U8 20#usize) (lo hi : U32) :
    sign.SigningKey.secret_chain_loop { start := lo, «end» := hi } signer key chain value ⦃ r =>
      node r = Id.run (BonsaiSpec.Scheme.chain Hashes.blake2 S p chain.val (node value)
        lo.val hi.val) ⦄ := by
  unfold sign.SigningKey.secret_chain_loop
  apply loop.spec_decr_nat
    (measure := fun (q : core.ops.range.Range U32 × Std.Array U8 20#usize) =>
      hi.val - q.1.start.val)
    (inv := fun (q : core.ops.range.Range U32 × Std.Array U8 20#usize) =>
      q.1.end = hi ∧
      Id.run (BonsaiSpec.Scheme.chain Hashes.blake2 S p chain.val (node q.2) q.1.start.val
          hi.val) =
        Id.run (BonsaiSpec.Scheme.chain Hashes.blake2 S p chain.val (node value) lo.val hi.val))
  · rintro ⟨iter, v⟩ ⟨hend, heq⟩
    simp only at hend heq ⊢
    unfold sign.SigningKey.secret_chain_loop.body
    simp only [zeroizing_deref, zeroizing_deref_mut, bind_ok]
    step*
    · have hlt : ¬ iter.start.val < iter.end.val := by
        intro h; simp [h] at o_post; simp_all
      rw [← heq, chain_done _ _ _ _ _ _ (by scalar_tac)]
    · have hlt : iter.start.val < iter.end.val := by
        by_contra h; simp [h] at o_post; simp_all
      simp only [hlt, ↓reduceIte] at o_post
      obtain ⟨ho, hst⟩ := o_post
      obtain rfl : step = iter.start := by simp_all
      refine ⟨by simp_all, ?_, by scalar_tac⟩
      rw [← heq, Refinement.chain_succ S p chain.val (node v) iter.start.val hi.val
        (by scalar_tac), hst, a1_post]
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
  step with Hashes.f_spec signer.hashes k.S hS address _ address_post as ⟨a, a_post⟩
  step with secret_chain_loop_spec signer k.S hS key p hk chain a 0#u32 stop as ⟨r, r_post⟩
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
