import Refinement.Wots

/-!
# Refinement of `src/common/fors.rs`

One lemma per function of the model of `src/common/fors.rs`: the first leaf of a tree, the address closure,
the compression of the roots, and the FORS public key recovered from a signature.
-/

namespace Refinement

open Aeneas Aeneas.Std Result ControlFlow
open Refinement.Bytes
open BonsaiSpec.Scheme
open zpq_blake2_160

/-- `fors::first_leaf` is the absolute index of the first leaf of a tree. -/
@[step]
theorem first_leaf_spec (tree : Usize) (h : tree.val < 18) :
    fors.first_leaf tree ⦃ r => r.val = 2 ^ forsHeight * tree.val ⦄ := by
  unfold fors.first_leaf
  simp only [global_simps]
  step*

/-- The closure that `fors::public_key_from_signature` passes to `fold_path` computes the
addresses of FORS nodes. -/
theorem fors_closure_spec (key : hash.Position) (p : Position) (hk : PosRel key p)
    (h i : U32) :
    fors.public_key_from_signature.closure.Insts.CoreOpsFunctionFnPairU32U32ArrayU822.call key
      (h, i) ⦃ a => ofArray a = (p.forsNode h.val i.val).encode ⦄ := by
  unfold fors.public_key_from_signature.closure.Insts.CoreOpsFunctionFnPairU32U32ArrayU822.call
  step*

/-- `fors::compress_roots` equals T at the FORS roots address. -/
@[step]
theorem compress_roots_spec (hashes : hash.Hashes) (S : Node) (hS : HashesRel hashes S)
    (key : hash.Position) (p : Position) (hk : PosRel key p)
    (roots : Std.Array (Std.Array U8 20#usize) 18#usize) :
    fors.compress_roots hashes key roots ⦃ r =>
      node r = Id.run (Hashes.blake2.T S p.forsRoots (nodes roots.val)) ⦄ := by
  unfold fors.compress_roots
  step*
  simp_all [Position.forsRoots, hk.leaf, addrType]

/-- The loop of `fors::public_key_from_signature`, from a state that holds the first roots:
root `j` is `forsRootFromProof` of the proof at offset `220 j` of `sig0` for the index `lv j`. -/
theorem fors_loop_spec (hashes : hash.Hashes) (S : Node) (hS : HashesRel hashes S)
    (key : hash.Position) (p : Position) (hk : PosRel key p)
    (leaves : Std.Array U32 18#usize) (lv : Nat → Nat)
    (hlv : ∀ i < 18, leaves.val[i]!.val = lv i) (hlvb : ∀ i, lv i < 1024)
    (sig0 : Slice U8) (hlen : 3960 ≤ sig0.length)
    (iter : core.ops.range.Range Usize) (signature : hash.Reader)
    (roots : Std.Array (Std.Array U8 20#usize) 18#usize)
    (hend : iter.end = 18#usize) (hstart : iter.start.val ≤ 18)
    (hsig : signature.val = sig0.val.drop (220 * iter.start.val))
    (hinv : ∀ j < iter.start.val, node roots.val[j]! =
      Id.run (forsRootFromProof Hashes.blake2 S p j (lv j)
        (ForsProof.read (ofSlice sig0) (220 * j)))) :
    fors.public_key_from_signature_loop iter hashes leaves signature key roots ⦃ rest rts =>
      rest.val = sig0.val.drop 3960 ∧ ∀ j < 18, node rts.val[j]! =
        Id.run (forsRootFromProof Hashes.blake2 S p j (lv j)
          (ForsProof.read (ofSlice sig0) (220 * j))) ⦄ := by
  unfold fors.public_key_from_signature_loop
  apply loop.spec_decr_nat
    (measure := fun (q : core.ops.range.Range Usize × hash.Reader ×
      Std.Array (Std.Array U8 20#usize) 18#usize) => 18 - q.1.start.val)
    (inv := fun (q : core.ops.range.Range Usize × hash.Reader ×
      Std.Array (Std.Array U8 20#usize) 18#usize) =>
      q.1.end = 18#usize ∧ q.1.start.val ≤ 18 ∧
      q.2.1.val = sig0.val.drop (220 * q.1.start.val) ∧
      ∀ j < q.1.start.val, node q.2.2.val[j]! =
        Id.run (forsRootFromProof Hashes.blake2 S p j (lv j)
          (ForsProof.read (ofSlice sig0) (220 * j))))
  · rintro ⟨iter, signature, roots⟩ ⟨hend, hstart, hsig, hinv⟩
    simp only at hend hstart hsig hinv ⊢
    unfold fors.public_key_from_signature_loop.body
    simp only [global_simps]
    step
    by_cases hlt : iter.start.val < iter.end.val
    · simp only [hlt, ↓reduceIte] at o_post
      obtain ⟨rfl, hst⟩ := o_post
      have hlt' : iter.start.val < 18 := by scalar_tac
      have hslen : signature.length = sig0.length - 220 * iter.start.val := by
        simp [Slice.length, hsig]
      have hl : iter.start.val < leaves.val.length := by scalar_tac
      have hlvt := hlv _ hlt'
      rw [getElem!_pos leaves.val _ hl] at hlvt
      have := hlvb iter.start.val
      simp only
      step*
      · rw [hslen]; scalar_tac
      · have : signature1.length = signature.length - 20 := by
          simp [Slice.length, a2_post1]
        rw [this, hslen]; scalar_tac
      · have hplen : path.length = 20 * 10 := by
          simp [Slice.length, path_post, a2_post1, hsig, i2_post]; scalar_tac
        step with fold_path_spec
          fors.public_key_from_signature.closure.Insts.CoreOpsFunctionFnPairU32U32ArrayU822
          hashes S hS key (fun h i => p.forsNode h i)
          (fors_closure_spec key p hk) leaf index path 10 hplen (by decide)
        step*
        have hidx : index.val = 2 ^ forsHeight * iter.start.val + lv iter.start.val := by
          rw [index_post, i_post, i1_post, hlvt]
        have hsec : node a2 = nodeAt (ofSlice sig0) (220 * iter.start.val) :=
          node_eq_nodeAt a2 sig0.val _ (by rw [a2_post, hsig])
        have hpath : ∀ j : Fin 10, nodeAt (ofSlice path) (20 * j) =
            nodeAt (ofSlice sig0) (220 * iter.start.val + 20 * (1 + j)) := by
          intro j
          rw [show ofSlice path = ofList path.val from rfl, path_post, i2_post,
            nodeAt_take _ _ _ (by omega), a2_post1, nodeAt_drop, hsig, nodeAt_drop]
          congr 1; omega
        refine ⟨by simp_all, by scalar_tac, ?_, ?_, by scalar_tac⟩
        · rw [path_post1, a2_post1, hsig, hst, i2_post, List.drop_drop, List.drop_drop]
          congr 1
        · intro j hj
          have hl' : iter.start.val < roots.val.length := by scalar_tac
          by_cases hje : j = iter.start.val
          · subst hje
            rw [a4_post, Std.Array.set_val_eq, getElem!_set_self _ _ _ hl', a3_post, leaf_post,
              hsec]
            simp only [hpath, hidx]
            simp [forsRootFromProof, forsLeaf, ForsProof.read, Vector.toList_ofFn]
            rfl
          · rw [a4_post, Std.Array.set_val_eq, getElem!_set_ne _ _ _ _ (Ne.symm hje)]
            exact hinv j (by scalar_tac)
    · simp only [hlt, ↓reduceIte] at o_post
      obtain ⟨rfl, hst⟩ := o_post
      have h18 : iter.start.val = 18 := by scalar_tac
      step*
  · exact ⟨hend, hstart, hsig, hinv⟩

/-- `fors::public_key_from_signature` equals `forsPublicKeyFromSig` on the eighteen proofs at
the front of the reader, for the indices `lv`. It consumes these 3,960 bytes. -/
@[step]
theorem fors_public_key_from_signature_spec (hashes : hash.Hashes) (S : Node)
    (hS : HashesRel hashes S) (digest : hash.MessageDigest) (lv : Nat → Nat)
    (hlv : ∀ t < 18, digest.fors_leaves.val[t]!.val = lv t) (hlvb : ∀ t, lv t < 1024)
    (signature : hash.Reader) (hlen : 3960 ≤ signature.length) :
    fors.public_key_from_signature hashes digest signature ⦃ a rest =>
      node a = Id.run (forsPublicKeyFromSig Hashes.blake2 S (position 0 (u32 digest.index))
        (Vector.ofFn fun t : Fin 18 => lv t)
        (Vector.ofFn fun t : Fin 18 => ForsProof.read (ofSlice signature) (220 * t))) ∧
      rest.val = signature.val.drop 3960 ⦄ := by
  unfold fors.public_key_from_signature
  simp only [global_simps]
  step
  step with fors_loop_spec hashes S hS key (position 0 (u32 digest.index)) key_post
    digest.fors_leaves lv hlv hlvb signature hlen
  · simp
  · step*
    refine ⟨?_, s_post⟩
    rw [a1_post, nodes_eq_ofFn roots1 _ s_post1]
    simp [forsPublicKeyFromSig, forsPublicKey]
    rfl

end Refinement
