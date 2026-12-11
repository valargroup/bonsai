import Refinement.Hash

/-!
# Refinement of `src/wots.rs`

One lemma per function of the model of `src/wots.rs`: chains, the digit hash and its digits, the
digit sum, and the one-time public key recovered from a signature.
-/

namespace Refinement

open Aeneas Aeneas.Std Result ControlFlow
open Refinement.Bytes
open BonsaiSpec.Scheme
open zpq_blake2_160

/-- `wots::chain` equals `chain`, for every `from` and `to`. -/
@[step]
theorem chain_loop_spec (hashes : hash.Hashes) (S : Node) (hS : HashesRel hashes S)
    (key : hash.Position) (p : Position) (hk : PosRel key p) (chain : Usize)
    (value : Std.Array U8 20#usize) (lo hi : U32) :
    wots.chain_loop { start := lo, «end» := hi } hashes key chain value ⦃ r =>
      node r = Id.run (BonsaiSpec.Scheme.chain Hashes.blake2 S p chain.val (node value)
        lo.val hi.val) ⦄ := by
  unfold wots.chain_loop
  apply loop.spec_decr_nat
    (measure := fun (q : core.ops.range.Range U32 × Std.Array U8 20#usize) =>
      hi.val - q.1.start.val)
    (inv := fun (q : core.ops.range.Range U32 × Std.Array U8 20#usize) =>
      q.1.end = hi ∧
      Id.run (BonsaiSpec.Scheme.chain Hashes.blake2 S p chain.val (node q.2) q.1.start.val hi.val) =
        Id.run (BonsaiSpec.Scheme.chain Hashes.blake2 S p chain.val (node value) lo.val hi.val))
  · rintro ⟨iter, v⟩ ⟨hend, heq⟩
    simp only at hend heq ⊢
    unfold wots.chain_loop.body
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
      rw [← heq, chain_succ S p chain.val (node v) iter.start.val hi.val (by scalar_tac), hst,
        value1_post]
      simp [Position.chainStep, hk.leaf, i_post, u32_cast_usize, toUInt32_val, addrType]
  · exact ⟨rfl, rfl⟩


/-- `WOTS_CHAINS` evaluates to 53 without overflow. -/
theorem wots_chains : params.WOTS_CHAINS = ok 53#usize := by
  apply eq_ok_of_spec
  simp only [global_simps]
  step*

/-- `WOTS_MAX_DIGIT` evaluates to 7 without overflow. -/
theorem wots_max_digit : params.WOTS_MAX_DIGIT = ok 7#u32 := by
  apply eq_ok_of_spec
  simp only [global_simps]
  step*

/-- The personalization of the digit hash in the model is the specification's. -/
theorem digit_personalization :
    wots.DigitSearch.personalization = digitPersonalization.toArray := by
  decide

/-- The address that the model of `DigitSearch::new` hashes is the address that the model of
`Position::address` returns for the kind `WotsChain` and the words `(leaf, 0, 0)`, for every
position. -/
theorem digitSearch_address (key : hash.Position) :
    hash.Position.address key hash.Kind.WotsChain
      (Std.Array.make 3#usize [key.leaf, 0#u32, 0#u32])
      ⦃ r => ofArray r = wots.DigitSearch.address key ⦄ := by
  apply WP.spec_mono (Position.address_raw_spec key hash.Kind.WotsChain key.leaf 0#u32 0#u32)
  intro r hr
  rw [hr]
  simp [wots.DigitSearch.address, rawAddress, addrType, toUInt32_val, ← toUInt64_val,
    Nat.toUInt8, Nat.toUInt64]

/-- The address that the model of `DigitSearch::new` hashes is the digit hash address of the
specification. -/
theorem digitSearch_address_eq (key : hash.Position) (p : Position) (hk : PosRel key p) :
    wots.DigitSearch.address key = p.digitHash.encode := by
  have h := rawAddress_eq key p hk .chain p.leaf 0 0
  simp only [wots.DigitSearch.address, Position.digitHash, ← h, rawAddress, toUInt32_val,
    toUInt64_val, hk.leaf]

/-- `DigitSearch::new` on two bytes `high` has the personalization of the digit hash and the
first block of its input. -/
@[step]
theorem DigitSearch.new_spec (seed : Std.Array U8 20#usize) (key : hash.Position)
    (message : Std.Array U8 20#usize) (high : Slice U8) (h : high.length = 2) :
    wots.DigitSearch.new seed key message high ⦃ g =>
      g.person = wots.DigitSearch.personalization ∧
      g.input = ofArray seed ++ wots.DigitSearch.address key ++ ofArray message ++
        ofSlice high ⦄ := by
  simp [wots.DigitSearch.new, h]

/-- `DigitSearch::digest` is BLAKE2s-256, with the personalization of the state, of its bytes
followed by `low`, for `low` of 1 to 64 bytes. -/
@[step]
theorem DigitSearch.digest_spec (self : wots.DigitSearch) (low : Slice U8)
    (h0 : 0 < low.length) (h : low.length ≤ 64) :
    wots.DigitSearch.digest self low ⦃ r =>
      ofArray r = (BonsaiSpec.Concrete.Blake2.blake2s 32 #[] self.person
        (self.input ++ ofSlice low)).toArray ⦄ := by
  simp [wots.DigitSearch.digest, h0, h]

/-- The closure of `wots::digits` reads the three bits of one digit. -/
theorem digits_closure_spec (c : Std.Array U8 32#usize) (i : Usize) (hi : i.val < 53) :
    wots.digits.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU32.call_mut c i
      ⦃ v g => v.val = bits (ofArray c) (1 + 3 * i.val) 3 ∧ g = c ⦄ := by
  unfold wots.digits.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU32.call_mut
  simp only [global_simps]
  step*
  simp_all [Nat.mul_comm]

/-- `wots::digits` returns whether the leading bit of the digit hash G is zero, and the 53 digits
of G, for a counter whose four bytes are `be32 c`. -/
@[step]
theorem digits_spec (hashes : hash.Hashes) (S : Node) (hS : HashesRel hashes S)
    (key : hash.Position) (p : Position) (hk : PosRel key p)
    (message : Std.Array U8 20#usize) (counter : Slice U8) (c : UInt32)
    (hc : ofSlice counter = be32 c) :
    wots.digits hashes key message counter ⦃ clear ds =>
      clear = isLeadingBitZero (Id.run (digitHash Hashes.blake2 S p (node message) c)) ∧
      ∀ i < 53, ds.val[i]!.val =
        digit (Id.run (digitHash Hashes.blake2 S p (node message) c)) i ⦄ := by
  have hlen : counter.length = 4 := by
    have := congrArg Array.size hc
    simpa [be32] using this
  unfold wots.digits
  simp only [global_simps]
  step as ⟨s, s_post, s_len⟩
  step as ⟨group, group_person, group_input⟩
  step as ⟨s1, s1_post, s1_len⟩
  step as ⟨digest, digest_post⟩
  have hd : ofArray digest = (digitDigest S p (node message) (be32 c)).toArray := by
    have hcs : ofSlice s ++ ofSlice s1 = be32 c := by
      rw [← hc]
      simp [ofSlice, ← ofList_append, s_post, s1_post, List.slice]
    rw [digest_post, group_person, group_input, digitDigest, digit_personalization,
      digitSearch_address_eq key p hk, ← hS.pk_seed, ← hcs]
    simp [Array.append_assoc]
  step with core.array.from_fn.spec_stateless_getElem!
    (post := fun j (v : U32) => v.val = bits (ofArray digest) (1 + 3 * j) 3)
  · intro i hi
    exact digits_closure_spec digest i hi
  · step*
    rw [digitHash_eq]
    refine ⟨?_, ?_⟩
    · have e := bits_first20 (digitDigest S p (node message) (be32 c)) (by decide) 0 1
        (by decide)
      have hi : i.val = bits (digitDigest S p (node message) (be32 c)).toArray 0 1 := by
        rw [i_post, s2_post, ofSlice_to_slice, hd]
      simp only [isLeadingBitZero, e, ← hi, UScalar.eq_equiv]
      by_cases h0 : i.val = 0 <;> simp [h0]
    · intro j hj
      have := digits_post j hj
      rw [hd] at this
      simp only [Std.Array.getElem!_Nat_eq] at this
      rw [this]
      exact (bits_first20 _ (by decide) _ _ (by omega)).symm

/-- `wots::digit_sum` is the sum of the digits, for digits of at most 7. -/
@[step]
theorem digit_sum_spec (ds : Std.Array U32 53#usize) (dv : Nat → Nat)
    (hds : ∀ i < 53, ds.val[i]!.val = dv i) (hb : ∀ i, dv i ≤ 7) :
    wots.digit_sum ds ⦃ r => r.val = ((List.range 53).map dv).sum ⦄ := by
  have hmap : ds.val.map (·.val) = (List.range 53).map dv := by
    apply List.ext_getElem
    · simp
    · intro i h1 h2
      have hi : i < 53 := by simpa using h2
      have hl : i < ds.val.length := by simpa using h1
      rw [List.getElem_map, List.getElem_map, List.getElem_range, ← hds i hi,
        getElem!_pos ds.val i hl]
  have hsum : ((List.range 53).map dv).sum ≤ 7 * 53 := by
    have : ∀ n, ((List.range n).map dv).sum ≤ 7 * n := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        have := hb n
        rw [List.range_succ, List.map_append, List.sum_append]
        simp
        omega
    exact this 53
  unfold wots.digit_sum
  simp only [lift, bind_ok, core.slice.Slice.iter,
    core.iter.traits.iterator.Iterator.sum.default]
  have hval : ds.to_slice.val = ds.val := by simp
  apply WP.spec_mono (sum_slice_spec ds.to_slice (by rw [hval, hmap]; scalar_tac))
  intro r hr
  rw [hr, hval, hmap]


/-- `wots::compress_endpoints` equals T at the one-time public key address. -/
@[step]
theorem compress_endpoints_spec (hashes : hash.Hashes) (S : Node) (hS : HashesRel hashes S)
    (key : hash.Position) (p : Position) (hk : PosRel key p)
    (endpoints : Std.Array (Std.Array U8 20#usize) 53#usize) :
    wots.compress_endpoints hashes key endpoints ⦃ r =>
      node r = Id.run (Hashes.blake2.T S p.otsPublicKey (nodes endpoints.val)) ⦄ := by
  unfold wots.compress_endpoints
  step*
  simp_all [Position.otsPublicKey, hk.leaf, addrType]

/-- The loop of `wots::public_key_from_digits`, from a state that holds the first chain ends:
chain `j` ends at `chain` of the node at offset `20 j` of `sig0`, from digit `dv j` to step 7. -/
theorem public_key_from_digits_loop_spec (hashes : hash.Hashes) (S : Node)
    (hS : HashesRel hashes S) (key : hash.Position) (p : Position) (hk : PosRel key p)
    (ds : Std.Array U32 53#usize) (dv : Nat → Nat) (hds : ∀ i < 53, ds.val[i]!.val = dv i)
    (sig0 : Slice U8) (hlen : 1060 ≤ sig0.length)
    (iter : core.ops.range.Range Usize) (signature : hash.Reader)
    (endpoints : Std.Array (Std.Array U8 20#usize) 53#usize)
    (hend : iter.end = 53#usize) (hstart : iter.start.val ≤ 53)
    (hsig : signature.val = sig0.val.drop (20 * iter.start.val))
    (hinv : ∀ j < iter.start.val, node endpoints.val[j]! =
      Id.run (chain Hashes.blake2 S p j (nodeAt (ofSlice sig0) (20 * j)) (dv j) 7)) :
    wots.public_key_from_digits_loop iter hashes key ds signature endpoints ⦃ rest eps =>
      rest.val = sig0.val.drop 1060 ∧ ∀ j < 53, node eps.val[j]! =
        Id.run (chain Hashes.blake2 S p j (nodeAt (ofSlice sig0) (20 * j)) (dv j) 7) ⦄ := by
  unfold wots.public_key_from_digits_loop
  apply loop.spec_decr_nat
    (measure := fun (q : core.ops.range.Range Usize × hash.Reader ×
      Std.Array (Std.Array U8 20#usize) 53#usize) => 53 - q.1.start.val)
    (inv := fun (q : core.ops.range.Range Usize × hash.Reader ×
      Std.Array (Std.Array U8 20#usize) 53#usize) =>
      q.1.end = 53#usize ∧ q.1.start.val ≤ 53 ∧
      q.2.1.val = sig0.val.drop (20 * q.1.start.val) ∧
      ∀ j < q.1.start.val, node q.2.2.val[j]! =
        Id.run (chain Hashes.blake2 S p j (nodeAt (ofSlice sig0) (20 * j)) (dv j) 7))
  · rintro ⟨iter, signature, endpoints⟩ ⟨hend, hstart, hsig, hinv⟩
    simp only at hend hstart hsig hinv ⊢
    unfold wots.public_key_from_digits_loop.body
    simp only [wots_max_digit, bind_ok]
    step
    by_cases hlt : iter.start.val < iter.end.val
    · simp only [hlt, ↓reduceIte] at o_post
      obtain ⟨rfl, hst⟩ := o_post
      have hlt' : iter.start.val < 53 := by scalar_tac
      have hslen : signature.length = sig0.length - 20 * iter.start.val := by
        simp [Slice.length, hsig]
      step*
      · rw [hslen]; scalar_tac
      · have ha : node a = nodeAt (ofSlice sig0) (20 * iter.start.val) :=
          node_eq_nodeAt a sig0.val _ (by rw [a_post, hsig])
        have hi : i.val = dv iter.start.val := by
          have hl : iter.start.val < ds.val.length := by scalar_tac
          rw [i_post, ← hds _ hlt', getElem!_pos ds.val _ hl]
        refine ⟨by simp_all, by scalar_tac, ?_, ?_, by scalar_tac⟩
        · rw [a_post1, hsig, hst, List.drop_drop]
          congr 1
        · intro j hj
          have hl : iter.start.val < endpoints.val.length := by scalar_tac
          by_cases hje : j = iter.start.val
          · subst hje
            rw [a2_post, Std.Array.set_val_eq, getElem!_set_self _ _ _ hl, a1_post, ha, hi]
          · rw [a2_post, Std.Array.set_val_eq, getElem!_set_ne _ _ _ _ (Ne.symm hje)]
            exact hinv j (by scalar_tac)
    · simp only [hlt, ↓reduceIte] at o_post
      obtain ⟨rfl, hst⟩ := o_post
      have h53 : iter.start.val = 53 := by scalar_tac
      step*
  · exact ⟨hend, hstart, hsig, hinv⟩

/-- `wots::public_key_from_digits` is the one-time public key of the 53 chain ends, and it
consumes the 53 chain values. -/
@[step]
theorem public_key_from_digits_spec (hashes : hash.Hashes) (S : Node)
    (hS : HashesRel hashes S) (key : hash.Position) (p : Position) (hk : PosRel key p)
    (ds : Std.Array U32 53#usize) (dv : Nat → Nat) (hds : ∀ i < 53, ds.val[i]!.val = dv i)
    (signature : hash.Reader) (hlen : 1060 ≤ signature.length) :
    wots.public_key_from_digits hashes key ds signature ⦃ a rest =>
      node a = Id.run (otsPublicKey Hashes.blake2 S p (Vector.ofFn fun i : Fin 53 =>
        Id.run (chain Hashes.blake2 S p i (nodeAt (ofSlice signature) (20 * i)) (dv i) 7))) ∧
      rest.val = signature.val.drop 1060 ⦄ := by
  unfold wots.public_key_from_digits
  simp only [wots_chains, bind_ok]
  step with public_key_from_digits_loop_spec hashes S hS key p hk ds dv hds signature hlen
  · simp
  · step*
    refine ⟨?_, s_post⟩
    rw [a1_post, nodes_eq_ofFn endpoints1 _ s_post1]
    rfl

/-- `wots::public_key_from_signature` equals `otsPublicKeyFromSig` on the counter and the 53
chain values at the front of the reader. When it accepts, it consumes these 1,064 bytes. -/
@[step]
theorem public_key_from_signature_spec (hashes : hash.Hashes) (S : Node)
    (hS : HashesRel hashes S) (key : hash.Position) (p : Position) (hk : PosRel key p)
    (message : Std.Array U8 20#usize) (signature : hash.Reader)
    (hlen : 1064 ≤ signature.length) :
    wots.public_key_from_signature hashes key message signature ⦃ o rest =>
      o.map node = Id.run (otsPublicKeyFromSig Hashes.blake2 S p (node message)
        (be32At (ofSlice signature) 0)
        (Vector.ofFn fun i : Fin 53 => nodeAt (ofSlice signature) (4 + 20 * i))) ∧
      (o.isSome → rest.val = signature.val.drop 1064) ⦄ := by
  unfold wots.public_key_from_signature
  simp only [global_simps]
  step
  step with digits_spec hashes S hS key p hk message s (be32At (ofSlice signature) 0)
  · rw [show ofSlice signature = ofList signature.val from rfl,
      be32_be32At _ 0 (by scalar_tac)]
    simp [ofSlice, s_post]
  · generalize hG : Id.run (digitHash Hashes.blake2 S p (node message)
      (be32At (ofSlice signature) 0)) = G at clear_post clear_post1
    have hspec : Id.run (otsPublicKeyFromSig Hashes.blake2 S p (node message)
        (be32At (ofSlice signature) 0)
        (Vector.ofFn fun i : Fin 53 => nodeAt (ofSlice signature) (4 + 20 * i))) =
        if qualifies G then some (Id.run (otsPublicKey Hashes.blake2 S p
          (Vector.ofFn fun i : Fin 53 => Id.run (chain Hashes.blake2 S p i
            (nodeAt (ofSlice signature) (4 + 20 * i)) (digit G i) 7)))) else none := by
      simp only [otsPublicKeyFromSig, Id.run_bind, hG]
      split <;> simp
    rw [hspec]
    have hb : ∀ i, digit G i ≤ 7 := fun i => by
      have : digit G i < 2 ^ 3 := bits_lt G.toArray _ _
      omega
    by_cases hclear : clear = true
    · simp only [hclear, ↓reduceIte]
      step with digit_sum_spec digits (digit G) clear_post1 hb
      by_cases hsum : i = 232#u32
      · simp only [hsum, ↓reduceIte]
        step with public_key_from_digits_spec hashes S hS key p hk digits (digit G) clear_post1
          signature1
        have hq : qualifies G = true := by
          simp [qualifies, ← clear_post, hclear, digits_sum, ← i_post, hsum]
        have hn : ∀ i : Fin 53, nodeAt (ofSlice signature1) (20 * i) =
            nodeAt (ofSlice signature) (4 + 20 * i) := fun i => by
          rw [show ofSlice signature1 = ofList signature1.val from rfl, s_post1, nodeAt_drop]
          rfl
        simp only [hq, ↓reduceIte, Option.map_some, a_post, hn, true_and]
        intro _
        rw [a_post1, s_post1, List.drop_drop]
      · have hq : qualifies G = false := by
          have : i.val ≠ 232 := fun h => hsum (by scalar_tac)
          simp [qualifies, digits_sum, ← i_post, this]
        simp [hsum, hq]
    · have hq : qualifies G = false := by
        simp [qualifies, ← clear_post, hclear]
      simp [hclear, hq]

end Refinement
