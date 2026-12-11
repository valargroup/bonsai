import Refinement.Tree
import Refinement.SignCore

/-!
# Refinement of the randomizer search

`SigningKey::randomizer` in `src/sign.rs` hashes SK.prf, the public seed and the message with
its context with a keyed BLAKE2b (`KeyedBlake2b`), then tries the counters from zero: each
counter gives a randomizer and a message digest, until `SigningKey::accepts` accepts the
position of the digest. This file proves that it computes `findRandomizer` of the specification.

- `pruned_position_bits`: `PRUNED_POSITION_BITS` evaluates to `0xFE008080`.
- `accepts_spec`: `SigningKey::accepts` on a digest without grinding bits is `acceptsPosition`.
- `update_parts_spec` and `randomizer_eq`: `update_parts` writes the message with its context to
  the keyed hash, and the tag of a counter gives the randomizer of the specification.
- `randomizer_body_spec` and `randomizer_loop_spec`: one iteration and the whole loop over
  `0..=u32::MAX` are the smallest-counter search over the candidates of the specification.
- `randomizer_spec`: `SigningKey::randomizer` returns the randomizer and the digest of the first
  accepted counter, and panics at its `unreachable!` when no counter is accepted.

`SkRel` relates the Rust key to the secret key of the specification, and `DigestRel` a Rust
message digest to the digest of the specification.
-/

namespace Refinement

open Aeneas Aeneas.Std Result ControlFlow
open Refinement.Bytes
open BonsaiSpec.Scheme BonsaiProof.Scheme BonsaiProof.Scheme.SpecLemmas
open zpq_blake2_160

/-! ## The mask of pruned position bits -/

/-- A mask with the bits `shift + bit`, …, `shift + bit + n - 1` added. -/
def orBits (shift : Nat) : Nat → Nat → Nat → Nat
  | 0, _, m => m
  | n + 1, bit, m => orBits shift n (bit + 1) (m ||| 2 ^ (shift + bit))

/-- The inner loop of `PRUNED_POSITION_BITS` adds the bits from `bit` to the height of the
layer, shifted by `shift`. -/
theorem pruned_bits_inner_spec (mask : U32) (layer shift bit : Usize) (hl : layer.val < 3)
    (hb : bit.val ≤ height ⟨layer.val, hl⟩) (hs : shift.val + height ⟨layer.val, hl⟩ ≤ 32) :
    params.PRUNED_POSITION_BITS_loop0_loop0 mask layer shift bit ⦃ r =>
      r.val = orBits shift.val (height ⟨layer.val, hl⟩ - bit.val) bit.val mask.val ⦄ := by
  unfold params.PRUNED_POSITION_BITS_loop0_loop0
  apply loop.spec_decr_nat
    (measure := fun (q : U32 × Usize) => height ⟨layer.val, hl⟩ - q.2.val)
    (inv := fun (q : U32 × Usize) => q.2.val ≤ height ⟨layer.val, hl⟩ ∧
      orBits shift.val (height ⟨layer.val, hl⟩ - q.2.val) q.2.val q.1.val =
        orBits shift.val (height ⟨layer.val, hl⟩ - bit.val) bit.val mask.val)
  · rintro ⟨mask', bit'⟩ ⟨hb', heq⟩
    simp only at hb' heq ⊢
    unfold params.PRUNED_POSITION_BITS_loop0_loop0.body
    rw [heights_eq]
    step with heights_index_spec layer hl as ⟨i, i_post⟩
    by_cases hlt : bit' < i
    · simp only [hlt, ↓reduceIte]
      have hlt' : bit'.val < height ⟨layer.val, hl⟩ := by scalar_tac
      step as ⟨i1, i1_post⟩
      step as ⟨i2, i2_post⟩
      step as ⟨mask1, mask1_post⟩
      step as ⟨bit1, bit1_post⟩
      refine ⟨by omega, ?_, by omega⟩
      rw [← heq]
      obtain ⟨m, hm⟩ : ∃ m, height ⟨layer.val, hl⟩ - bit'.val = m + 1 :=
        ⟨height ⟨layer.val, hl⟩ - bit'.val - 1, by omega⟩
      have hm' : height ⟨layer.val, hl⟩ - bit1.val = m := by omega
      rw [hm, hm', orBits, bit1_post, mask1_post, UScalar.val_or, i2_post, i1_post,
        Nat.shiftLeft_eq, Nat.one_mul, Nat.mod_eq_of_lt]
      calc 2 ^ (shift.val + bit'.val) ≤ 2 ^ 31 := Nat.pow_le_pow_right (by decide) (by omega)
        _ < U32.size := by scalar_tac
    · simp only [hlt, ↓reduceIte, WP.spec_ok]
      have he : bit'.val = height ⟨layer.val, hl⟩ := by scalar_tac
      rw [← heq, he, Nat.sub_self]
      rfl
  · exact ⟨hb, rfl⟩

/-- The shift of each layer in `PRUNED_POSITION_BITS`, and the mask before it. -/
def prunedAt : Nat → Nat × Nat
  | 0 => (0, 0)
  | 1 => (8, 0x80)
  | 2 => (16, 0x8080)
  | _ => (32, 0xFE008080)

/-- `PRUNED_POSITION_BITS` evaluates to `0xFE008080`. -/
theorem pruned_position_bits : params.PRUNED_POSITION_BITS = ok 4261445760#u32 := by
  apply eq_ok_of_spec
  unfold params.PRUNED_POSITION_BITS params.PRUNED_POSITION_BITS_loop0
  apply loop.spec_decr_nat
    (measure := fun (q : U32 × Usize × Usize) => 3 - q.2.1.val)
    (inv := fun (q : U32 × Usize × Usize) => q.2.1.val ≤ 3 ∧
      q.2.2.val = (prunedAt q.2.1.val).1 ∧ q.1.val = (prunedAt q.2.1.val).2)
  · rintro ⟨mask, layer, shift⟩ ⟨hl, hs, hm⟩
    simp only at hl hs hm ⊢
    unfold params.PRUNED_POSITION_BITS_loop0.body
    simp only [lift, bind_ok]
    have hlen : (Std.Array.to_slice params.HEIGHTS).len = 3#usize := by
      apply UScalar.eq_of_val_eq
      simp
    rw [hlen]
    by_cases hlt : layer < 3#usize
    · simp only [hlt, ↓reduceIte]
      have hlt' : layer.val < 3 := by scalar_tac
      step with live_heights_index_spec layer hlt' as ⟨bit, bit_post⟩
      have hcases : layer.val = 0 ∨ layer.val = 1 ∨ layer.val = 2 := by omega
      step with pruned_bits_inner_spec mask layer shift bit hlt'
        (by rw [bit_post]; rcases hcases with h | h | h <;> simp [h, liveHeight, height])
        (by rw [hs]; rcases hcases with h | h | h <;> simp [h, prunedAt, height])
        as ⟨mask1, mask1_post⟩
      rw [heights_eq]
      step with heights_index_spec layer hlt' as ⟨i1, i1_post⟩
      have hi1 : i1.val ≤ 16 := by
        rw [i1_post]; rcases hcases with h | h | h <;> simp [h, height]
      have hsb : shift.val ≤ 16 := by
        rw [hs]; rcases hcases with h | h | h <;> simp [h, prunedAt]
      step as ⟨shift1, shift1_post⟩
      step as ⟨layer1, layer1_post⟩
      refine ⟨by omega, ?_, ?_, by omega⟩
      · rw [shift1_post, layer1_post, hs, i1_post]
        rcases hcases with h | h | h <;> simp [h, prunedAt, height]
      · rw [mask1_post, layer1_post, hs, hm, bit_post]
        rcases hcases with h | h | h <;> simp [h, prunedAt, height, liveHeight, orBits]
    · simp only [hlt, ↓reduceIte, WP.spec_ok]
      have h3 : layer.val = 3 := by scalar_tac
      rw [h3] at hm
      apply UScalar.eq_of_val_eq
      rw [hm]
      rfl
  · simp [prunedAt]

/-! ## The key and the digest -/

/-- The Rust signing key `signer` holds the secret key `sk`: its seeds, and its public key. -/
structure SkRel (signer : sign.SigningKey) (sk : SecretKey) : Prop where
  seeds : KeyRel signer sk.toSeeds
  pk : pkOf signer.public_key = sk.publicKey

/-- The Rust digest `digest` holds what the signer reads from the specification's digest `D`:
the eighteen FORS indices, no grinding bits and the position J. -/
def DigestRel (digest : hash.MessageDigest) (D : Vector UInt8 64) : Prop :=
  (∀ t < 18, digest.fors_leaves.val[t]!.val = bits D.toArray (10 * t) 10) ∧
  digest.grind = 0#u32 ∧ u32 digest.index = positionJ D

/-- The candidate of the specification for one counter: accepted exactly when the key accepts
the position of its digest. -/
theorem randomizerCandidate_run (sk : SecretKey) (M : Bytes) (c : UInt32) :
    Id.run (randomizerCandidate Hashes.blake2 sk M c) =
      if acceptsPosition sk.mode (positionJ (Id.run (messageDigest Hashes.blake2
        (Id.run (Hashes.blake2.randomizer sk.skPrf sk.S M c)) sk.publicKey M))) then
        some (Id.run (Hashes.blake2.randomizer sk.skPrf sk.S M c),
          Id.run (messageDigest Hashes.blake2
            (Id.run (Hashes.blake2.randomizer sk.skPrf sk.S M c)) sk.publicKey M))
      else none := rfl

/-- `SigningKey::accepts` on a digest without grinding bits is `acceptsPosition`. -/
theorem accepts_spec (signer : sign.SigningKey) (digest : hash.MessageDigest)
    (hg : digest.grind = 0#u32) :
    sign.SigningKey.accepts signer digest =
      ok (acceptsPosition (modeOf signer.mode) (u32 digest.index)) := by
  have hlive : decide (digest.index &&& 4261445760#u32 = 0#u32) = isLive (u32 digest.index) := by
    rw [isLive, prunedPositionBits]
    by_cases hz : digest.index &&& 4261445760#u32 = 0#u32
    · have : u32 digest.index &&& 0xFE008080 = 0 := by
        have e : u32 (digest.index &&& 4261445760#u32) = u32 0#u32 := by rw [hz]
        exact e
      simp [hz, this]
    · have : u32 digest.index &&& 0xFE008080 ≠ 0 := by
        intro e
        apply hz
        have e' : u32 (digest.index &&& 4261445760#u32) = u32 0#u32 := e
        have := congrArg UInt32.toBitVec e'
        simp only [toBitVec_u32] at this
        exact (UScalar.eq_equiv_bv_eq _ _).mpr this
      simp [hz, this]
  unfold sign.SigningKey.accepts sign.KeyMode.Insts.CoreCmpPartialEqKeyMode.eq
  simp only [hg, ↓reduceIte, bind_ok, pruned_position_bits, lift]
  cases hm : signer.mode with
  | Custody => simp [modeOf, acceptsPosition]
  | Regular =>
    simp [sign.KeyMode.read_discriminant, modeOf, acceptsPosition, ← hlive]

/-! ## The keyed hash of the randomizer -/

/-- The Rust personalization of the randomizer is the specification's. -/
theorem randomizer_personalization :
    ofArray params.RANDOMIZER_PERSONALIZATION = randomizerPersonalization.toArray := by
  simp only [global_simps]
  rfl

/-- The state of the keyed hash of the randomizer after the public seed and the message with its
context: what `SigningKey::randomizer` clones for each counter. -/
def randomizerMac (signer : sign.SigningKey) (mwc : hash.MessageWithContext) :
    backend.KeyedBlake2b :=
  { key := ofArray signer.sk_prf
    person := ofArray params.RANDOMIZER_PERSONALIZATION
    input := ofList (signer.public_key.val.take 20) ++ mwcBytes mwc
    finalized := false }

/-- `update_parts` writes the header, the context and the message to a keyed hash. -/
theorem update_parts_spec (mac : backend.KeyedBlake2b) (mwc : hash.MessageWithContext)
    (hf : mac.finalized = false) :
    sign.update_parts mac mwc = ok { mac with input := mac.input ++ mwcBytes mwc } := by
  apply eq_ok_of_spec
  unfold sign.update_parts hash.MessageWithContext.parts_in_order
  simp only [backend.KeyedBlake2b.update]
  step*
  simp_all [mwcBytes, Array.append_assoc]

/-- The randomizer of counter `c` in the specification, from the tag of the Rust search. -/
theorem randomizer_eq (signer : sign.SigningKey) (sk : SecretKey) (h : SkRel signer sk)
    (mwc : hash.MessageWithContext) (c : U32) (r : Std.Array U8 20#usize)
    (hr : r.val = (toArray (BonsaiSpec.Concrete.Blake2.blake2b 64 (ofArray signer.sk_prf)
      (ofArray params.RANDOMIZER_PERSONALIZATION)
      (ofList (signer.public_key.val.take 20) ++ mwcBytes mwc ++
        ofArray (core.num.U32.to_be_bytes c))) rfl : Std.Array U8 64#usize).val.take 20) :
    node r = Id.run (Hashes.blake2.randomizer sk.skPrf sk.S (mwcBytes mwc) (u32 c)) := by
  have h1 : ofArray signer.sk_prf = sk.skPrf.toArray := by rw [← h.seeds.skPrf]; rfl
  have h2 : ofList (signer.public_key.val.take 20) = sk.S.toArray := by
    rw [← pkOf_S, h.pk]
    rfl
  have h3 : ofArray (core.num.U32.to_be_bytes c) = be32 (u32 c) := by
    have h := core.num.U32.to_be_bytes.step_spec c
    simp only [lift, WP.spec_ok] at h
    rw [ofArray, h, be32_bytes]
  rw [node_first20 _ r hr, h1, h2, h3, randomizer_personalization]
  rfl

/-- The derived `clone` of a keyed hash copies its state. -/
theorem KeyedBlake2b.clone_spec (mac : backend.KeyedBlake2b) :
    backend.KeyedBlake2b.Insts.CoreCloneClone.clone mac ⦃ r => r = mac ⦄ := by
  simp [backend.KeyedBlake2b.Insts.CoreCloneClone.clone]

/-- `KeyedBlake2b::update` appends the input to the bytes written. -/
theorem KeyedBlake2b.update_spec (mac : backend.KeyedBlake2b) (input : Slice U8)
    (hf : mac.finalized = false) :
    backend.KeyedBlake2b.update mac input
      ⦃ r => r = { mac with input := mac.input ++ ofSlice input } ⦄ := by
  simp [backend.KeyedBlake2b.update, hf]

/-- `KeyedBlake2b::finalize_into` writes keyed BLAKE2b-512, with the personalization, of the
bytes written. -/
theorem KeyedBlake2b.finalize_into_spec (mac : backend.KeyedBlake2b)
    (tag : Std.Array U8 64#usize) (hf : mac.finalized = false) :
    backend.KeyedBlake2b.finalize_into mac tag ⦃ _ tag1 =>
      tag1 = toArray (BonsaiSpec.Concrete.Blake2.blake2b 64 mac.key mac.person mac.input)
        rfl ⦄ := by
  simp [backend.KeyedBlake2b.finalize_into, hf]

/-! ## The loop over counters -/

/-- One iteration of the loop of `SigningKey::randomizer` at the counter `iter.start`. It
computes the candidate of the specification. If the key accepts its position, the loop ends with
the randomizer and the digest. Otherwise the loop continues with the next counter, or with the
exhausted range after the last one. -/
theorem randomizer_body_spec (signer : sign.SigningKey) (sk : SecretKey) (h : SkRel signer sk)
    (mwc : hash.MessageWithContext) (iter : core.ops.range.RangeInclusive U32)
    (hex : iter.exhausted = false) (hend : iter.end = core.num.U32.MAX) :
    sign.SigningKey.randomizer_loop.body signer.mode signer.sk_seed signer.sk_prf
      signer.public_key signer.hashes signer.top mwc.header mwc.context mwc.message
      (randomizerMac signer mwc) iter ⦃ res =>
      ∃ r digest,
        node r = Id.run (Hashes.blake2.randomizer sk.skPrf sk.S (mwcBytes mwc)
          (u32 iter.start)) ∧
        DigestRel digest (Id.run (messageDigest Hashes.blake2 (node r) sk.publicKey
          (mwcBytes mwc))) ∧
        (Id.run (randomizerCandidate Hashes.blake2 sk (mwcBytes mwc) (u32 iter.start)) ≠ none →
          ∃ tries, res = done (r, digest, tries)) ∧
        (Id.run (randomizerCandidate Hashes.blake2 sk (mwcBytes mwc) (u32 iter.start)) = none →
          ∃ iter1, res = cont iter1 ∧ iter1.end = iter.end ∧
            (iter.start.val < iter.end.val →
              iter1.start.val = iter.start.val + 1 ∧ iter1.exhausted = false) ∧
            (¬ iter.start.val < iter.end.val → iter1.exhausted = true)) ⦄ := by
  unfold sign.SigningKey.randomizer_loop.body
  have hmax : core.num.U32.MAX.val = 4294967295 := by simp [core.num.U32.MAX, U32.rMax]
  apply WP.spec_bind
    (core.ops.range.RangeInclusive.Insts.CoreIterTraitsIteratorIterator.next_U32_spec iter)
  rintro ⟨o, iter1⟩ o_post
  simp only [WP.uncurry'_pair] at o_post
  simp only [uncurry]
  have hne : ¬ (iter.exhausted = true ∨ iter.end.val < iter.start.val) := by
    rw [hex, hend, hmax]
    have := iter.start.hBounds
    simp
    scalar_tac
  simp only [hne, ↓reduceIte] at o_post
  have ho : o = some iter.start := by
    by_cases hlt : iter.start.val < iter.end.val
    · simp only [hlt, ↓reduceIte] at o_post; exact o_post.1
    · simp only [hlt, ↓reduceIte] at o_post; exact o_post.1
  subst ho
  simp only
  step with KeyedBlake2b.clone_spec as ⟨attempt, attempt_post⟩
  subst attempt_post
  step as ⟨a4, a4_post⟩
  step as ⟨s2, s2_post⟩
  step with KeyedBlake2b.update_spec (randomizerMac signer mwc) s2 rfl
    as ⟨attempt1, attempt1_post⟩
  step with KeyedBlake2b.finalize_into_spec attempt1 _ (by rw [attempt1_post]; rfl)
    as ⟨mac', tag1, tag1_post⟩
  step as ⟨s3, to_slice_mut_back, s3_post, back_post⟩
  step as ⟨s4, s4_post, s4_len⟩
  · simp [global_simps]
  have h20 : s4.length = 20 := by simpa [global_simps] using s4_len
  step as ⟨s5, s5_post⟩
  generalize hr : to_slice_mut_back s5 = r
  have hrv : r.val = s4.val := by
    rw [← hr, s5_post, back_post, Std.Array.from_slice_val _ _ (by simpa using h20)]
  have hrn : node r = Id.run (Hashes.blake2.randomizer sk.skPrf sk.S (mwcBytes mwc)
      (u32 iter.start)) := by
    apply randomizer_eq signer sk h mwc iter.start r
    have ha4 : a4 = core.num.U32.to_be_bytes iter.start := by
      rw [Std.Array.eq_iff, a4_post]
      simp [core.num.U32.to_be_bytes]
    rw [hrv, s4_post, tag1_post, attempt1_post, s2_post, ha4]
    simp [List.slice, global_simps, randomizerMac]
  step with message_digest_spec r signer.public_key mwc as ⟨digest, hfl, hg, hidx⟩
  rw [h.pk] at hfl hidx
  have hacc := accepts_spec signer digest hg
  rw [hacc]
  simp only [bind_ok, lift]
  have hcand := randomizerCandidate_run sk (mwcBytes mwc) (u32 iter.start)
  rw [← hrn, ← hidx] at hcand
  have hmode : modeOf signer.mode = sk.mode := h.seeds.mode
  rw [← hmode] at hcand
  by_cases hb : acceptsPosition (modeOf signer.mode) (u32 digest.index) = true
  · simp only [hb, ↓reduceIte, WP.spec_ok]
    refine ⟨r, digest, hrn, ⟨hfl, hg, hidx⟩, fun _ => ⟨_, rfl⟩, fun hn => ?_⟩
    rw [hcand] at hn
    simp [hb] at hn
  · simp only [hb, Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
    refine ⟨r, digest, hrn, ⟨hfl, hg, hidx⟩, fun hn => ?_, fun _ => ⟨iter1, rfl, ?_, ?_, ?_⟩⟩
    · rw [hcand] at hn
      simp [hb] at hn
    · by_cases hlt : iter.start.val < iter.end.val
      · simp only [hlt, ↓reduceIte] at o_post; exact o_post.2.2.1
      · simp only [hlt, ↓reduceIte] at o_post; exact o_post.2.2.1
    · intro hlt
      simp only [hlt, ↓reduceIte] at o_post
      exact ⟨o_post.2.1, o_post.2.2.2⟩
    · intro hlt
      simp only [hlt, ↓reduceIte] at o_post
      exact o_post.2.2.2

/-- After the last counter the loop of `SigningKey::randomizer` panics. -/
theorem randomizer_body_exhausted (km : sign.KeyMode) (a a1 : Std.Array U8 20#usize)
    (a2 : Std.Array U8 40#usize) (hs : hash.Hashes)
    (v : alloc.vec.Vec (alloc.vec.Vec (Std.Array U8 20#usize))) (a3 : Std.Array U8 2#usize)
    (s s1 : Slice U8) (mac : backend.KeyedBlake2b) (iter : core.ops.range.RangeInclusive U32)
    (hex : iter.exhausted = true) :
    sign.SigningKey.randomizer_loop.body km a a1 a2 hs v a3 s s1 mac iter = fail .panic := by
  obtain ⟨⟨o, iter1⟩, hnext, hpost⟩ := exists_ok_of_spec
    (core.ops.range.RangeInclusive.Insts.CoreIterTraitsIteratorIterator.next_U32_spec iter)
  simp only [WP.uncurry'_pair, hex, true_or, ↓reduceIte] at hpost
  obtain ⟨rfl, -⟩ := hpost
  unfold sign.SigningKey.randomizer_loop.body
  rw [hnext]
  simp

/-- The loop of `SigningKey::randomizer` runs one iteration, then continues or ends. -/
theorem randomizer_loop_unfold (km : sign.KeyMode) (a a1 : Std.Array U8 20#usize)
    (a2 : Std.Array U8 40#usize) (hs : hash.Hashes)
    (v : alloc.vec.Vec (alloc.vec.Vec (Std.Array U8 20#usize))) (a3 : Std.Array U8 2#usize)
    (s s1 : Slice U8) (mac : backend.KeyedBlake2b) (iter : core.ops.range.RangeInclusive U32) :
    sign.SigningKey.randomizer_loop iter km a a1 a2 hs v a3 s s1 mac =
      (do
        let r ← sign.SigningKey.randomizer_loop.body km a a1 a2 hs v a3 s s1 mac iter
        match r with
        | cont iter1 => sign.SigningKey.randomizer_loop iter1 km a a1 a2 hs v a3 s s1 mac
        | done x => ok x) := by
  unfold sign.SigningKey.randomizer_loop
  rw [loop]
  congr 1
  funext r
  cases r <;> rfl

/-- The next counter as a `UInt32`. -/
theorem u32_succ (c c1 : U32) (h : c1.val = c.val + 1) : u32 c1 = u32 c + 1 := by
  apply UInt32.toNat_inj.mp
  have h1 : c1.val < 2 ^ 32 := by scalar_tac
  have e1 : (1 : UInt32).toNat = 1 := rfl
  simp only [toNat_u32, UInt32.toNat_add, h, e1]
  omega

/-- The loop of `SigningKey::randomizer` from the counter `iter.start`, with
`n = 2^32 - iter.start` counters left, is `searchFrom` with the candidates of the
specification. -/
theorem randomizer_loop_spec (signer : sign.SigningKey) (sk : SecretKey) (h : SkRel signer sk)
    (mwc : hash.MessageWithContext) (n : Nat) :
    ∀ iter : core.ops.range.RangeInclusive U32, iter.exhausted = false →
      iter.end = core.num.U32.MAX → n = 2 ^ 32 - iter.start.val →
    (∀ c R D, Id.run (searchFrom (randomizerCandidate Hashes.blake2 sk (mwcBytes mwc)) n
        (u32 iter.start)) = some (c, R, D) →
      ∃ r digest tries, sign.SigningKey.randomizer_loop iter signer.mode signer.sk_seed
          signer.sk_prf signer.public_key signer.hashes signer.top mwc.header mwc.context
          mwc.message (randomizerMac signer mwc) = ok (r, digest, tries) ∧
        node r = R ∧ DigestRel digest D) ∧
    (Id.run (searchFrom (randomizerCandidate Hashes.blake2 sk (mwcBytes mwc)) n
        (u32 iter.start)) = none →
      sign.SigningKey.randomizer_loop iter signer.mode signer.sk_seed signer.sk_prf
        signer.public_key signer.hashes signer.top mwc.header mwc.context mwc.message
        (randomizerMac signer mwc) = fail .panic) := by
  have hmax : core.num.U32.MAX.val = 4294967295 := by simp [core.num.U32.MAX, U32.rMax]
  induction n with
  | zero =>
    intro iter _ _ hn
    exfalso
    have := iter.start.hBounds
    scalar_tac
  | succ n ih =>
    intro iter hex hend hn
    obtain ⟨res, hbody, r, digest, hr, hdig, hdone, hcont⟩ :=
      exists_ok_of_spec (randomizer_body_spec signer sk h mwc iter hex hend)
    rw [searchFrom_succ, randomizer_loop_unfold, hbody]
    cases hat : Id.run (randomizerCandidate Hashes.blake2 sk (mwcBytes mwc) (u32 iter.start)) with
    | some x =>
      obtain ⟨tries, rfl⟩ := hdone (by simp [hat])
      refine ⟨?_, fun hn => by simp at hn⟩
      intro c R D hc
      obtain ⟨rfl, rfl⟩ : u32 iter.start = c ∧ x = (R, D) := by simpa using hc
      rw [randomizerCandidate_run] at hat
      split at hat
      · obtain ⟨rfl, rfl⟩ : _ = R ∧ _ = D := by simpa using hat
        refine ⟨r, digest, tries, by simp, hr, ?_⟩
        rw [← hr]
        exact hdig
      · simp at hat
    | none =>
      obtain ⟨iter1, rfl, hend1, hlt1, hge1⟩ := hcont hat
      simp only [bind_ok]
      by_cases hlt : iter.start.val < iter.end.val
      · obtain ⟨hst, hex1⟩ := hlt1 hlt
        have hi := ih iter1 hex1 (by rw [hend1, hend]) (by omega)
        rw [u32_succ iter.start iter1.start hst] at hi
        exact hi
      · have hex1 := hge1 hlt
        have hn0 : n = 0 := by
          rw [hend, hmax] at hlt
          have := iter.start.hBounds
          scalar_tac
        subst hn0
        refine ⟨fun c R D hc => by simp [searchFrom] at hc, fun _ => ?_⟩
        rw [randomizer_loop_unfold, randomizer_body_exhausted _ _ _ _ _ _ _ _ _ _ _ hex1]
        simp

/-- `SigningKey::randomizer` keys the hash, writes the public seed and the message with its
context, and runs its loop from the counter zero. -/
theorem randomizer_unfold (signer : sign.SigningKey) (mwc : hash.MessageWithContext) :
    sign.SigningKey.randomizer signer mwc =
      sign.SigningKey.randomizer_loop
        { start := 0#u32, «end» := core.num.U32.MAX, exhausted := false } signer.mode
        signer.sk_seed signer.sk_prf signer.public_key signer.hashes signer.top mwc.header
        mwc.context mwc.message (randomizerMac signer mwc) := by
  obtain ⟨s2, hs2, hs2v, hs2l⟩ := exists_ok_of_spec
    (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec (α := U8)
      ({ «end» := params.N } : core.ops.range.RangeTo Usize) signer.public_key.to_slice
      (by simp [global_simps]))
  have h20 : s2.length = 20 := by simpa [global_simps] using hs2l
  have hmac : backend.KeyedBlake2b.personalized signer.sk_prf.to_slice
      params.RANDOMIZER_PERSONALIZATION.to_slice s2 =
      ok { key := ofArray signer.sk_prf
           person := ofArray params.RANDOMIZER_PERSONALIZATION
           input := ofSlice s2
           finalized := false } := by
    simp [backend.KeyedBlake2b.personalized, h20]
  have hinput : ofSlice s2 = ofList (signer.public_key.val.take 20) := by
    simp [ofSlice, hs2v, List.slice, global_simps]
  unfold sign.SigningKey.randomizer
  simp only [array_index_full, bind_ok, lift, Std.Array.index_SliceIndexRangeToUsizeSlice, hs2,
    hmac]
  rw [update_parts_spec _ _ rfl]
  simp only [bind_ok, core.ops.range.RangeInclusive.new, hinput]
  rfl

/-- `SigningKey::randomizer` computes `findRandomizer`: the randomizer and the digest of the
first accepted counter, and a panic when no counter is accepted. -/
theorem randomizer_spec (signer : sign.SigningKey) (sk : SecretKey) (h : SkRel signer sk)
    (mwc : hash.MessageWithContext) :
    (∀ c R D, (findRandomizer Hashes.blake2 sk (mwcBytes mwc)).run = some (c, R, D) →
      ∃ r digest tries, sign.SigningKey.randomizer signer mwc = ok (r, digest, tries) ∧
        node r = R ∧ DigestRel digest D) ∧
    ((findRandomizer Hashes.blake2 sk (mwcBytes mwc)).run = none →
      sign.SigningKey.randomizer signer mwc = fail .panic) := by
  rw [randomizer_unfold]
  exact randomizer_loop_spec signer sk h mwc (2 ^ 32)
    { start := 0#u32, «end» := core.num.U32.MAX, exhausted := false } rfl rfl (by simp)

end Refinement
