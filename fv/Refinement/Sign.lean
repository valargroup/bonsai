import Refinement.SignLayers

/-!
# Refinement of the signer

`signingKey_sign_eq` proves the statement `SignRefines` of `Refinement/Theorems.lean`: for every
built key and every message and context, `SigningKey::sign` in `src/sign.rs` returns the encoding
of the signature of `BonsaiSpec.Concrete.sign`, returns `Err(ContextTooLong)` when the
specification refuses the context, and panics when the specification ends with an exhausted
counter search.

- `sign_found`: after an accepted randomizer, `sign_choosing` appends the randomizer, the FORS
  proofs of `fors_sign` and the three layers of `sign_layers_spec`, checks that the buffer is
  full, and returns these 7,812 bytes (`signature_bytes`).
- `sign_run`: the signer of the specification as the randomizer search followed by the FORS
  signature and `signLayers`.
- `honest_counter_spec`, `mwc_new_spec` and `keyRel_seedsOf`: `honest_counter` is the rule
  `honestRule`, `MessageWithContext::new` gives the message with its context of the
  specification, and a built key holds the seeds `seedsOf`.
- `sign_eq`: `sign_choosing` after `MessageWithContext::new` accepted the context: the
  randomizer search (`randomizer_spec`), then `sign_found`, for every counter rule whose calls are
  `honest_counter`.
- `signingKey_sign_eq`: `sign` returns `Err(ContextTooLong)` for a context of more than 255 bytes
  (`signingKey_sign_contextTooLong`) and otherwise is `Ok` of the result of `sign_choosing` with
  a closure that calls `honest_counter` (`signingKey_sign_accepted`, `sign_closure_call`), which
  `sign_eq` gives.
-/

namespace Refinement

open Aeneas Aeneas.Std Result ControlFlow
open Refinement.Bytes
open BonsaiSpec.Scheme BonsaiProof.Scheme BonsaiProof.Scheme.SpecLemmas BonsaiProof.Generic
open zpq_blake2_160

/-! ## The signature after the randomizer -/

/-- `SIGNATURE_BYTES` evaluates to 7,812 without overflow. -/
theorem signature_bytes : params.SIGNATURE_BYTES = ok 7812#usize := by
  apply eq_ok_of_spec
  simp only [global_simps]
  step*

/-- `SigningKey::sign_choosing` after an accepted randomizer `r` with the digest `D`: it returns
the randomizer, the FORS proofs of `forsSign` and the three layers of `signLayers`, in order, or
panics when a one-time counter search is exhausted. -/
theorem sign_found {T0 : Type}
    (inst : core.ops.function.Fn T0 (Usize × Bool × U32) Bool) (sum_ok : T0)
    (hacc : ∀ layer clear sum,
      inst.call sum_ok (layer, clear, sum) ⦃ b => b = honestRule clear sum.val ⦄)
    (signer : sign.SigningKey) (k : Seeds) (hsk : KeyRel signer k)
    (hpk : ofList (signer.public_key.val.take 20) = k.S.toArray) (htop : TopLevels signer k)
    (mwc : hash.MessageWithContext) (stopwatch : trace.NoClock) (timing : trace.SignTrace)
    (r : Std.Array U8 20#usize) (digest : hash.MessageDigest) (tries : U32)
    (heq : sign.SigningKey.randomizer signer mwc = ok (r, digest, tries))
    (D : Vector UInt8 64) (hd : DigestRel digest D)
    (hJ : acceptsPosition k.mode (positionJ D) = true) :
    match signLayers k (positionJ D)
      (forsSign Hashes.blake2 k (position 0 (positionJ D)) (forsIndices D)).run.1 with
    | none =>
      sign.SigningKey.sign_choosing inst signer mwc sum_ok stopwatch timing = fail .panic
    | some (l0, l1, l2) =>
      ∃ out sw t,
        sign.SigningKey.sign_choosing inst signer mwc sum_ok stopwatch timing = ok (out, sw, t) ∧
        ofArray out = (node r).toArray ++
          (forsSign Hashes.blake2 k (position 0 (positionJ D))
            (forsIndices D)).run.2.toArray.flatMap ForsProof.encode ++
          l0.encode ++ l1.encode ++ l2.encode := by
  obtain ⟨hfl, hg, hidx⟩ := hd
  obtain ⟨v, hv, hvval, hvlen⟩ := exists_ok_of_spec
    (alloc.vec.from_elem_global_spec core.clone.CloneU8 0#u8 7812#usize rfl)
  have hvs : v.slice.length = 7812 := hvlen
  have hr20 : r.to_slice.length = 20 := by simp
  obtain ⟨⟨out1, append_back⟩, happ, hout1, hw1⟩ := exists_ok_of_spec
    (append_spec v.slice r.to_slice (by rw [hr20, hvs]; decide))
  obtain ⟨⟨signed, out2, fors_back⟩, hfors, hsigned, hout2, wF, hwFlen, hwF, hwFb⟩ :=
    exists_ok_of_spec (fors_sign_spec signer k hsk digest (forsIndices D)
      (fun t ht => by rw [hfl t ht]; simp [forsIndices])
      (fun t ht => by
        have := bits_lt D.toArray (10 * t) 10
        simpa [forsIndices] using this)
      out1 (by rw [hout1, hvs, hr20]; decide))
  rw [hidx] at hsigned hwFb
  have hout2' : out2.length = 3832 := by rw [hout2, hout1, hvs, hr20]
  have hloop := sign_layers_spec inst sum_ok hacc signer k hsk hpk htop (positionJ D) hJ
    fors_back () timing.wots_search_ns timing.wots_tries timing.wots_chains_ns
    timing.lower_trees timing.paths_ns out2 signed digest.index hidx wF hwF hout2'
  rw [hsigned] at hloop
  have hlen3 : (Std.Array.to_slice params.HEIGHTS).len = 3#usize := by
    apply UScalar.eq_of_val_eq
    simp
  unfold sign.SigningKey.sign_choosing
  simp only [heq, bind_ok, uncurry_apply_pair, stopwatch_lap, signature_bytes, hv, zeroizing_new,
    zeroizing_deref_mut, alloc.vec.Vec.as_mut_slice, alloc.vec.Vec.deref_mut, lift, happ, hfors,
    hlen3]
  cases hsl : signLayers k (positionJ D)
      (forsSign Hashes.blake2 k (position 0 (positionJ D)) (forsIndices D)).run.1 with
  | none =>
    rw [hsl] at hloop
    simp only at hloop ⊢
    simp [hloop]
  | some ls =>
    obtain ⟨l0, l1, l2⟩ := ls
    rw [hsl] at hloop
    obtain ⟨sw, a4, a5, a6, a7, n', out3, bk, hl, hz, wl, hwllen, hbk, hwlb⟩ := hloop
    simp only [hl, bind_ok, uncurry_apply_pair]
    have hbklen : bk.length = out1.length := by
      show bk.val.length = out1.length
      rw [hbk, List.length_append, hwFlen, hwllen, hout1, hvs, hr20]
    have hfinal : (append_back bk).val = r.val ++ (wF ++ wl) := by
      rw [hw1 bk hbklen, hbk, Std.Array.val_to_slice]
    have hdv : (alloc.vec.Vec.deref ({ slice := append_back bk } : alloc.vec.Vec U8)).val =
        (append_back bk).val := by
      simp only [alloc.vec.Vec.deref, Slice.from_val]
      rfl
    have hs2 : (alloc.vec.Vec.deref ({ slice := append_back bk } : alloc.vec.Vec U8)).length =
        (7812#usize).val := by
      show (alloc.vec.Vec.deref ({ slice := append_back bk } : alloc.vec.Vec U8)).val.length =
        7812
      rw [hdv, hfinal, List.length_append, List.length_append, hwFlen, hwllen]
      simp
    have hempty : core.slice.Slice.is_empty out3 = ok true := by
      simp [core.slice.Slice.is_empty, hz]
    simp only [hempty, massert, bind_ok, zeroizing_deref, alloc.vec.Vec.as_slice,
      core.array.TryFromArrayCopySlice.try_from, hs2, ↓reduceDIte, ↓reduceIte,
      core.result.Result.unwrap]
    refine ⟨_, _, _, rfl, ?_⟩
    rw [ofArray, Std.Array.from_val, hdv, hfinal, ofList_append, ofList_append, hwFb, hwlb,
      ofList_node]
    simp only [Array.append_assoc]


/-! ## The signer -/

/-- The signer of the specification, for a context that has an encoding `M'` with the message:
the randomizer search, then the FORS signature and the three layers at the position of the
digest. An exhausted search is the error `counterExhausted`. -/
theorem sign_run (sk : SecretKey) (ctx M M' : Bytes) (hM' : messageWithContext ctx M = some M') :
    BonsaiSpec.Concrete.sign sk ctx M =
      match (findRandomizer Hashes.blake2 sk M').run with
      | none => .error .counterExhausted
      | some (_, R, D) =>
        match signLayers sk.toSeeds (positionJ D)
          (forsSign Hashes.blake2 sk.toSeeds (position 0 (positionJ D)) (forsIndices D)).run.1 with
        | none => .error .counterExhausted
        | some (l0, l1, l2) =>
          .ok { R, fors := (forsSign Hashes.blake2 sk.toSeeds (position 0 (positionJ D))
            (forsIndices D)).run.2, layer0 := l0, layer1 := l1, layer2 := l2 } := by
  unfold BonsaiSpec.Concrete.sign BonsaiSpec.Scheme.sign signDetail signLayers
  rw [hM']
  unfold signMessageWithContext
  simp only [Bind.bind, Pure.pure, Id.run]
  generalize findRandomizer Hashes.blake2 sk M' = fr
  cases fr with
  | none => rfl
  | some x =>
    obtain ⟨rc, R, D⟩ := x
    simp only
    generalize forsSign Hashes.blake2 sk.toSeeds (position 0 (positionJ D)) (forsIndices D) = fs
    obtain ⟨V0, fors⟩ := fs
    simp only
    generalize xmssSign Hashes.blake2 sk.toSeeds (position 0 (positionJ D)) V0 = x0
    cases x0 with
    | none => rfl
    | some x =>
      obtain ⟨layer0, V1⟩ := x
      simp only
      generalize xmssSign Hashes.blake2 sk.toSeeds (position 1 (position 0 (positionJ D)).tree)
        V1 = x1
      cases x1 with
      | none => rfl
      | some x =>
        obtain ⟨layer1, V2⟩ := x
        simp only
        generalize xmssSign Hashes.blake2 sk.toSeeds
          (position 2 (position 1 (position 0 (positionJ D)).tree).tree) V2 = x2
        cases x2 with
        | none => rfl
        | some x => rfl

/-- A key whose hashes are `Hashes::new` of its public seed holds the seeds `seedsOf`. -/
theorem keyRel_seedsOf (signer : sign.SigningKey)
    (h : hash.Hashes.new signer.hashes.pk_seed = ok signer.hashes) :
    KeyRel signer (seedsOf signer) := by
  have hs := Refinement.Hashes.new_spec signer.hashes.pk_seed
  rw [h, WP.spec_ok] at hs
  exact ⟨hs, rfl, rfl, rfl⟩

/-- `honest_counter` is the rule of an honest signer. -/
theorem honest_counter_spec (layer : Usize) (clear : Bool) (sum : U32) :
    sign.honest_counter layer clear sum = ok (honestRule clear sum.val) := by
  unfold sign.honest_counter
  simp only [global_simps]
  cases clear
  · simp [honestRule]
  · by_cases h : sum = 232#u32
    · simp [honestRule, h]
    · have : sum.val ≠ 232 := fun e => h (by scalar_tac)
      simp [honestRule, h, this]

/-- The bytes of a Rust message with its context, made by `MessageWithContext::new`, are the
message with its context of the specification. -/
theorem mwc_new_spec (context message : Slice U8) (mwc : hash.MessageWithContext)
    (h : hash.MessageWithContext.new context message = ok (some mwc)) :
    messageWithContext (ofSlice context) (ofSlice message) = some (mwcBytes mwc) := by
  unfold hash.MessageWithContext.new at h
  by_cases hc : context.length ≤ 255
  · simp only [hc, ↓reduceIte, ok.injEq, Option.some.injEq] at h
    subst h
    rw [mwcBytes_new]
    exact messageWithContext_some _ _ (by simpa using hc)
  · simp [hc] at h

/-- `SigningKey::sign_choosing` on a message that `MessageWithContext::new` accepted returns the
encoding of the specification's signature, or panics when the specification's counter search is
exhausted, for every counter rule that computes `honest_counter`. -/
theorem sign_eq {T0 : Type} (inst : core.ops.function.Fn T0 (Usize × Bool × U32) Bool)
    (sum_ok : T0)
    (hcall : ∀ layer clear sum,
      inst.call sum_ok (layer, clear, sum) = sign.honest_counter layer clear sum)
    (key : sign.SigningKey) (message context : Slice U8) (mwc : hash.MessageWithContext)
    (stopwatch : trace.NoClock) (timing : trace.SignTrace)
    (hnew : hash.Hashes.new key.hashes.pk_seed = ok key.hashes)
    (hseed : nodeAt (ofArray key.public_key) 0 = node key.hashes.pk_seed)
    (htree : ∃ workers stopwatch0 timings stopwatch1,
      sign.SigningKey.tree { key with top := alloc.vec.Vec.new _ }
        { layer := 2#usize, tree := 0#u32, leaf := 0#u32 } workers stopwatch0 =
        ok ((key.top, timings), stopwatch1))
    (hmwc : hash.MessageWithContext.new context message = ok (some mwc)) :
    match BonsaiSpec.Concrete.sign (secretKeyOf key) (ofSlice context) (ofSlice message) with
    | .ok σ =>
      ∃ signature stopwatch' timing',
        sign.SigningKey.sign_choosing inst key mwc sum_ok stopwatch timing =
          ok (signature, stopwatch', timing') ∧
        ofArray signature = σ.encode
    | .error e =>
      e = .counterExhausted ∧
      sign.SigningKey.sign_choosing inst key mwc sum_ok stopwatch timing = fail .panic := by
  have hacc : ∀ layer clear sum,
      inst.call sum_ok (layer, clear, sum) ⦃ b => b = honestRule clear sum.val ⦄ := by
    intro layer clear sum
    rw [hcall, honest_counter_spec]
    exact (WP.spec_ok _).mpr rfl
  have hsk := keyRel_seedsOf key hnew
  have hrel : SkRel key (secretKeyOf key) := by
    refine ⟨hsk, ?_⟩
    simp only [pkOf, SecretKey.publicKey, secretKeyOf, seedsOf, hseed]
  have hpk : ofList (key.public_key.val.take 20) = (seedsOf key).S.toArray := by
    rw [← pkOf_S]
    show (nodeAt (ofArray key.public_key) 0).toArray = _
    rw [hseed]
    rfl
  have htop : TopLevels key (seedsOf key) := by
    obtain ⟨workers, sw0, tt, sw1, ht⟩ := htree
    have hsk' : KeyRel { key with top := alloc.vec.Vec.new _ } (seedsOf key) :=
      keyRel_seedsOf { key with top := alloc.vec.Vec.new _ } hnew
    have h := tree_spec { key with top := alloc.vec.Vec.new _ } (seedsOf key) hsk' hpk
      { layer := 2#usize, tree := 0#u32, leaf := 0#u32 } (by decide) workers sw0
    rw [ht, WP.spec_ok] at h
    exact h
  obtain ⟨hsome, hnone⟩ := randomizer_spec key (secretKeyOf key) hrel mwc
  rw [sign_run (secretKeyOf key) _ _ _ (mwc_new_spec context message mwc hmwc)]
  cases hfr : (findRandomizer Hashes.blake2 (secretKeyOf key) (mwcBytes mwc)).run with
  | none =>
    refine ⟨rfl, ?_⟩
    unfold sign.SigningKey.sign_choosing
    simp [hnone hfr]
  | some x =>
    obtain ⟨c, R, D⟩ := x
    obtain ⟨r, digest, tries, heq, hr, hd⟩ := hsome c R D hfr
    obtain ⟨-, -, hJ⟩ := findRandomizer_eq_some Hashes.blake2 _ _ c R D hfr
    subst hr
    have hf := sign_found inst sum_ok hacc key (seedsOf key) hsk hpk htop mwc stopwatch timing r
      digest tries heq D hd hJ
    simp only
    cases hsl : signLayers (seedsOf key) (positionJ D)
        (forsSign Hashes.blake2 (seedsOf key) (position 0 (positionJ D))
          (forsIndices D)).run.1 with
    | none =>
      rw [hsl] at hf
      have hsl' : signLayers (secretKeyOf key).toSeeds (positionJ D)
          (forsSign Hashes.blake2 (secretKeyOf key).toSeeds (position 0 (positionJ D))
            (forsIndices D)).run.1 = none := hsl
      rw [hsl']
      exact ⟨rfl, hf⟩
    | some ls =>
      obtain ⟨l0, l1, l2⟩ := ls
      rw [hsl] at hf
      have hsl' : signLayers (secretKeyOf key).toSeeds (positionJ D)
          (forsSign Hashes.blake2 (secretKeyOf key).toSeeds (position 0 (positionJ D))
            (forsIndices D)).run.1 = some (l0, l1, l2) := hsl
      rw [hsl']
      obtain ⟨out, sw, t, hrun, hbytes⟩ := hf
      refine ⟨out, sw, t, hrun, ?_⟩
      rw [hbytes]
      rfl


/-! ## `SigningKey::sign` -/

/-- The closure that `SigningKey::sign` passes to `sign_choosing` calls `honest_counter`. -/
theorem sign_closure_call (layer : Usize) (clear : Bool) (sum : U32) :
    sign.SigningKey.sign.closure.Insts.CoreOpsFunctionFnTupleUsizeBoolU32Bool.call ()
        (layer, clear, sum) =
      sign.honest_counter layer clear sum := rfl

/-- `SigningKey::sign` with a context of more than 255 bytes returns `Err(ContextTooLong)`. -/
theorem signingKey_sign_contextTooLong (key : sign.SigningKey) (message context : Slice U8)
    (h : 255 < context.length) :
    sign.SigningKey.sign key message context = ok (.Err sign.Error.ContextTooLong) := by
  have h' : ¬ context.length ≤ 255 := by omega
  simp [sign.SigningKey.sign, hash.MessageWithContext.new, h', core.option.Option.ok_or,
    core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame.from]

/-- `SigningKey::sign` with an accepted context is `Ok` of the signature that `sign_choosing`
returns with the closure that calls `honest_counter`. -/
theorem signingKey_sign_accepted (key : sign.SigningKey) (message context : Slice U8)
    (mwc : hash.MessageWithContext)
    (h : hash.MessageWithContext.new context message = ok (some mwc)) :
    ∃ timing, sign.SigningKey.sign key message context =
      (do
        let (a, _, _) ← sign.SigningKey.sign_choosing
          sign.SigningKey.sign.closure.Insts.CoreOpsFunctionFnTupleUsizeBoolU32Bool
          key mwc () () timing
        ok (core.result.Result.Ok a)) := by
  simp only [sign.SigningKey.sign, h, core.option.Option.ok_or,
    core.result.Result.Insts.CoreOpsTry.branch, trace.NoClock.off]
  unfold trace.SignTrace.Insts.CoreDefaultDefault.default
  simp [trace.Nanos.Insts.CoreDefaultDefault.default, core.default.DefaultArray.default,
    trace.TreeTrace.Insts.CoreDefaultDefault.default]
  exact ⟨_, rfl⟩

/-- `SigningKey::sign` returns the encoding of the specification's signature, returns
`Err(ContextTooLong)` when the specification refuses the context, and panics when the
specification's counter search is exhausted: the statement `SignRefines` of
`Refinement/Theorems.lean`, written out. -/
theorem signingKey_sign_eq (key : sign.SigningKey) (message context : Slice U8)
    (hnew : hash.Hashes.new key.hashes.pk_seed = ok key.hashes)
    (hseed : nodeAt (ofArray key.public_key) 0 = node key.hashes.pk_seed)
    (htree : ∃ workers stopwatch0 timings stopwatch1,
      sign.SigningKey.tree { key with top := alloc.vec.Vec.new _ }
        { layer := 2#usize, tree := 0#u32, leaf := 0#u32 } workers stopwatch0 =
        ok ((key.top, timings), stopwatch1)) :
    match BonsaiSpec.Concrete.sign (secretKeyOf key) (ofSlice context) (ofSlice message) with
    | .ok σ =>
      ∃ signature,
        sign.SigningKey.sign key message context = ok (.Ok signature) ∧
        ofArray signature = σ.encode
    | .error .contextTooLong =>
      sign.SigningKey.sign key message context = ok (.Err sign.Error.ContextTooLong)
    | .error .counterExhausted =>
      sign.SigningKey.sign key message context = fail .panic := by
  by_cases hc : context.length ≤ 255
  · obtain ⟨mwc, hmwc⟩ : ∃ mwc, hash.MessageWithContext.new context message = ok (some mwc) := by
      simp [hash.MessageWithContext.new, hc]
    obtain ⟨timing, hsign⟩ := signingKey_sign_accepted key message context mwc hmwc
    have h := sign_eq sign.SigningKey.sign.closure.Insts.CoreOpsFunctionFnTupleUsizeBoolU32Bool ()
      sign_closure_call key message context mwc () timing hnew hseed htree hmwc
    rw [hsign]
    cases hspec : BonsaiSpec.Concrete.sign (secretKeyOf key) (ofSlice context) (ofSlice message)
      with
    | ok σ =>
      rw [hspec] at h
      obtain ⟨signature, sw, t, hrun, henc⟩ := h
      exact ⟨signature, by simp [hrun], henc⟩
    | error e =>
      rw [hspec] at h
      obtain ⟨rfl, hrun⟩ := h
      simp [hrun]
  · have hspec : BonsaiSpec.Concrete.sign (secretKeyOf key) (ofSlice context) (ofSlice message) =
        .error .contextTooLong :=
      (sign_eq_contextTooLong Hashes.blake2 _ _ _).mpr (by rw [size_ofSlice]; omega)
    rw [hspec]
    exact signingKey_sign_contextTooLong key message context (by omega)

end Refinement
