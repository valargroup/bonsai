import BonsaiProof.ROM.Deferred
import BonsaiProof.ROM.Disclosure
import BonsaiProof.ROM.HiddenQueries
import BonsaiProof.ROM.Exhaustion
import BonsaiProof.ROM.SecretCalls

/-!
# The bound on queries with a hidden honest payload

The two statements on the hidden inputs (R2), in both key modes, and their joint form.

- `prEvent_hidEvent_tail_le`: after the seed derivations, with SK.seed the first 20 bytes of a
  uniform answer, the event `HidEvent` has probability at most `q / 2^160`. The chain is:
  random oracle, faithful game (until a conflict), masked game (until a conflict), where the event
  is a conflict (`conflict_of_hidEvent`); then the deferred game and the fill, where a
  conflict has probability at most `q / 2^160` (`prEvent_mask_conflict_le`).
- `prEvent_hidEvent_directRunL_le`: on the run of the direct finish, at most
  `q / 2^160 + q / 2^320`. The second summand is the loss of the hop for `K`.
- `prEvent_hiddenQueried_le`: the two events of `BonsaiProof/ROM/HiddenQueries.lean` together have
  probability at most `q / 2^160 + q / 2^320 + 1 / 2^1496310`.
- `hiddenChainBound` and `unrevealedQueryBound`: the two statements on the hidden inputs.
- `prEvent_hiddenWin_le`: the joint bound on the winning events. The finishes bound these events
  together with a query keyed by SK.prf, at the same cost
  (`prEvent_hiddenWin_or_prfQueried_le`, `BonsaiProof/ROM/HiddenPrfBound.lean`).
-/

open OracleSpec OracleComp ENNReal

namespace BonsaiProof.ROM

open BonsaiSpec.Scheme BonsaiSpec.Security.Oracle BonsaiSpec.Security.Games BonsaiProof.Scheme
  BonsaiProof.StandardModel
open BonsaiProof.Scheme.Encodings (zeroNode)

/- The list of all positions has `2^32` entries. No proof here evaluates it. -/
attribute [local irreducible] allPositions

variable {mode : Mode} {A : Adversary} {q qs : ℕ}

/-! ## After the seed derivations -/

/-- For a fixed SK.seed `s`: the event in the run of the random oracle is at most a conflict in
the masked game, on the experiment over cell operations with SK.seed zero. -/
theorem prEvent_hidEvent_le_mask (mode : Mode) (A : Adversary) (Kl : Vector UInt8 40)
    (S s prf : Node) {c₀ : hashSpec.QueryCache}
    (h₀ : ∀ A X, c₀ (.blake2s noPersonalization (fBytes S A X)) = none) :
    Pr{let z ← (simulateQ logImplQ (bodyH ownedHashes
        (keyGenTail (ownedHashes .keyGen) mode S s prf) A Kl S)).run (c₀, [])}[
        HidEvent z.1 z.2.1 z.2.2] ≤
      Pr{let z ← (simulateQ (labImpl S maskOps) (labBody mode A Kl S zeroNode prf)).run
          ((c₀, ∅, fun _ => false), [])}[LabConflict S s z.2.1.1 z.2.1.2.1] := by
  have h1 := prEvent_logImplQ_le_faith S s
    (bodyH ownedHashes (keyGenTail (ownedHashes .keyGen) mode S s prf) A Kl S)
    (fun A _ => h₀ A s) fun z => HidEvent z.1 z.2.1 z.2.2
  rw [simulateQ_noPost_bodyH, ← simulateQ_faith_labBody] at h1
  have h2 := prEvent_faith_le_mask S s (labBody mode A Kl S s prf)
    ((c₀, ∅, fun _ => false), []) fun z =>
      HidEvent z.1 (faithMerge S s z.2).1 (faithMerge S s z.2).2 ∨ LabConflict S s z.2.1.1 z.2.1.2.1
  rw [simulateQ_dropCells_labBody] at h2
  refine h1.trans (h2.trans ?_)
  refine (prEvent_mono_of_support _ _ (fun z => LabConflict S s z.2.1.1 z.2.1.2.1)
    fun z hz h => ?_).trans ?_
  · rcases h with (h | h) | h
    · exact conflict_of_hidEvent S s prf mode A Kl c₀ hz h
    · exact h
    · exact h
  · rw [labBody_seed mode A Kl S s zeroNode prf]
    exact (prEvent_run_map_state (labImpl S maskOps) _ _ _
      fun st => LabConflict S s st.1.1 st.1.2.1).le

/-- **After the seed derivations**, with SK.seed the first 20 bytes of 64 uniform bytes: a query
with a hidden honest payload has probability at most `q / 2^160`. -/
theorem prEvent_hidEvent_tail_le (hA : A.QueryBound q qs) (mode : Mode) (Kl : Vector UInt8 40)
    (S prf : Node) {c₀ : hashSpec.QueryCache}
    (h₀ : ∀ A X, c₀ (.blake2s noPersonalization (fBytes S A X)) = none) :
    Pr{let a ← ($ᵗ Vector UInt8 64 : ProbComp (Vector UInt8 64))
       let z ← (simulateQ logImplQ (bodyH ownedHashes
        (keyGenTail (ownedHashes .keyGen) mode S (first20 a) prf) A Kl S)).run (c₀, [])}[
        HidEvent z.1 z.2.1 z.2.2] ≤ q / 2 ^ 160 := by
  have hmono := prEvent_bind_le_add_of_forall_le' ($ᵗ Vector UInt8 64 : ProbComp _)
    (fun a => (simulateQ logImplQ (bodyH ownedHashes
      (keyGenTail (ownedHashes .keyGen) mode S (first20 a) prf) A Kl S)).run (c₀, []))
    (fun _ => (simulateQ (labImpl S maskOps) (labBody mode A Kl S zeroNode prf)).run
      ((c₀, ∅, fun _ => false), []))
    (fun _ => (pure () : ProbComp Unit))
    (fun _ z => HidEvent z.1 z.2.1 z.2.2)
    (fun a z => LabConflict S (first20 a) z.2.1.1 z.2.1.2.1) (fun _ _ => False)
    fun a => (prEvent_hidEvent_le_mask mode A Kl S (first20 a) prf h₀).trans le_self_add
  have hle := prEvent_mask_conflict_le S
    (ms := first20 <$> ($ᵗ Vector UInt8 64 : ProbComp (Vector UInt8 64))) prEvent_first20_map_le
    (isQueryBoundP_labBody hA mode Kl S zeroNode prf) h₀
  have hzero := prEvent_eq_zero_of_forall_not
    (($ᵗ Vector UInt8 64 : ProbComp (Vector UInt8 64)) >>= fun _ => (pure () : ProbComp Unit))
    (fun _ => False) fun _ => id
  simp only [prEvent_norm] at hmono hle hzero ⊢
  rw [hzero, add_zero] at hmono
  exact hmono.trans hle

/-! ## The oblivious run for `K` -/

/-- The main cache after the seed derivations, the parameter hash, holds no call of F. -/
theorem paramCache_F (h : Vector UInt8 64) (S : Node) (A : Address) (X : Node) :
    ((∅ : hashSpec.QueryCache).cacheQuery Call.paramHash.point h)
      (.blake2s noPersonalization (fBytes S A X)) =
      none :=
  paramCache_apply_of_ne h fun e => by cases e

/-- In the oblivious run for `K`, a query with a hidden honest payload has probability at most
`q / 2^160`. -/
theorem prEvent_hidEvent_oblBody_le (hA : A.QueryBound q qs) (mode : Mode)
    (Kl : Vector UInt8 40) (S : Node) :
    Pr{let z ← (simulateQ (oblImpl key40Class) (oblBody mode A Kl S)).run (∅, ∅, [])}[
        HidEvent z.1 z.2.1 z.2.2.2] ≤ q / 2 ^ 160 := by
  obtain ⟨side, hrun⟩ := run_oblImpl_oblBody mode A Kl S
  rw [hrun]
  refine prEvent_bind_le_of_forall_le _ _ _ fun h => ?_
  have hb := prEvent_bind_le_of_forall_le ($ᵗ Vector UInt8 64 : ProbComp (Vector UInt8 64))
    (fun b => ($ᵗ Vector UInt8 64 : ProbComp (Vector UInt8 64)) >>= fun a =>
      (simulateQ (oblImpl key40Class) (bodyH ownedHashes
        (keyGenTail (ownedHashes .keyGen) mode S (first20 a) (first20 b)) A Kl S)).run
        ((∅ : hashSpec.QueryCache).cacheQuery Call.paramHash.point h, side h a b, []))
    (fun z => HidEvent z.1 z.2.1 z.2.2.2) (ε := q / 2 ^ 160)
    fun b => by
      have ht := prEvent_hidEvent_tail_le hA mode Kl S (first20 b)
        (c₀ := (∅ : hashSpec.QueryCache).cacheQuery Call.paramHash.point h)
        (fun A X => paramCache_F h S A X)
      simp only [run_oblImpl_tail]
      simp only [prEvent_norm] at ht ⊢
      exact ht
  have hsw := prEvent_bind_bind_swap ($ᵗ Vector UInt8 64 : ProbComp (Vector UInt8 64))
    ($ᵗ Vector UInt8 64 : ProbComp (Vector UInt8 64)) fun a b =>
      (fun z => HidEvent z.1 z.2.1 z.2.2.2) <$>
        (simulateQ (oblImpl key40Class) (bodyH ownedHashes
          (keyGenTail (ownedHashes .keyGen) mode S (first20 a) (first20 b)) A Kl S)).run
          ((∅ : hashSpec.QueryCache).cacheQuery Call.paramHash.point h, side h a b, [])
  simp only [prEvent_norm] at hb hsw ⊢
  rw [hsw]
  exact hb

/-! ## The event does not read the points keyed by 40-byte keys -/

/-- `HidEvent` depends on the cache only off the points keyed by 40-byte keys. -/
theorem hidEvent_congr {t : Transcript} {c c' : hashSpec.QueryCache} {l : List Point}
    (h : ∀ x, (∀ K person i, x ≠ .blake2bKey40 K person i) → c' x = c x) :
    HidEvent t c' l → HidEvent t c l := by
  have htab : ∀ x, (∀ K person i, x ≠ .blake2bKey40 K person i) →
      tableOf c' x = tableOf c x := fun x hx =>
    congrArg (fun o : Option x.Out => o.getD (zeroOut x)) (h x hx)
  have hsim : Sim (Hashes.ofTable (tableOf c)) (Hashes.ofTable (tableOf c')) t.sk.toSeeds
      t.sk.toSeeds := sim_of_off40 htab _
  have hF : ∀ person i, c' (.blake2s person i) = c (.blake2s person i) :=
    fun _ _ => h _ fun _ _ _ e => by cases e
  have hcv : ∀ p i a, Honest.chainValue (Hashes.ofTable (tableOf c')) t.sk.toSeeds p i a =
      Honest.chainValue (Hashes.ofTable (tableOf c)) t.sk.toSeeds p i a := fun p i a =>
    congrArg Id.run (hsim.otsChainValue_eq p i a)
  have hfs : ∀ p x, Honest.forsSecret (Hashes.ofTable (tableOf c')) t.sk.toSeeds p x =
      Honest.forsSecret (Hashes.ofTable (tableOf c)) t.sk.toSeeds p x := fun p x =>
    congrArg Id.run (hsim.forsSecret_eq p x)
  have hcnt : ∀ p, Honest.counter (Hashes.ofTable (tableOf c')) t.sk.toSeeds p =
      Honest.counter (Hashes.ofTable (tableOf c)) t.sk.toSeeds p := by
    intro p
    have h1 : Honest.signedNode (Hashes.ofTable (tableOf c')) t.sk.toSeeds p =
        Honest.signedNode (Hashes.ofTable (tableOf c)) t.sk.toSeeds p :=
      congrArg Id.run (hsim.signedNode_eq p)
    unfold Honest.counter
    rw [h1]
    exact congrArg Id.run (hsim.otsCounter_eq p _)
  have hmd : ∀ R M, messageDigest (Hashes.ofTable (tableOf c')) R t.sk.publicKey M =
      messageDigest (Hashes.ofTable (tableOf c)) R t.sk.publicKey M := fun R M =>
    hsim.messageDigest_eq R t.sk.root M
  have hsd : signedDigests (Hashes.ofTable (tableOf c')) t.sk.publicKey t.signedList =
      signedDigests (Hashes.ofTable (tableOf c)) t.sk.publicKey t.signedList := by
    simp only [signedDigests, hmd]
  have hset : Settled (Hashes.ofTable (tableOf c')) t.sk.toSeeds t.sk.publicKey t.signedList →
      Settled (Hashes.ofTable (tableOf c)) t.sk.toSeeds t.sk.publicKey t.signedList :=
    fun hs e he hn =>
    (congrArg Id.run (hsim.findRandomizer_eq t.sk.publicKey.root e.1)).symm.trans (hs e he hn)
  rintro (⟨p, i, a, cnt, d, h1, h2, h3, h4, h5⟩ | ⟨hs, J, tr, x, h1, h2, h3, h4⟩)
  · refine .inl ⟨p, i, a, cnt, d, (hcnt p).symm.trans h1, h2, ?_, ?_, fun j hj => ?_⟩
    · rw [← hcv]
      exact h3
    · rw [← hF]
      exact h4
    · rw [← hF, ← hcv]
      exact h5 j hj
  · refine .inr ⟨hset hs, J, tr, x, h1, ?_, ?_, ?_⟩
    · rw [← hsd]
      exact h2
    · rw [← hfs]
      exact h3
    · rw [← hF]
      exact h4

/-- **The run of the direct finish.** A query with a hidden honest payload has probability at most
`q / 2^160 + q / 2^320`. -/
theorem prEvent_hidEvent_directRunL_le (hA : A.QueryBound q qs) (mode : Mode) :
    Pr{let z ← directRunL mode A}[HidEvent z.1 z.2.1 z.2.2] ≤ q / 2 ^ 160 + q / 2 ^ 320 := by
  have hbody : ∀ K S, Pr{let z ← (simulateQ logImplQ (directBody mode A K S)).run (∅, [])}[
        HidEvent z.1 z.2.1 z.2.2] ≤
      q / 2 ^ 160 +
        Pr{let z ← (simulateQ (oblImpl key40Class) (oblBody mode A K S)).run (∅, ∅, [])}[
          SecretQueried key40Class K z.2.2.2] := by
    intro K S
    rw [instrumentedBody_eq_bodyH, ← simulateQ_force40_bodyH K K S]
    refine (prEvent_logImplQ_force_le_add key40Class K (oblBody mode A K S) (fun _ _ => rfl)
      fun z => HidEvent z.1 z.2.1 z.2.2).trans (add_le_add ?_ le_rfl)
    refine (prEvent_mono _ _ _ fun z hz => ?_).trans (prEvent_hidEvent_oblBody_le hA mode K S)
    refine hidEvent_congr (fun x hx => ?_) hz
    have hsec : key40Class.sec x ≠ some K := by
      cases x with
      | blake2bKey40 K' person i => exact (hx K' person i rfl).elim
      | _ => exact fun e => by cases e
    exact (mergeCache_apply key40Class K z.2.1 z.2.2.1 x).trans
      (ite_eq_right_of_eq_false _ _ (eq_false hsec))
  -- add the draws of `S` and `K`
  have hS : ∀ K, Pr{let S ← ($ᵗ Node : ProbComp Node)
                    let z ← (simulateQ logImplQ (directBody mode A K S)).run (∅, [])}[
                      HidEvent z.1 z.2.1 z.2.2] ≤
      q / 2 ^ 160 +
        Pr{let S ← ($ᵗ Node : ProbComp Node)
           let z ← (simulateQ (oblImpl key40Class) (oblBody mode A K S)).run (∅, ∅, [])}[
          SecretQueried key40Class K z.2.2.2] := fun K =>
    prEvent_bind_le_const_add _ _ _ _ _ (hbody K)
  have hK := prEvent_bind_le_const_add ($ᵗ Vector UInt8 40 : ProbComp (Vector UInt8 40))
    (fun K => ($ᵗ Node : ProbComp Node) >>= fun S =>
      (simulateQ logImplQ (directBody mode A K S)).run (∅, []))
    (fun K => ($ᵗ Node : ProbComp Node) >>= fun S =>
      (simulateQ (oblImpl key40Class) (oblBody mode A K S)).run (∅, ∅, []))
    (fun _ z => HidEvent z.1 z.2.1 z.2.2) (fun K z => SecretQueried key40Class K z.2.2.2)
    fun K => by simpa only [prEvent_norm] using hS K
  have h320 := prEvent_key40_oblBody_le hA mode
  rw [directRunL_eq]
  simp only [prEvent_norm] at hK h320 ⊢
  exact hK.trans (add_le_add le_rfl h320)

/-! ## The two statements on the hidden inputs -/

/-- On the run of the direct finish, the points of the calls that the honest structure evaluates
under the table of the final cache are cached. -/
theorem cached_of_structure {z : Transcript × OwnedCache Owner hashSpec × List Point}
    (hz : z ∈ support (directRunQ mode A)) (J : UInt32) {c : Call}
    (hc : Evaluated (trace (structureAt (Hashes.ofTable (tableOf z.2.1.cache)).logging
      z.1.sk.toSeeds J)) c) : z.2.1.cache c.point ≠ none := by
  have hz' := mem_support_directRun_of_directRunQ hz
  obtain ⟨o, -, hlog⟩ := honest_owner_of_evaluated hz' (tableOf_agrees _) J hc
  exact Option.isSome_iff_ne_none.mp (logged_of_mem_support_run _ logged_empty hz' _ hlog)

/-- A query for a hidden chain value is a query with a hidden honest payload. -/
theorem hidEvent_of_hiddenChainQueried
    {z : Transcript × OwnedCache Owner hashSpec × List Point}
    (hz : z ∈ support (directRunQ mode A)) (h : HiddenChainQueried z) :
    HidEvent z.1 z.2.1.cache z.2.2 := by
  obtain ⟨J, ℓ, i, a, c, d, live, hcnt, ha, hmem⟩ := h
  have ha7 := lt_of_lt_of_le ha (digit_le_of_counter hcnt i)
  exact .inl ⟨pathPos J ℓ, i, a, c, d, hcnt, ha, hmem,
    cached_of_structure hz J (otsSecret_evaluated _ _ J ℓ live i), fun j hj =>
    cached_of_structure hz J (path_evaluated _ _ J (.chain ℓ i j (hj.trans ha7) live))⟩

/-- A query for an unrevealed FORS secret is a query with a hidden honest payload, or some
one-time counter search is exhausted. -/
theorem hidEvent_of_unrevealedSecretQueried
    {z : Transcript × OwnedCache Owner hashSpec × List Point}
    (hz : z ∈ support (directRunQ mode A)) (h : UnrevealedSecretQueried z) :
    HidEvent z.1 z.2.1.cache z.2.2 ∨ SomeSearchExhausted z.1.S z.2.1.cache := by
  obtain ⟨J, t, x, hx, hnr, hmem⟩ := h
  have hz' := mem_support_directRun_of_directRunQ hz
  by_cases hset : Settled (Hashes.ofTable (tableOf z.2.1.cache)) z.1.sk.toSeeds z.1.sk.publicKey
      z.1.signedList
  · have hidx : 2 ^ forsHeight * t + x < 18 * 2 ^ forsHeight := by
      have ht := t.isLt
      have h10 : 2 ^ forsHeight = 1024 := rfl
      rw [h10] at hx ⊢
      omega
    exact .inl (.inr ⟨hset, J, t, x, hx, hnr, hmem,
      cached_of_structure hz J (forsSecret_evaluated _ _ J hidx)⟩)
  · right
    unfold Settled at hset
    push Not at hset
    obtain ⟨e, he, hnone, hfr⟩ := hset
    obtain ⟨e₀, he₀, hM', hans⟩ := exists_of_mem_signedList he
    have hsign := (transcriptWith_reads_cache (mem_support_run_transcriptWith hz')).2.1 e₀ he₀
    have hd := signMessageWithContext_of_sign_eq_none hM' hsign (hans.symm.trans hnone)
    rcases exhausted_of_signMessageWithContext_eq_none (tableOf_agrees z.2.1.cache) hd with
      hr | ⟨J, ℓ, hex⟩
    · exact (hfr ((natural_findRandomizer _ _).ofTable_of_ofCache hr (tableOf_agrees _))).elim
    · rw [← (sk_S_mode_of_mem_support hz').1]
      exact ⟨J, ℓ, _, hex⟩

/-- **The hidden-input event on the run with owners.** In both key modes, a query with a hidden
honest payload has probability at most `q / 2^160 + q / 2^320`. -/
theorem prEvent_hidEvent_directRunQ_le (hA : A.QueryBound q qs) (mode : Mode) :
    Pr{let z ← directRunQ mode A}[HidEvent z.1 z.2.1.cache z.2.2] ≤
      q / 2 ^ 160 + q / 2 ^ 320 := by
  have h := prEvent_hidEvent_directRunL_le hA mode
  rw [← map_directRunQ_log, prEvent_map] at h
  exact h

/-- **Hidden chain values** (R2), in both key modes: the adversary and the final verification
query F at a hidden chain value with probability at most `q / 2^160 + q / 2^320`. -/
theorem hiddenChainBound (mode : Mode) :
    HiddenChainBound mode fun q _ => q / 2 ^ 160 + q / 2 ^ 320 := fun _ _ _ _ hA =>
  (prEvent_mono_of_support _ _ _ fun _ hz h => hidEvent_of_hiddenChainQueried hz h).trans
    (prEvent_hidEvent_directRunQ_le hA mode)

/-- Some one-time counter search is exhausted with probability at most `1 / 2^1496310`. -/
theorem prEvent_someSearchExhausted_directRunQ_le (mode : Mode) (A : Adversary) :
    Pr{let z ← directRunQ mode A}[SomeSearchExhausted z.1.S z.2.1.cache] ≤
      1 / 2 ^ exhaustionBits := by
  rw [← prEvent_directRun_eq mode A fun z => SomeSearchExhausted z.1.S z.2.cache]
  exact (prEvent_someSearchExhausted_le mode A _ _).trans searchCount_mul_otsMiss_pow_le

/-- The two hidden-input events, from a bound `η` on the exhausted counter searches. -/
theorem prEvent_hiddenQueried_le_add (hA : A.QueryBound q qs) (mode : Mode) {η : ℝ≥0∞}
    (hη : Pr{let z ← directRunQ mode A}[SomeSearchExhausted z.1.S z.2.1.cache] ≤ η) :
    Pr{let z ← directRunQ mode A}[HiddenChainQueried z ∨ UnrevealedSecretQueried z] ≤
      q / 2 ^ 160 + q / 2 ^ 320 + η := by
  have himp : ∀ z ∈ support (directRunQ mode A), HiddenChainQueried z ∨ UnrevealedSecretQueried z →
      HidEvent z.1 z.2.1.cache z.2.2 ∨ SomeSearchExhausted z.1.S z.2.1.cache := by
    intro z hz h
    rcases h with h | h
    · exact .inl (hidEvent_of_hiddenChainQueried hz h)
    · exact hidEvent_of_unrevealedSecretQueried hz h
  have h₁ := prEvent_mono_of_support (directRunQ mode A)
    (fun z => HiddenChainQueried z ∨ UnrevealedSecretQueried z)
    (fun z => HidEvent z.1 z.2.1.cache z.2.2 ∨ SomeSearchExhausted z.1.S z.2.1.cache) himp
  have h₂ := prEvent_or_le (directRunQ mode A) (fun z => HidEvent z.1 z.2.1.cache z.2.2)
    (fun z => SomeSearchExhausted z.1.S z.2.1.cache)
  exact h₁.trans (h₂.trans (add_le_add (prEvent_hidEvent_directRunQ_le hA mode) hη))

/-- **The two hidden-input events together** (R2), in both key modes: a query for a hidden
chain value or for an unrevealed FORS secret has probability at most
`q / 2^160 + q / 2^320 + 1 / 2^1496310`. Each query is charged once for both classes and for
SK.seed. -/
theorem prEvent_hiddenQueried_le (hA : A.QueryBound q qs) (mode : Mode) :
    Pr{let z ← directRunQ mode A}[HiddenChainQueried z ∨ UnrevealedSecretQueried z] ≤
      q / 2 ^ 160 + q / 2 ^ 320 + 1 / 2 ^ exhaustionBits :=
  prEvent_hiddenQueried_le_add hA mode (prEvent_someSearchExhausted_directRunQ_le mode A)

/-- **Unrevealed FORS secrets** (R2), in both key modes: the adversary and the final
verification query F at an unrevealed FORS secret with probability at most
`q / 2^160 + q / 2^320 + 1 / 2^1496310`. -/
theorem unrevealedQueryBound (mode : Mode) :
    UnrevealedQueryBound mode fun q _ =>
      q / 2 ^ 160 + q / 2 ^ 320 + 1 / 2 ^ exhaustionBits := by
  intro A q qs _ hA
  refine le_trans (prEvent_mono _ _ (fun z => HiddenChainQueried z ∨ UnrevealedSecretQueried z)
    fun z h => Or.inr h) ?_
  exact prEvent_hiddenQueried_le hA mode

/-- **The winning events together**, in both key modes: the adversary wins by a hidden chain
value, or with an unrevealed honest FORS secret, with probability at most
`q / 2^160 + q / 2^320 + 1 / 2^1496310`. -/
theorem prEvent_hiddenWin_le (hA : A.QueryBound q qs) (mode : Mode) :
    Pr{let z ← directRun mode A}[ResidualWin .hiddenChainValue z ∨ UnrevealedWin z] ≤
      q / 2 ^ 160 + q / 2 ^ 320 + 1 / 2 ^ exhaustionBits := by
  have himp : ∀ z ∈ support (directRunQ mode A),
      ResidualWin .hiddenChainValue (z.1, z.2.1) ∨ UnrevealedWin (z.1, z.2.1) →
        HiddenChainQueried z ∨ UnrevealedSecretQueried z := fun z hz h =>
    h.imp (hiddenChainQueried_of_residualWin hz) (unrevealedSecretQueried_of_unrevealedWin hz)
  rw [prEvent_directRun_eq mode A fun z => ResidualWin .hiddenChainValue z ∨ UnrevealedWin z]
  exact (prEvent_mono_of_support (directRunQ mode A) _ _ himp).trans
    (prEvent_hiddenQueried_le hA mode)

end BonsaiProof.ROM
