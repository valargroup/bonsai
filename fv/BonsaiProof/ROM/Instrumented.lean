import BonsaiProof.StandardModel.Bridge
import BonsaiProof.ROM.HonestCollision
import BonsaiProof.ROM.Presample
import BonsaiProof.Scheme.Revealed
import BonsaiProof.Scheme.SpecLemmas

/-!
# The instrumented experiment

`Games.experiment` with the owner of every hash query recorded, and with two honest phases that
the proof may add.

A signing query is a pair of a context and a message, and its answer is the answer of `sign`: a
signature, or the reason why there is none. The transcript keeps the adversary's context and
message, and its signing log `signed` holds every signing query, the refused ones included.

- `Owner` names who issues a hash query: key generation, the phase before the adversary, the
  signing oracle, the adversary, the final verification, the completion phase. The adversary and
  the final verification are the non-honest owners: their queries are the adversary's cost.
- `instrumented mode A pre post` is the experiment over owner-tagged queries
  (`ownedSpec`), returning the transcript. `pre sk` runs after key generation and before the
  adversary, and `post t` runs after the verification of the adversary's output. Both are
  arbitrary computations over the oracles of the experiment; their queries have honest owners.
  Run against `ownedRomImpl`, the final state holds the cache and, for every cache entry, the
  owner of the query that sampled it.
- **Projection.** Erasing the owners gives the experiment with the two phases
  (`erase_instrumented`), and the phases do not change the distribution of the transcript
  (`transcriptWith_evalDistEq`). So the transcript of the instrumented run has the distribution
  of the transcript of `Games.experiment` (`instrumented_transcript_evalDistEq`), and the
  advantage is the probability that it wins (`advantage_eq_prEvent_instrumented`).
- **Consistency.** A win is a forgery under every table that agrees with the final cache, with
  freshness on the pair of the context and the message (`forgery_of_wins_instrumented`), and a
  completion phase written with the specification's functions is settled by the final cache
  (`post_reads_cache`).
- **Valid contexts.** `validContext query` says that the context of a signing query has at most
  255 bytes: the queries that `isSignQuery` counts. The signing oracle answers every other query
  with `.error .contextTooLong` and makes no hash query (`signingOracle_of_not_valid`,
  `ownedSigningOracle_of_not_valid`). On a query with a valid context it runs
  `signMessageWithContext` on the message with its context (`signingOracle_of_some`, with the
  answer `signAnswer`). `validSigned signed` are the entries of a signing log with a valid
  context.
- **Accounting.** From `Adversary.QueryBound A q qs`: the instrumented experiment makes at most
  `q` hash queries with non-honest owners (`isQueryBoundP_instrumented`), and the signing log has
  at most `qs` entries with a valid context
  (`validSigned_length_le_of_mem_support_instrumented`). The refused queries are not limited, so
  the length of `signed` is not bounded by `qs`.
- **The signing log over messages with their contexts.** The scheme hashes M', the message with
  its context. `Transcript.signedList` is the signing log in that form: one entry `(M', answer)`
  for each query with a valid context, with `none` for an exhausted counter search. It has at
  most `qs` entries (`signedList_length_le_of_mem_support_instrumented`), the M' of a winning
  output is not among its messages (`not_mem_signedList_of_wins`), and
  `forgery_of_wins_signedList` is the win as a forgery of `verifySignature` and
  `signMessageWithContext` on M'.
- **The phase before the adversary.** The experiment is its part up to the end of the phase
  `pre` (`instrumentedPrefix`) followed by the rest (`instrumentedSuffix`,
  `instrumented_eq_prefix_bind`). Up to the end of `pre` no hash query has a non-honest owner
  (`isQueryBoundP_instrumentedPrefix`), and the rest makes at most `q`
  (`isQueryBoundP_instrumentedSuffix`). So a point sampled in the phase `pre` has an honest owner.
  A point that is first evaluated in the phase `post` has an honest owner only if no query of the
  adversary or of the verification sampled it before.
-/

open OracleSpec OracleComp ENNReal

namespace BonsaiProof.ROM

open BonsaiSpec.Scheme BonsaiSpec.Security.Oracle BonsaiSpec.Security.Games BonsaiProof.Scheme
  BonsaiProof.StandardModel

/-! ## The experiment with owners -/

/-- Who issues a hash query of the experiment. -/
inductive Owner where
  /-- Key generation. -/
  | keyGen
  /-- The honest phase between key generation and the adversary. -/
  | pre
  /-- The signing oracle, answering a signing query. -/
  | sign
  /-- The adversary's own hash queries. -/
  | adversary
  /-- The verification of the adversary's output. -/
  | verify
  /-- The honest phase after the verification. -/
  | post
  deriving DecidableEq

/-- The honest owners: all but the adversary and the final verification, whose queries are the
adversary's cost (`Adversary.QueryBound`). -/
def Owner.honest : Owner → Bool
  | .adversary => false
  | .verify => false
  | _ => true

/-- The oracles of the instrumented experiment: uniform sampling and owner-tagged hash queries. -/
abbrev ownedGameSpec := unifSpec + ownedSpec Owner hashSpec

/-- The signing oracle of the key `sk`, with the signer's hash queries owned by `Owner.sign`. -/
def ownedSigningOracle (sk : SecretKey) : QueryImpl signSpec (OracleComp ownedGameSpec) :=
  ⟨fun query => tagged .sign (signingOracle sk query)⟩

/-- The adversary's queries in the instrumented experiment: its hash queries get the owner
`Owner.adversary`, and its uniform sampling and signing queries are unchanged. -/
def advTagImpl : QueryImpl (gameSpec + signSpec) (OracleComp (ownedGameSpec + signSpec)) :=
  ⟨fun
    | .inl (.inl n) => liftM ((ownedGameSpec + signSpec).query (.inl (.inl n)))
    | .inl (.inr point) =>
      liftM ((ownedGameSpec + signSpec).query (.inl (.inr (.adversary, point))))
    | .inr query => liftM ((ownedGameSpec + signSpec).query (.inr query))⟩

/-- **The instrumented experiment.** `Games.experiment` with every hash query tagged by its
owner, returning the transcript. The honest phase `pre sk` runs between key generation and the
adversary, and the honest phase `post t` runs after the verification of the adversary's output
(a completion phase). -/
def instrumented (mode : Mode) (A : Adversary) (pre : SecretKey → OracleComp gameSpec Unit)
    (post : Transcript → OracleComp gameSpec Unit) : OracleComp ownedGameSpec Transcript := do
  let K ← $ᵗ Vector UInt8 40
  let S ← $ᵗ Node
  let sk ← tagged .keyGen (keyGen Hashes.oracle ⟨K⟩ S mode)
  tagged .pre (pre sk)
  let pk := sk.publicKey.encode
  let ((ctx, M, sig), signed) ←
    runWithLoggedOracle (ownedSigningOracle sk) (simulateQ advTagImpl (A.main pk))
  let valid ← tagged .verify (verify Hashes.oracle pk ctx M sig)
  let t : Transcript := { K, S, sk, ctx, M, sig, signed, valid }
  tagged .post (post t)
  return t

/-- The experiment of `transcript` with the two honest phases and no owners. -/
def transcriptWith (mode : Mode) (A : Adversary) (pre : SecretKey → OracleComp gameSpec Unit)
    (post : Transcript → OracleComp gameSpec Unit) : OracleComp gameSpec Transcript := do
  let K ← $ᵗ Vector UInt8 40
  let S ← $ᵗ Node
  let sk ← keyGen Hashes.oracle ⟨K⟩ S mode
  pre sk
  let pk := sk.publicKey.encode
  let ((ctx, M, sig), signed) ← runWithLoggedOracle (signingOracle sk) (A.main pk)
  let valid ← verify Hashes.oracle pk ctx M sig
  let t : Transcript := { K, S, sk, ctx, M, sig, signed, valid }
  post t
  return t

/-! ## Projection -/

/-- Erasing the owners of the adversary's run with the owner-tagged signing oracle gives its run
with the signing oracle of the experiment. -/
theorem erase_adversary (sk : SecretKey) {α : Type} (oa : OracleComp (gameSpec + signSpec) α) :
    erase (runWithLoggedOracle (ownedSigningOracle sk) (simulateQ advTagImpl oa)) =
      runWithLoggedOracle (signingOracle sk) oa := by
  rw [runWithLoggedOracle_def, runWithLoggedOracle_def, ← QueryImpl.simulateQ_compose, erase,
    QueryImpl.simulateQ_writerTMapBase_run]
  congr 2
  ext t : 1
  apply WriterT.ext
  rcases t with (n | point) | query
  · simp [advTagImpl, eraseImpl]
  · simp [advTagImpl, eraseImpl]
  · have h := erase_tagged Owner.sign (signingOracle sk query)
    rw [erase] at h
    simp [advTagImpl, ownedSigningOracle, h]

/-- **Erasing the owners.** The instrumented experiment with its owners forgotten is the experiment
with the two honest phases. -/
theorem erase_instrumented (mode : Mode) (A : Adversary)
    (pre : SecretKey → OracleComp gameSpec Unit) (post : Transcript → OracleComp gameSpec Unit) :
    erase (instrumented mode A pre post) = transcriptWith mode A pre post := by
  simp [instrumented, transcriptWith, erase_adversary]

/-- A computation that runs last and whose result is dropped does not change the distribution of
the output in the random-oracle model. -/
theorem run'_bind_discard_evalDistEq {ι : Type} {spec : OracleSpec ι} [DecidableEq ι]
    [∀ t, SampleableType (spec.Range t)] {α : Type} (oa : OracleComp (unifSpec + spec) α)
    (post : α → OracleComp (unifSpec + spec) Unit) (cache : spec.QueryCache) :
    (simulateQ spec.romImpl (oa >>= fun a => post a >>= fun _ => pure a)).run' cache =ᵈ
      (simulateQ spec.romImpl oa).run' cache := by
  simp only [simulateQ_bind, simulateQ_pure, StateT.run'_eq, StateT.run_bind, map_bind,
    StateT.run_pure, map_pure]
  rw [map_eq_bind_pure_comp]
  exact EvalDistEq.bind_right _ fun z => OracleComp.EvalDistEq.bind_const _ _

/-- Without a phase before the adversary, the experiment with a completion phase is the
experiment followed by the completion. -/
theorem transcriptWith_post (mode : Mode) (A : Adversary)
    (post : Transcript → OracleComp gameSpec Unit) :
    transcriptWith mode A (fun _ => pure ()) post =
      transcript mode A >>= fun t => post t >>= fun _ => pure t := by
  simp [transcriptWith, transcript]

/-- The honest phases do not change the distribution of the transcript: the experiment with a
phase before the adversary and a completion phase has the transcript distribution of
`Games.experiment` in the random-oracle model. -/
theorem transcriptWith_evalDistEq (mode : Mode) (A : Adversary)
    (pre : SecretKey → OracleComp gameSpec Unit) (post : Transcript → OracleComp gameSpec Unit) :
    (simulateQ hashSpec.romImpl (transcriptWith mode A pre post)).run' ∅ =ᵈ
      (simulateQ hashSpec.romImpl (transcript mode A)).run' ∅ := by
  have hpre : (simulateQ hashSpec.romImpl (transcriptWith mode A pre post)).run' ∅ =ᵈ
      (simulateQ hashSpec.romImpl (transcriptWith mode A (fun _ => pure ()) post)).run' ∅ := by
    unfold transcriptWith
    refine run'_bind_congr_evalDistEq _ (fun K c => run'_bind_congr_evalDistEq _ (fun S c =>
      run'_bind_congr_evalDistEq _ (fun sk c => ?_) c) c) ∅
    simp only [pure_bind]
    exact run'_bind_const_evalDistEq (pre sk) _ c
  rw [transcriptWith_post] at hpre
  exact hpre.trans (run'_bind_discard_evalDistEq _ _ _)

/-- **Projection.** The transcript of the instrumented experiment, run against the random oracle
with owners, has the distribution of the transcript of `Games.experiment` in the random-oracle
model. Ownership and the two honest phases change no probability of an event of the
transcript. -/
theorem instrumented_transcript_evalDistEq (mode : Mode) (A : Adversary)
    (pre : SecretKey → OracleComp gameSpec Unit) (post : Transcript → OracleComp gameSpec Unit) :
    (simulateQ (ownedRomImpl Owner hashSpec)
        (instrumented mode A pre post)).run' OwnedCache.empty =ᵈ
      (simulateQ hashSpec.romImpl (transcript mode A)).run' ∅ := by
  rw [run'_simulateQ_ownedRomImpl, erase_instrumented]
  exact transcriptWith_evalDistEq mode A pre post

/-- The advantage is the probability that the transcript of the instrumented experiment wins,
measured together with the final cache and its log of owners. An event that every winning
transcript and its final state satisfy bounds the advantage. -/
theorem advantage_eq_prEvent_instrumented (mode : Mode) (A : Adversary)
    (pre : SecretKey → OracleComp gameSpec Unit) (post : Transcript → OracleComp gameSpec Unit) :
    advantage mode A =
      Pr{let z ← (simulateQ (ownedRomImpl Owner hashSpec)
        (instrumented mode A pre post)).run OwnedCache.empty}[z.1.wins = true] := by
  rw [advantage_eq_prEvent_transcript]
  have h := (instrumented_transcript_evalDistEq mode A pre post).prEvent_eq
    fun t => t.wins = true
  simp only [StateT.run'_eq, Functor.map_map] at h
  exact h.symm

/-! ## Consistency with tables -/

section Consistency

variable {mode : Mode} {A : Adversary} {pre : SecretKey → OracleComp gameSpec Unit}
  {post : Transcript → OracleComp gameSpec Unit} {cache : hashSpec.QueryCache}

/-- A transcript of the experiment with honest phases arises from five stages in sequence, each
run from the cache that the previous one left: key generation, the phase `pre`, the adversary
with its signing oracle, verification, and the phase `post`. -/
theorem exists_stages_of_mem_support_run_transcriptWith {z : Transcript × hashSpec.QueryCache}
    (hz : z ∈ support ((simulateQ hashSpec.romImpl (transcriptWith mode A pre post)).run cache)) :
    ∃ c₁ c₁' c₂ c₃ : hashSpec.QueryCache,
      (z.1.sk, c₁) ∈ support
        ((simulateQ hashSpec.romImpl (keyGen Hashes.oracle ⟨z.1.K⟩ z.1.S mode)).run cache) ∧
      ((), c₁') ∈ support ((simulateQ hashSpec.romImpl (pre z.1.sk)).run c₁) ∧
      (((z.1.ctx, z.1.M, z.1.sig), z.1.signed), c₂) ∈ support
        ((simulateQ hashSpec.romImpl
          (runWithLoggedOracle (signingOracle z.1.sk) (A.main z.1.pk))).run c₁') ∧
      (z.1.valid, c₃) ∈ support
        ((simulateQ hashSpec.romImpl
          (verify Hashes.oracle z.1.pk z.1.ctx z.1.M z.1.sig)).run c₂) ∧
      ((), z.2) ∈ support ((simulateQ hashSpec.romImpl (post z.1)).run c₃) := by
  unfold transcriptWith at hz
  simp only [simulateQ_bind, StateT.run_bind, mem_support_bind_iff, simulateQ_pure,
    StateT.run_pure, support_pure, Set.mem_singleton_iff, simulateQ_romImpl_liftM_run,
    support_map, Set.mem_image] at hz
  obtain ⟨_, ⟨K, -, rfl⟩, _, ⟨S, -, rfl⟩, ⟨sk, c₁⟩, hk, ⟨_, c₁'⟩, hp,
    ⟨⟨⟨ctx, M, sig⟩, signed⟩, c₂⟩, ha, ⟨valid, c₃⟩, hv, ⟨_, c₄⟩, hpost, rfl⟩ := hz
  exact ⟨c₁, c₁', c₂, c₃, hk, hp, ha, hv, hpost⟩

/-- **A run of the experiment with honest phases evaluates only points of its final cache.** With
the hash functions read from the final cache `z.2`: key generation returns the key of the
transcript, `sign` returns every answer of the signing oracle, on the context and the message of
its query, and `verify` returns the verdict of the transcript. -/
theorem transcriptWith_reads_cache {z : Transcript × hashSpec.QueryCache}
    (hz : z ∈ support ((simulateQ hashSpec.romImpl (transcriptWith mode A pre post)).run cache)) :
    keyGen (Hashes.ofCache z.2) ⟨z.1.K⟩ z.1.S mode = some z.1.sk ∧
    (∀ e ∈ z.1.signed,
      (·.map Signature.encode) <$> sign (Hashes.ofCache z.2) z.1.sk e.1.1 e.1.2 = some e.2) ∧
    verify (Hashes.ofCache z.2) z.1.pk z.1.ctx z.1.M z.1.sig = some z.1.valid := by
  obtain ⟨c₁, c₁', c₂, c₃, hk, hp, ha, hv, hpost⟩ :=
    exists_stages_of_mem_support_run_transcriptWith hz
  have h₃ : c₃ ≤ z.2 := le_snd_of_mem_support_run_romImpl _ hpost
  have h₂ : c₂ ≤ c₃ := le_snd_of_mem_support_run_romImpl _ hv
  have h₁' : c₁' ≤ c₂ := le_snd_of_mem_support_run_romImpl _ ha
  have h₁ : c₁ ≤ c₁' := le_snd_of_mem_support_run_romImpl _ hp
  refine ⟨?_, fun e he => ?_, ?_⟩
  · exact (natural_keyGen _ _ _).ofCache_mono (h₁.trans (h₁'.trans (h₂.trans h₃)))
      ((natural_keyGen _ _ _).ofCache_of_mem_support_run hk)
  · obtain ⟨s₁, s₂, -, hs₂, hmem⟩ :=
      QueryImpl.exists_le_mem_support_run_of_mem_log_add_withLogging hashSpec.romImpl
        (fun ob _ _ h => le_snd_of_mem_support_run_romImpl ob h)
        (signingOracle z.1.sk) (A.main z.1.pk) ha he
    have hsign : signingOracle z.1.sk e.1 =
        (·.map Signature.encode) <$> sign Hashes.oracle z.1.sk e.1.1 e.1.2 := by
      simp [signingOracle]
    rw [hsign] at hmem
    exact (natural_signingOracle _ _ _).ofCache_mono (hs₂.trans (h₂.trans h₃))
      ((natural_signingOracle _ _ _).ofCache_of_mem_support_run hmem)
  · exact (natural_verify _ _ _ _).ofCache_mono h₃
      ((natural_verify _ _ _ _).ofCache_of_mem_support_run hv)

/-- A completion phase that is a specification-style computation is settled by the final
cache. -/
theorem post_reads_cache {g : Transcript → (m : Type → Type) → [Monad m] → Hashes m → m Unit}
    (hg : ∀ t, Natural (g t)) {z : Transcript × hashSpec.QueryCache}
    (hz : z ∈ support ((simulateQ hashSpec.romImpl
      (transcriptWith mode A pre fun t => g t (OracleComp gameSpec) Hashes.oracle)).run cache)) :
    g z.1 Option (Hashes.ofCache z.2) = some () := by
  obtain ⟨c₁, c₁', c₂, c₃, -, -, -, -, hpost⟩ := exists_stages_of_mem_support_run_transcriptWith hz
  exact (hg _).ofCache_of_mem_support_run hpost

/-- The transcript and the final cache of a run of the instrumented experiment are those of a
run of the experiment with honest phases in the random-oracle model. -/
theorem mem_support_run_transcriptWith {z : Transcript × OwnedCache Owner hashSpec}
    (hz : z ∈ support ((simulateQ (ownedRomImpl Owner hashSpec)
      (instrumented mode A pre post)).run OwnedCache.empty)) :
    (z.1, z.2.cache) ∈ support
      ((simulateQ hashSpec.romImpl (transcriptWith mode A pre post)).run ∅) := by
  rw [← erase_instrumented,
    ← show (OwnedCache.empty : OwnedCache Owner hashSpec).cache = ∅ from rfl,
    ← map_run_simulateQ_ownedRomImpl, support_map]
  exact ⟨z, hz, rfl⟩

/-- **A win of the instrumented experiment is a forgery against every table that extends the
final cache.** If the adversary wins a run with final state `z.2`, then for every table `f` that
agrees with the cache of `z.2`, in the deterministic specification with the hash functions of `f`:
the adversary's output verifies under the public key that key generation gives from `K` and `S`,
the pair of its context and its message differs from the pair of every signing query, and every
signing answer is the answer of `sign` under that key. The signing queries include the refused
ones, whose context has more than 255 bytes. This is `forgery_of_wins` for the experiment with
ownership and honest phases. -/
theorem forgery_of_wins_instrumented {z : Transcript × OwnedCache Owner hashSpec}
    (hz : z ∈ support ((simulateQ (ownedRomImpl Owner hashSpec)
      (instrumented mode A pre post)).run OwnedCache.empty))
    (hwin : z.1.wins = true) {f : QueryImpl hashSpec Id} (hf : z.2.cache.AgreesWithFn f) :
    let sk := (keyGen (Hashes.ofTable f) ⟨z.1.K⟩ z.1.S mode).run
    (verify (Hashes.ofTable f) sk.publicKey.encode z.1.ctx z.1.M z.1.sig).run = true ∧
    ∀ e ∈ z.1.signed, e.1 ≠ (z.1.ctx, z.1.M) ∧
      (sign (Hashes.ofTable f) sk e.1.1 e.1.2).run.map Signature.encode = e.2 := by
  obtain ⟨hk, hs, hv⟩ := transcriptWith_reads_cache (mem_support_run_transcriptWith hz)
  have hk' := (natural_keyGen _ _ _).ofTable_of_ofCache hk hf
  have hv' := (natural_verify _ _ _ _).ofTable_of_ofCache hv hf
  simp only [Transcript.wins, Bool.and_eq_true, Bool.not_eq_true',
    QueryLog.wasQueried_eq_decide_mem_map_fst, decide_eq_false_iff_not, List.mem_map,
    not_exists, not_and] at hwin
  rw [hk']
  exact ⟨hv'.trans hwin.1, fun e he =>
    ⟨hwin.2 e he, (natural_signingOracle _ _ _).ofTable_of_ofCache (hs e he) hf⟩⟩

end Consistency

/-! ## Query accounting -/

section Accounting

/-- The hash queries with a non-honest owner, among the queries of the tagged adversary. -/
def IsOtherAdvQuery : (ownedGameSpec + signSpec).Domain → Prop
  | .inl t => IsOtherQuery Owner.honest t
  | .inr _ => False

/-- Whether a pair of a context and a message is a signing query with a valid context, one of
at most 255 bytes: the signing queries that `isSignQuery` counts. The signer refuses the
others. -/
def validContext (query : Bytes × Bytes) : Bool := decide (query.1.size ≤ maxContextBytes)

/-- A pair has a valid context exactly when it has a message with its context. -/
theorem validContext_iff (query : Bytes × Bytes) :
    validContext query = true ↔ (messageWithContext query.1 query.2).isSome = true := by
  unfold validContext messageWithContext
  split <;> simp_all

/-- A pair without a message with its context has no valid context. -/
theorem validContext_of_none {query : Bytes × Bytes}
    (h : messageWithContext query.1 query.2 = none) : validContext query = false := by
  cases hv : validContext query with
  | false => rfl
  | true => simpa [h] using (validContext_iff query).mp hv

/-- The signing oracle refuses a query whose context is not valid, without a hash query. -/
theorem signingOracle_of_not_valid (sk : SecretKey) {query : Bytes × Bytes}
    (h : validContext query = false) :
    signingOracle sk query = pure (.error .contextTooLong) := by
  have hnone : messageWithContext query.1 query.2 = none := by
    cases hm : messageWithContext query.1 query.2 with
    | none => rfl
    | some M' => rw [(validContext_iff query).mpr (by simp [hm])] at h; cases h
  simp [signingOracle, sign, signDetail, hnone, Except.map]

/-- The answer of the signing oracle from the result of `signMessageWithContext`: the signature
bytes, or `.error .counterExhausted` for an exhausted counter search. -/
def signAnswer : Option SignDetail → Except SignError Bytes
  | none => .error .counterExhausted
  | some detail => .ok detail.signature.encode

/-- As an option, the answer of the signing oracle is the signature bytes. -/
theorem toOption_signAnswer (o : Option SignDetail) :
    (signAnswer o).toOption = o.map fun d => d.signature.encode := by
  cases o <;> rfl

/-- **The signing oracle on a query with a valid context** runs `signMessageWithContext` on the
message with its context: these are all the hash queries of the signer. -/
theorem signingOracle_of_some (sk : SecretKey) {query : Bytes × Bytes} {M' : Bytes}
    (hM' : messageWithContext query.1 query.2 = some M') :
    signingOracle sk query = signAnswer <$> signMessageWithContext Hashes.oracle sk M' := by
  simp only [signingOracle, sign, signDetail, hM', bind_assoc, map_eq_bind_pure_comp]
  refine bind_congr fun o => ?_
  cases o <;> simp [signAnswer, Except.map]

/-- The owner-tagged signing oracle refuses a query whose context is not valid, without a hash
query. -/
theorem ownedSigningOracle_of_not_valid (sk : SecretKey) {query : Bytes × Bytes}
    (h : validContext query = false) :
    ownedSigningOracle sk query = pure (.error .contextTooLong) := by
  show tagged Owner.sign (signingOracle sk query) = _
  rw [signingOracle_of_not_valid sk h]
  rfl

/-- The entries of a signing log with a valid context: the signing queries that the signer does
not refuse, with their answers. The refused queries are in the log `signed` of a transcript and
are not counted in the signing budget. -/
def validSigned (signed : QueryLog signSpec) : QueryLog signSpec :=
  signed.filter fun e => validContext e.1

instance : DecidablePred IsOtherAdvQuery := by
  rintro (_ | _) <;> unfold IsOtherAdvQuery <;> infer_instance

/-- The tagged adversary makes at most as many adversary-owned hash queries as the adversary makes
hash queries. -/
theorem isQueryBoundP_advTagImpl {α : Type} {oa : OracleComp (gameSpec + signSpec) α} {n : ℕ}
    (h : IsQueryBoundP oa (isHashQuery · = true) n) :
    IsQueryBoundP (simulateQ advTagImpl oa) IsOtherAdvQuery n := by
  refine h.simulateQ_of_step (fun t ht => ?_) (fun t ht => ?_) <;>
    rcases t with (n | point) | query <;>
    first
      | exact absurd rfl ht
      | exact absurd ht Bool.false_ne_true
      | exact (isQueryBoundP_query_iff _ _ _).mpr (by simp [IsOtherAdvQuery, IsOtherQuery])

/-- Tagging does not change the number of signing queries with a valid context. -/
theorem isQueryBoundP_advTagImpl_sign {α : Type} {oa : OracleComp (gameSpec + signSpec) α}
    {n : ℕ} (h : IsQueryBoundP oa (isSignQuery · = true) n) :
    IsQueryBoundP (simulateQ advTagImpl oa)
      (fun t => t.getRight?.any validContext = true) n := by
  refine h.simulateQ_of_step (fun t ht => ?_) (fun t ht => ?_)
  · rcases t with (n | point) | query
    · exact absurd ht Bool.false_ne_true
    · exact absurd ht Bool.false_ne_true
    · exact (isQueryBoundP_query_iff _ _ _).mpr (by simp)
  · rcases t with (n | point) | ⟨ctx, M⟩
    · exact (isQueryBoundP_query_iff _ _ _).mpr (by simp)
    · exact (isQueryBoundP_query_iff _ _ _).mpr (by simp)
    · have hv : validContext (ctx, M) = false := by
        simpa [isSignQuery, validContext] using ht
      exact (isQueryBoundP_query_iff _ _ _).mpr (by simp [hv])

/-- Answering the signing queries with a signing oracle that makes no hash query with a
non-honest owner adds no such query. -/
theorem isQueryBoundP_runWithLoggedOracle {sgn : QueryImpl signSpec (OracleComp ownedGameSpec)}
    (hsgn : ∀ query, IsQueryBoundP (sgn query) (IsOtherQuery Owner.honest) 0) {α : Type}
    {oa : OracleComp (ownedGameSpec + signSpec) α} {n : ℕ}
    (h : IsQueryBoundP oa IsOtherAdvQuery n) :
    IsQueryBoundP (runWithLoggedOracle sgn oa) (IsOtherQuery Owner.honest) n := by
  rw [runWithLoggedOracle_def]
  refine h.simulateQ_run_writerT_of_step (fun t ht => ?_) (fun t ht => ?_)
  · rcases t with t | query
    · simp
    · exact ht.elim
  · rcases t with t | query
    · have : ¬ IsOtherQuery Owner.honest t := ht
      simp [this]
    · rw [QueryImpl.passthrough_add, QueryImpl.add_apply_inr, QueryImpl.run_withLogging_apply]
      exact isQueryBoundP_bind_zero _ _ (hsgn query) fun _ => isQueryBoundP_pure _ _ _

/-- A computation of the experiment that the adversary runs itself has the adversary as the owner
of its hash queries. -/
theorem simulateQ_advTagImpl_liftM {α : Type} (oa : OracleComp gameSpec α) :
    simulateQ advTagImpl (liftM oa : OracleComp (gameSpec + signSpec) α) =
      liftM (tagged Owner.adversary oa) := by
  change simulateQ advTagImpl (simulateQ ⟨fun t => liftM (gameSpec.query t)⟩ oa) =
    simulateQ ⟨fun t => liftM (ownedGameSpec.query t)⟩
      (simulateQ (tagImpl hashSpec Owner.adversary) oa)
  rw [QueryImpl.simulateQ_simulateQ_eq_mk_of_apply (fun _ => rfl),
    QueryImpl.simulateQ_simulateQ_eq_mk_of_apply (fun _ => rfl)]
  congr 2
  funext t
  rcases t with n | point
  · change simulateQ advTagImpl (liftM ((gameSpec + signSpec).query (.inl (.inl n)))) = _
    rw [simulateQ_spec_query]
    rfl
  · change simulateQ advTagImpl (liftM ((gameSpec + signSpec).query (.inl (.inr point)))) = _
    rw [simulateQ_spec_query]
    rfl

/-- A computation of the ambient oracles, lifted past a logged oracle, runs unchanged and logs
nothing. -/
theorem run_simulateQ_passthrough_add_liftM {ι κ : Type} {spec : OracleSpec ι}
    {spec' : OracleSpec κ} (impl : QueryImpl spec' (WriterT (QueryLog spec') (OracleComp spec)))
    {α : Type} (oa : OracleComp spec α) :
    (simulateQ (spec.passthrough + impl) (liftM oa : OracleComp (spec + spec') α)).run =
      (fun x => (x, [])) <$> oa := by
  rw [QueryImpl.passthrough_add, QueryImpl.simulateQ_add_liftM_left]
  induction oa using OracleComp.inductionOn with
  | pure x => simp
  | query_bind t f ih => simp [ih, map_bind]

/-- A run with a logged oracle, followed by a computation of the ambient oracles: the log is that
of the first part. -/
theorem runWithLoggedOracle_bind_liftM {ι κ : Type} {spec : OracleSpec ι} {spec' : OracleSpec κ}
    (impl : QueryImpl spec' (OracleComp spec)) {α β : Type} (oa : OracleComp (spec + spec') α)
    (ob : α → OracleComp spec β) :
    runWithLoggedOracle impl (oa >>= fun a => liftM (ob a)) =
      runWithLoggedOracle impl oa >>= fun z => (fun b => (b, z.2)) <$> ob z.1 := by
  simp only [runWithLoggedOracle_def, simulateQ_bind, WriterT.run_bind',
    run_simulateQ_passthrough_add_liftM, Functor.map_map]
  refine bind_congr fun z => ?_
  simp

/-- A prefix without `p`-queries does not change a `p`-bound. -/
theorem isQueryBoundP_zero_bind {ι : Type} {spec : OracleSpec ι} {α β : Type}
    {p : ι → Prop} [DecidablePred p] {oa : OracleComp spec α} {ob : α → OracleComp spec β}
    {n : ℕ} (h : IsQueryBoundP oa p 0) (h' : ∀ x, IsQueryBoundP (ob x) p n) :
    IsQueryBoundP (oa >>= ob) p n := by
  simpa using isQueryBoundP_bind h fun x _ => h' x

/-- A continuation without `p`-queries does not change a `p`-bound. -/
theorem isQueryBoundP_bind_zero_right {ι : Type} {spec : OracleSpec ι} {α β : Type}
    {p : ι → Prop} [DecidablePred p] {oa : OracleComp spec α} {ob : α → OracleComp spec β}
    {n : ℕ} (h : IsQueryBoundP oa p n) (h' : ∀ x, IsQueryBoundP (ob x) p 0) :
    IsQueryBoundP (oa >>= ob) p n := by
  simpa using isQueryBoundP_bind h fun x _ => h' x

/-- `IsQueryBoundP.bind_mono_right` for continuations with different result types. -/
theorem isQueryBoundP_bind_mono_right {ι : Type} {spec : OracleSpec ι} {α β γ : Type}
    {p : ι → Prop} [DecidablePred p] {oa : OracleComp spec α} {f : α → OracleComp spec β}
    {g : α → OracleComp spec γ} {n : ℕ} (h : IsQueryBoundP (oa >>= f) p n)
    (hfg : ∀ x ∈ support oa, ∀ m, IsQueryBoundP (f x) p m → IsQueryBoundP (g x) p m) :
    IsQueryBoundP (oa >>= g) p n := by
  induction oa using OracleComp.inductionOn generalizing n with
  | pure a =>
    rw [pure_bind] at h ⊢
    exact hfg a (by simp) n h
  | query_bind t k ih =>
    rw [bind_assoc, isQueryBoundP_query_bind_iff] at h ⊢
    exact ⟨h.1, fun u ↦ ih u (h.2 u) fun x hx ↦
      hfg x ((mem_support_bind_iff _ _ _).2 ⟨u, by simp, hx⟩)⟩

/-- The adversary with a signing oracle that makes no hash query with a non-honest owner,
followed by the verification of its output and any computation without non-honest queries, makes
at most as many non-honest hash queries as the adversary's cost. -/
theorem isQueryBoundP_adversary_verify_of {A : Adversary} {pk : Bytes} {q : ℕ}
    (hA : IsQueryBoundP (A.forgeAndVerify pk) (isHashQuery · = true) q)
    {sgn : QueryImpl signSpec (OracleComp ownedGameSpec)}
    (hsgn : ∀ query, IsQueryBoundP (sgn query) (IsOtherQuery Owner.honest) 0)
    {β : Type}
    (rest : (Bytes × Bytes × Bytes) × QueryLog signSpec → Bool → OracleComp ownedGameSpec β)
    (hrest : ∀ z valid, IsQueryBoundP (rest z valid) (IsOtherQuery Owner.honest) 0) :
    IsQueryBoundP
      (runWithLoggedOracle sgn (simulateQ advTagImpl (A.main pk)) >>= fun z =>
        tagged Owner.verify (verify Hashes.oracle pk z.1.1 z.1.2.1 z.1.2.2) >>= rest z)
      (IsOtherQuery Owner.honest) q := by
  have h1 := isQueryBoundP_runWithLoggedOracle hsgn (isQueryBoundP_advTagImpl hA)
  have h2 : simulateQ advTagImpl (A.forgeAndVerify pk) =
      simulateQ advTagImpl (A.main pk) >>= fun out =>
        liftM (tagged Owner.adversary
          (verify Hashes.oracle pk out.1 out.2.1 out.2.2 : OracleComp gameSpec Bool)) := by
    rw [Adversary.forgeAndVerify, simulateQ_bind]
    refine bind_congr fun out => ?_
    rw [← simulateQ_advTagImpl_liftM,
      (natural_verify pk out.1 out.2.1 out.2.2).liftM_adversary]
  rw [h2, runWithLoggedOracle_bind_liftM] at h1
  refine isQueryBoundP_bind_mono_right h1 fun z _ m hm => ?_
  rw [isQueryBoundP_map_iff, isQueryBoundP_tagged_iff _ rfl] at hm
  exact isQueryBoundP_bind_zero_right
    ((isQueryBoundP_tagged_iff Owner.honest (o := Owner.verify) rfl _ m).mpr hm) (hrest z)

/-- `isQueryBoundP_adversary_verify_of` for the owner-tagged signing oracle of a key. -/
theorem isQueryBoundP_adversary_verify {A : Adversary} {pk : Bytes} {q : ℕ}
    (hA : IsQueryBoundP (A.forgeAndVerify pk) (isHashQuery · = true) q) (sk : SecretKey)
    {β : Type}
    (rest : (Bytes × Bytes × Bytes) × QueryLog signSpec → Bool → OracleComp ownedGameSpec β)
    (hrest : ∀ z valid, IsQueryBoundP (rest z valid) (IsOtherQuery Owner.honest) 0) :
    IsQueryBoundP
      (runWithLoggedOracle (ownedSigningOracle sk) (simulateQ advTagImpl (A.main pk)) >>=
        fun z => tagged Owner.verify (verify Hashes.oracle pk z.1.1 z.1.2.1 z.1.2.2) >>= rest z)
      (IsOtherQuery Owner.honest) q :=
  isQueryBoundP_adversary_verify_of hA
    (fun _ => isQueryBoundP_tagged_of_honest Owner.honest rfl _) rest hrest

/-- **Hash-query accounting.** If the adversary has cost at most `q`, the instrumented experiment
makes at most `q` hash queries with non-honest owners: the adversary's own and those of the final
verification. -/
theorem isQueryBoundP_instrumented {A : Adversary} {q qs : ℕ} (hA : A.QueryBound q qs)
    (mode : Mode) (pre : SecretKey → OracleComp gameSpec Unit)
    (post : Transcript → OracleComp gameSpec Unit) :
    IsQueryBoundP (instrumented mode A pre post) (IsOtherQuery Owner.honest) q := by
  unfold instrumented
  refine isQueryBoundP_zero_bind (isQueryBoundP_liftM_isOther _ _) fun K => ?_
  refine isQueryBoundP_zero_bind (isQueryBoundP_liftM_isOther _ _) fun S => ?_
  refine isQueryBoundP_zero_bind (isQueryBoundP_tagged_of_honest _ rfl _) fun sk => ?_
  refine isQueryBoundP_zero_bind (isQueryBoundP_tagged_of_honest _ rfl _) fun _ => ?_
  exact isQueryBoundP_adversary_verify (hA.hash _) sk _ fun z valid =>
    isQueryBoundP_zero_bind (isQueryBoundP_tagged_of_honest _ rfl _) fun _ =>
      isQueryBoundP_pure _ _ _

/-- A run with a logged oracle of a computation that makes at most `n` queries to that oracle
that satisfy `p` leaves a log with at most `n` entries whose query satisfies `p`. Queries to the
logged oracle that do not satisfy `p` are logged and not counted. -/
theorem countP_log_le_of_mem_support_runWithLoggedOracle {ι κ : Type} {spec : OracleSpec ι}
    {spec' : OracleSpec κ} (impl : QueryImpl spec' (OracleComp spec)) (p : κ → Bool) {α : Type}
    {oa : OracleComp (spec + spec') α} {n : ℕ}
    (h : IsQueryBoundP oa (fun t => t.getRight?.any p = true) n) {z : α × QueryLog spec'}
    (hz : z ∈ support (runWithLoggedOracle impl oa)) : z.2.countP (fun e => p e.1) ≤ n := by
  induction oa using OracleComp.inductionOn generalizing n z with
  | pure x =>
    simp only [runWithLoggedOracle_def, simulateQ_pure, WriterT.run_pure', support_pure,
      Set.mem_singleton_iff] at hz
    simp [hz]
  | query_bind t k ih =>
    rw [isQueryBoundP_query_bind_iff] at h
    rw [runWithLoggedOracle_def, simulateQ_bind, simulateQ_spec_query, WriterT.run_bind',
      mem_support_bind_iff] at hz
    obtain ⟨⟨u, w₁⟩, h₁, h₂⟩ := hz
    simp only [support_map, Set.mem_image] at h₂
    obtain ⟨⟨a, w₂⟩, h₂, rfl⟩ := h₂
    have hw₂ := ih u (h.2 u) h₂
    rcases t with t | t
    · simp only [QueryImpl.passthrough_add, QueryImpl.add_apply_inl, QueryImpl.liftTarget_apply,
        WriterT.run_monadLift', support_map, Set.mem_image, Prod.mk.injEq] at h₁
      obtain ⟨_, -, -, rfl⟩ := h₁
      simpa using hw₂
    · rw [QueryImpl.passthrough_add, QueryImpl.add_apply_inr, QueryImpl.run_withLogging_apply,
        mem_support_bind_iff] at h₁
      obtain ⟨v, -, h₁⟩ := h₁
      simp only [support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at h₁
      obtain ⟨-, rfl⟩ := h₁
      simp only [Prod.map_snd, List.countP_append, List.countP_cons, List.countP_nil]
      by_cases hp : p t = true
      · have hn : 0 < n := h.1.resolve_left (by simp [hp])
        simp only [Sum.getRight?_inr, Option.any_some, hp, ↓reduceIte] at hw₂
        simp only [hp, ↓reduceIte]
        omega
      · simp only [Sum.getRight?_inr, Option.any_some, hp] at hw₂
        simpa [hp] using hw₂

/-- **Signing-query accounting.** If the adversary makes at most `qs` signing queries with a
valid context, the signing log of every transcript of the instrumented experiment has at most
`qs` entries with a valid context. The log also holds the refused queries, which are not
counted: its length is not bounded by `qs`. -/
theorem validSigned_length_le_of_mem_support_instrumented {A : Adversary} {q qs : ℕ}
    (hA : A.QueryBound q qs) {mode : Mode} {pre : SecretKey → OracleComp gameSpec Unit}
    {post : Transcript → OracleComp gameSpec Unit} {t : Transcript}
    (ht : t ∈ support (instrumented mode A pre post)) : (validSigned t.signed).length ≤ qs := by
  unfold instrumented at ht
  simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at ht
  obtain ⟨K, -, S, -, sk, -, _, -, ⟨⟨ctx, M, sig⟩, signed⟩, hadv, valid, -, _, -, rfl⟩ := ht
  rw [validSigned, ← List.countP_eq_length_filter]
  exact countP_log_le_of_mem_support_runWithLoggedOracle _ validContext
    (isQueryBoundP_advTagImpl_sign (hA.sign _)) hadv

end Accounting

/-! ## The signing log over messages with their contexts

The scheme hashes the message with its context M', and the events of the proof are about the
signed M'. `Transcript.signedList` is the signing log of a transcript in that form. -/

section SignedList

/-- **The signing log over messages with their contexts.** The signing queries of the transcript
that have a valid context, each as the message with its context M' and the signature bytes, or
`none` for an exhausted counter search. The refused queries, whose context has more than 255
bytes, are dropped: they have no M', the signer answers them without a hash query, and the signing
budget does not count them. -/
def _root_.BonsaiProof.StandardModel.Transcript.signedList (t : Transcript) :
    List (Bytes × Option Bytes) :=
  signedWithContext (t.signed.map fun e => (e.1, e.2))

/-- An entry of the signing log over messages with their contexts comes from a signing query
whose context and message have that M', with the answer of the query. -/
theorem exists_of_mem_signedList {t : Transcript} {e : Bytes × Option Bytes}
    (he : e ∈ t.signedList) :
    ∃ e₀ ∈ t.signed, messageWithContext e₀.1.1 e₀.1.2 = some e.1 ∧ e.2 = e₀.2.toOption := by
  obtain ⟨p, hp, hpe⟩ := List.mem_filterMap.mp he
  obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.mp hp
  obtain ⟨M', hM', rfl⟩ := Option.map_eq_some_iff.mp hpe
  exact ⟨e₀, he₀, hM', rfl⟩

/-- The log over messages with their contexts has one entry for each signing query with a valid
context. -/
theorem length_signedList (t : Transcript) :
    t.signedList.length = (validSigned t.signed).length := by
  unfold Transcript.signedList signedWithContext validSigned
  induction t.signed with
  | nil => rfl
  | cons e l ih =>
    rw [List.map_cons, List.filterMap_cons, List.filter_cons]
    cases hM' : messageWithContext e.1.1 e.1.2 with
    | none =>
      have hv : validContext e.1 = false := by
        cases hv : validContext e.1 with
        | false => rfl
        | true => simpa [hM'] using (validContext_iff e.1).mp hv
      simpa [hM', hv] using ih
    | some M' =>
      have hv : validContext e.1 = true := (validContext_iff e.1).mpr (by simp [hM'])
      simpa [hM', hv] using ih

/-- **Freshness of the message with its context.** In a winning transcript the pair of the
context and the message is not a signing query, so its M' is not a signed M': M' determines the
pair. -/
theorem not_mem_signedList_of_wins {t : Transcript} (hwin : t.wins = true) {M' : Bytes}
    (hM' : messageWithContext t.ctx t.M = some M') : M' ∉ t.signedList.map Prod.fst := by
  simp only [Transcript.wins, Bool.and_eq_true, Bool.not_eq_true',
    QueryLog.wasQueried_eq_decide_mem_map_fst, decide_eq_false_iff_not] at hwin
  intro h
  refine hwin.2 ?_
  obtain ⟨p, hp, hpe⟩ := List.mem_map.mp ((mem_signedWithContext hM').mp h)
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hp
  exact List.mem_map.mpr ⟨e, he, hpe⟩

/-- The answer of `sign` on a context and a message with the encoding `M'`, as an option, is
the signature of `signMessageWithContext` on `M'`. -/
theorem sign_run_toOption (H : Hashes Id) (sk : SecretKey) {ctx M M' : Bytes}
    (hM' : messageWithContext ctx M = some M') :
    ((sign H sk ctx M).run.map Signature.encode).toOption =
      (signMessageWithContext H sk M').run.map fun d => d.signature.encode := by
  have h : (sign H sk ctx M).run = (signDetail H sk ctx M).run.map (·.signature) := rfl
  rw [h, SpecLemmas.signDetail_run H sk ctx M M' hM']
  cases (signMessageWithContext H sk M').run <;> rfl

variable {mode : Mode} {A : Adversary} {pre : SecretKey → OracleComp gameSpec Unit}
  {post : Transcript → OracleComp gameSpec Unit}

/-- **A win of the instrumented experiment, on messages with their contexts.** If the adversary
wins a run with final state `z.2`, its context and its message have an M', and for every table
`f` that agrees with the cache of `z.2`, in the deterministic specification with the hash
functions of `f`: key generation gives the key of the transcript, the adversary's signature bytes
decode to a signature that `verifySignature` accepts on M' under the public key, M' is not a
signed M', and every entry of the log over messages with their contexts is the answer of
`signMessageWithContext` under the key. -/
theorem forgery_of_wins_signedList {z : Transcript × OwnedCache Owner hashSpec}
    (hz : z ∈ support ((simulateQ (ownedRomImpl Owner hashSpec)
      (instrumented mode A pre post)).run OwnedCache.empty))
    (hwin : z.1.wins = true) :
    ∃ M', messageWithContext z.1.ctx z.1.M = some M' ∧ M' ∉ z.1.signedList.map Prod.fst ∧
      ∀ {f : QueryImpl hashSpec Id}, z.2.cache.AgreesWithFn f →
        (keyGen (Hashes.ofTable f) ⟨z.1.K⟩ z.1.S mode).run = z.1.sk ∧
        (∃ σ, Signature.decode z.1.sig = some σ ∧
          (verifySignature (Hashes.ofTable f) z.1.sk.publicKey M' σ).run = true) ∧
        ∀ e ∈ z.1.signedList,
          (signMessageWithContext (Hashes.ofTable f) z.1.sk e.1).run.map
            (fun d => d.signature.encode) = e.2 := by
  have hk := (transcriptWith_reads_cache (mem_support_run_transcriptWith hz)).1
  have hM : ∃ M', messageWithContext z.1.ctx z.1.M = some M' := by
    obtain ⟨hver, -⟩ := forgery_of_wins_instrumented hz hwin
      (f := ⟨fun point => (z.2.cache point).getD (zeroOut point)⟩)
      (fun point out h => by simp [h])
    obtain ⟨-, M', -, -, hM', -⟩ := verify_run_true _ _ _ _ _ hver
    exact ⟨M', hM'⟩
  obtain ⟨M', hM'⟩ := hM
  refine ⟨M', hM', not_mem_signedList_of_wins hwin hM', fun {f} hf => ?_⟩
  have hkf := (natural_keyGen _ _ _).ofTable_of_ofCache hk hf
  obtain ⟨hver, hsig⟩ := forgery_of_wins_instrumented hz hwin hf
  rw [hkf] at hver hsig
  refine ⟨hkf, ?_, fun e he => ?_⟩
  · obtain ⟨pk, M'', σ, hpk, hM'', hσ, hvs⟩ := verify_run_true _ _ _ _ _ hver
    obtain rfl : z.1.sk.publicKey = pk :=
      Option.some.inj ((SpecLemmas.PublicKey.decode_encode _).symm.trans hpk)
    obtain rfl : M' = M'' := Option.some.inj (hM'.symm.trans hM'')
    exact ⟨σ, hσ, hvs⟩
  · obtain ⟨e₀, he₀, hm, hans⟩ := exists_of_mem_signedList he
    rw [hans, ← (hsig e₀ he₀).2, sign_run_toOption _ _ hm]

/-- **Signing-query accounting, on messages with their contexts.** If the adversary makes at most
`qs` signing queries with a valid context, the signing log over messages with their contexts of
every transcript of the instrumented experiment has at most `qs` entries. -/
theorem signedList_length_le_of_mem_support_instrumented {q qs : ℕ} (hA : A.QueryBound q qs)
    {t : Transcript} (ht : t ∈ support (instrumented mode A pre post)) :
    t.signedList.length ≤ qs := by
  rw [length_signedList]
  exact validSigned_length_le_of_mem_support_instrumented hA ht

end SignedList

/-! ## The phase before the adversary -/

section Prefix

/-- The instrumented experiment up to the end of the phase `pre`: the key material. -/
def instrumentedPrefix (mode : Mode) (pre : SecretKey → OracleComp gameSpec Unit) :
    OracleComp ownedGameSpec (Vector UInt8 40 × Node × SecretKey) := do
  let K ← $ᵗ Vector UInt8 40
  let S ← $ᵗ Node
  let sk ← tagged .keyGen (keyGen Hashes.oracle ⟨K⟩ S mode)
  tagged .pre (pre sk)
  return (K, S, sk)

/-- The instrumented experiment from the adversary on, for the key material `x`. -/
def instrumentedSuffix (A : Adversary) (post : Transcript → OracleComp gameSpec Unit)
    (x : Vector UInt8 40 × Node × SecretKey) : OracleComp ownedGameSpec Transcript := do
  let pk := x.2.2.publicKey.encode
  let ((ctx, M, sig), signed) ←
    runWithLoggedOracle (ownedSigningOracle x.2.2) (simulateQ advTagImpl (A.main pk))
  let valid ← tagged .verify (verify Hashes.oracle pk ctx M sig)
  let t : Transcript := { K := x.1, S := x.2.1, sk := x.2.2, ctx, M, sig, signed, valid }
  tagged .post (post t)
  return t

/-- The instrumented experiment is its part up to the phase `pre` followed by the rest. -/
theorem instrumented_eq_prefix_bind (mode : Mode) (A : Adversary)
    (pre : SecretKey → OracleComp gameSpec Unit) (post : Transcript → OracleComp gameSpec Unit) :
    instrumented mode A pre post = instrumentedPrefix mode pre >>= instrumentedSuffix A post := by
  simp [instrumented, instrumentedPrefix, instrumentedSuffix]

/-- Up to the end of the phase `pre`, no hash query has a non-honest owner. -/
theorem isQueryBoundP_instrumentedPrefix (mode : Mode)
    (pre : SecretKey → OracleComp gameSpec Unit) :
    IsQueryBoundP (instrumentedPrefix mode pre) (IsOtherQuery Owner.honest) 0 := by
  unfold instrumentedPrefix
  refine isQueryBoundP_zero_bind (isQueryBoundP_liftM_isOther _ _) fun K => ?_
  refine isQueryBoundP_zero_bind (isQueryBoundP_liftM_isOther _ _) fun S => ?_
  refine isQueryBoundP_zero_bind (isQueryBoundP_tagged_of_honest _ rfl _) fun sk => ?_
  exact isQueryBoundP_zero_bind (isQueryBoundP_tagged_of_honest _ rfl _) fun _ =>
    isQueryBoundP_pure _ _ _

/-- From the adversary on, the instrumented experiment makes at most `q` hash queries with
non-honest owners. -/
theorem isQueryBoundP_instrumentedSuffix {A : Adversary} {q qs : ℕ} (hA : A.QueryBound q qs)
    (post : Transcript → OracleComp gameSpec Unit) (x : Vector UInt8 40 × Node × SecretKey) :
    IsQueryBoundP (instrumentedSuffix A post x) (IsOtherQuery Owner.honest) q := by
  unfold instrumentedSuffix
  exact isQueryBoundP_adversary_verify (hA.hash _) x.2.2 _ fun z valid =>
    isQueryBoundP_zero_bind (isQueryBoundP_tagged_of_honest _ rfl _) fun _ =>
      isQueryBoundP_pure _ _ _

end Prefix

end BonsaiProof.ROM
