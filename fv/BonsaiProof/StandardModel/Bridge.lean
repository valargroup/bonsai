import BonsaiSpec.Security.Games
import BonsaiProof.Scheme.Natural
import VCVio.OracleComp.QueryTracking.RandomOracle.CachePartial
import VCVio.CryptoFoundations.SignatureAlg

/-!
# From hash-function tables to the oracle experiment

The deterministic layer proves statements `∀ H : Hashes Id, …` about `keyGen H`, `sign H` and
`verify H`. This file makes them usable on the experiment `Games.experiment`, in which the same
functions run against the oracles `Hashes.oracle` and a lazily sampled random oracle answers the
queries.

1. **Naturality.** Every function of the specification commutes with monad morphisms
   (`BonsaiProof/Scheme/Natural.lean`: `map_fn`, and `Natural g` for one function with its arguments
   fixed). This file has its consequences for the oracles: simulating `fn Hashes.oracle …` with
   a handler is `fn` with the hash functions of the handler (`Natural.simulateQ_oracle`), and
   with the oracles answered from a table `f` it is `pure` of the deterministic
   `fn (Hashes.ofTable f) …` (`Natural.simulateQ_oracle_table`).
2. **Cache consistency.** A run against the random oracle that ends with the cache `c'` is a
   possible run under every table that agrees with `c'`
   (`mem_support_simulateQ_unifFwdAnswerImpl_of_mem_support_run_romImpl`). For a specification
   function, the run evaluates only points of `c'` (`Natural.ofCache_of_mem_support_run`), the
   deterministic specification returns the same value under every table that agrees with `c'`
   (`Natural.ofTable_of_mem_support_run`), and the evaluations that the deterministic
   specification makes are entries of `c'` (`Natural.trace_of_ofCache`).
3. **The experiment.** `transcript` is the experiment with everything it computed as output.
   Every transcript is consistent with every table that extends the final cache
   (`transcript_consistent`), a win is a forgery of the deterministic specification under every
   such table (`forgery_of_wins`), with freshness on the pair of the context and the message, and
   the verification trace of the adversary's output consists of oracle queries of the run
   (`verifyTrace_mem_cache`). `advantage_eq_prEvent_transcript` writes the advantage as an event
   of the transcript and the final cache.
4. **VCVio.** `experiment_eq_unforgeableExperiment`: the experiment is VCVio's EUF-CMA experiment
   for Bonsai as a `SignatureAlg`, whose message is the pair of a context and a message and whose
   signature is the answer of the signing oracle, `Except SignError Bytes`.

The file is used by the standard-model statement of T6-B
(`BonsaiProof/StandardModel/TableExperiment.lean`) and by the proofs in the random-oracle model.
It imports the oracle declaration, through `BonsaiSpec/Security/Games.lean`, and no file of the
random-oracle proofs.
-/

open OracleSpec OracleComp

namespace BonsaiSpec.Scheme

variable {m n : Type → Type} [Monad m] [Monad n]

/-- The hash functions whose primitives are answered by the handler `impl` of the hash oracles. -/
def Hashes.ofImpl (impl : QueryImpl Security.Oracle.hashSpec n) : Hashes n where
  query point := impl point

/-- The hash functions of a deterministic table: a total function from points to answers. -/
abbrev Hashes.ofTable (f : QueryImpl Security.Oracle.hashSpec Id) : Hashes Id := Hashes.ofImpl f

/-- The hash functions read from a cache: a primitive at a point that the cache holds returns the
cached answer, and at any other point it fails. -/
abbrev Hashes.ofCache (cache : Security.Oracle.hashSpec.QueryCache) : Hashes Option :=
  Hashes.ofImpl cache.toPartialImpl

end BonsaiSpec.Scheme

namespace BonsaiProof.StandardModel

open BonsaiSpec.Scheme BonsaiSpec.Security.Oracle BonsaiSpec.Security.Games BonsaiProof.Scheme


/-- The zero answer at a point. -/
def zeroOut : (point : Point) → point.Out
  | .blake2s _ _ => Vector.replicate 20 0
  | .blake2b _ _ => Vector.replicate 64 0
  | .blake2bKey40 _ _ _ => Vector.replicate 64 0
  | .blake2bKey20 _ _ _ => Vector.replicate 64 0

/-! ## Natural families under handlers

`BonsaiProof.Scheme.Natural g` packages the naturality of one specification function, with its
arguments fixed, so that the theorems about handlers, tables and caches below are stated once for
all of them. -/

section Natural

variable {α β : Type} {g : (m : Type → Type) → [Monad m] → Hashes m → m α}

/-- A query of `Hashes.oracle` in the experiment is a query to the hash summand. -/
theorem oracle_query_gameSpec (point : Point) :
    (Hashes.oracle (m := OracleComp gameSpec)).query point =
      liftM (gameSpec.query (.inr point)) := by
  cases point <;> rfl

/-- A query of `Hashes.oracle` by the adversary is a query that `isHashQuery` counts. -/
theorem oracle_query_adversary (point : Point) :
    (Hashes.oracle (m := OracleComp (gameSpec + signSpec))).query point =
      liftM ((gameSpec + signSpec).query (.inl (.inr point))) := by
  cases point <;> rfl

variable {n : Type → Type}

/-- The answers of a handler of the experiment's oracles at the hash oracles. -/
def hashPart (impl : QueryImpl gameSpec n) : QueryImpl hashSpec n :=
  ⟨fun point => impl (.inr point)⟩

variable [Monad n] [LawfulMonad n]

/-- Under a handler of the hash oracles, `Hashes.oracle` is the hash functions of the handler. -/
theorem map_oracle_simulateQ_hash (impl : QueryImpl hashSpec n) :
    (Hashes.oracle (m := OracleComp hashSpec)).map (simulateQ' impl) = Hashes.ofImpl impl := by
  simp only [Hashes.map, Hashes.oracle, Hashes.ofImpl]
  exact congrArg Hashes.mk (funext fun _ => simulateQ_spec_query impl _)

/-- Under a handler of the experiment's oracles, `Hashes.oracle` is the hash functions of the
handler's hash part. -/
theorem map_oracle_simulateQ (impl : QueryImpl gameSpec n) :
    (Hashes.oracle (m := OracleComp gameSpec)).map (simulateQ' impl) =
      Hashes.ofImpl (hashPart impl) := by
  simp only [Hashes.map, Hashes.oracle, Hashes.ofImpl, hashPart]
  exact congrArg Hashes.mk (funext fun _ => simulateQ_spec_query impl (.inr _))

/-- **Naturality for handlers of the hash oracles.** Simulating a specification function run
against the oracles is the function run with the hash functions of the handler. -/
theorem _root_.BonsaiProof.Scheme.Natural.simulateQ_oracle_hash (hg : Natural g)
    (impl : QueryImpl hashSpec n) :
    simulateQ impl (g (OracleComp hashSpec) Hashes.oracle) = g n (Hashes.ofImpl impl) :=
  (hg.map_eq (simulateQ' impl) Hashes.oracle).trans (by rw [map_oracle_simulateQ_hash])

/-- **Naturality for handlers of the experiment's oracles.** -/
theorem _root_.BonsaiProof.Scheme.Natural.simulateQ_oracle (hg : Natural g)
    (impl : QueryImpl gameSpec n) :
    simulateQ impl (g (OracleComp gameSpec) Hashes.oracle) = g n (Hashes.ofImpl (hashPart impl)) :=
  (hg.map_eq (simulateQ' impl) Hashes.oracle).trans (by rw [map_oracle_simulateQ])

/-- **Naturality for tables.** With the hash oracles answered from the table `f`, a specification
function run against the oracles returns the value of the deterministic specification with the
hash functions of `f`. -/
theorem _root_.BonsaiProof.Scheme.Natural.simulateQ_oracle_table (hg : Natural g)
    (f : QueryImpl hashSpec Id) :
    simulateQ (unifFwdAnswerImpl f) (g (OracleComp gameSpec) Hashes.oracle) =
      pure (g Id (Hashes.ofTable f)).run := by
  rw [hg.simulateQ_oracle, ← MonadHom.pure_apply, hg.map_eq]
  rfl

/-- A specification function that the adversary runs itself is the lift of the function run by
the experiment. -/
theorem _root_.BonsaiProof.Scheme.Natural.liftM_adversary (hg : Natural g) :
    (liftM (g (OracleComp gameSpec) Hashes.oracle) : OracleComp (gameSpec + signSpec) α) =
      g (OracleComp (gameSpec + signSpec)) Hashes.oracle :=
  hg.map_eq (MonadHom.ofLift (OracleComp gameSpec) (OracleComp (gameSpec + signSpec)))
    Hashes.oracle

end Natural

/-! ## Cache consistency -/

section Cache

variable {ι : Type} {spec : OracleSpec ι} {α : Type}

/-- A table that agrees with a cache agrees with every smaller cache. -/
theorem agreesWithFn_of_le {c c' : spec.QueryCache} (h : c ≤ c') {f : QueryImpl spec Id}
    (hf : c'.AgreesWithFn f) : c.AgreesWithFn f :=
  fun _ _ ht => hf (h ht)

variable [DecidableEq ι] [∀ t, SampleableType (spec.Range t)]

/-- The cache of a random-oracle run only grows. -/
theorem le_snd_of_mem_support_run_romImpl (oa : OracleComp (unifSpec + spec) α)
    {cache cache' : spec.QueryCache} {a : α}
    (hz : (a, cache') ∈ support ((simulateQ spec.romImpl oa).run cache)) : cache ≤ cache' :=
  le_snd_of_mem_support_run_unifFwdImpl_add_withCaching uniformSampleImpl oa hz

/-- **Cache consistency.** If a run of `oa` against the lazily sampled random oracle, from any
cache, returns `a` and ends with the cache `cache'`, then for every table `f` that agrees with
`cache'`, the run of `oa` that answers the oracle from `f` can return `a` too. The uniform choices
of `oa` stay probabilistic, so the conclusion is membership in a support. -/
theorem mem_support_simulateQ_unifFwdAnswerImpl_of_mem_support_run_romImpl
    (oa : OracleComp (unifSpec + spec) α) {cache cache' : spec.QueryCache} {a : α}
    (hz : (a, cache') ∈ support ((simulateQ spec.romImpl oa).run cache))
    {f : QueryImpl spec Id} (hf : cache'.AgreesWithFn f) :
    a ∈ support (simulateQ (unifFwdAnswerImpl f) oa) := by
  induction oa using OracleComp.inductionOn generalizing cache with
  | pure x =>
    rw [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    simp [(Prod.mk.inj hz).1]
  | query_bind t k ih =>
    rw [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at hz
    obtain ⟨⟨u, c₁⟩, h₁, h₂⟩ := hz
    rw [simulateQ_bind, simulateQ_spec_query, mem_support_bind_iff]
    refine ⟨u, ?_, ih u h₂⟩
    rcases t with n | t
    · simp [unifFwdAnswerImpl]
    · have hc₁ : c₁ t = some u :=
        QueryImpl.withCaching_run_caches uniformSampleImpl t cache (u, c₁) h₁
      have hu : f t = u := hf (le_snd_of_mem_support_run_romImpl (k u) h₂ hc₁)
      subst hu
      change f t ∈ support (pure (f t) : ProbComp (spec.Range t))
      simp

/-- Cache consistency for a computation that is deterministic given the table: its value under
every table that agrees with the final cache is the value that the run returned. -/
theorem eq_of_mem_support_run_romImpl (oa : OracleComp (unifSpec + spec) α)
    {cache cache' : spec.QueryCache} {a : α}
    (hz : (a, cache') ∈ support ((simulateQ spec.romImpl oa).run cache))
    {f : QueryImpl spec Id} (hf : cache'.AgreesWithFn f) {b : α}
    (hb : simulateQ (unifFwdAnswerImpl f) oa = pure b) : b = a := by
  have h := mem_support_simulateQ_unifFwdAnswerImpl_of_mem_support_run_romImpl oa hz hf
  rw [hb, support_pure, Set.mem_singleton_iff] at h
  exact h.symm

end Cache

/-! ### Specification functions read the final cache

`Hashes.ofCache c` evaluates a primitive by looking its point up in the cache `c`, and fails at a
point that `c` does not hold. A specification function that returns `some a` with these hash
functions evaluates only points of `c`. -/

section ReadCache

variable {α : Type} {g : (m : Type → Type) → [Monad m] → Hashes m → m α}
  {c c' : hashSpec.QueryCache} {a : α}

/-- **A run evaluates only points of its final cache.** If a specification function, run against
the lazily sampled random oracle from any cache, returns `a` and ends with the cache `c'`, then
the function with the hash functions read from `c'` returns `a` without failing. -/
theorem _root_.BonsaiProof.Scheme.Natural.ofCache_of_mem_support_run (hg : Natural g)
    (h : (a, c') ∈ support
      ((simulateQ hashSpec.romImpl (g (OracleComp gameSpec) Hashes.oracle)).run c)) :
    g Option (Hashes.ofCache c') = some a := by
  rw [hg.simulateQ_oracle, show hashPart hashSpec.romImpl = hashSpec.randomOracle from rfl,
    ← hg.simulateQ_oracle_hash] at h
  rw [← hg.simulateQ_oracle_hash]
  exact QueryImpl.simulateQ_toPartialImpl_snd_of_mem_support_run_simulateQ_withCaching
    uniformSampleImpl _ h

/-- A successful reading of a cache succeeds, with the same value, on every larger cache. -/
theorem _root_.BonsaiProof.Scheme.Natural.ofCache_mono (hg : Natural g) (hle : c ≤ c')
    (h : g Option (Hashes.ofCache c) = some a) : g Option (Hashes.ofCache c') = some a := by
  rw [← hg.simulateQ_oracle_hash] at h ⊢
  exact QueryCache.simulateQ_toPartialImpl_mono hle _ h

/-- A successful reading of a cache gives the value of the deterministic specification under
every table that agrees with the cache. -/
theorem _root_.BonsaiProof.Scheme.Natural.ofTable_of_ofCache (hg : Natural g)
    (h : g Option (Hashes.ofCache c) = some a)
    {f : QueryImpl hashSpec Id} (hf : c.AgreesWithFn f) : (g Id (Hashes.ofTable f)).run = a := by
  rw [← hg.simulateQ_oracle_hash] at h ⊢
  exact QueryCache.evalWithAnswerFn_eq_of_agreesWithFn hf _ h

/-- **Cache consistency for specification functions.** If a specification function, run against
the lazily sampled random oracle from any cache, returns `a` and ends with the cache `c'`, then
under every table `f` that agrees with `c'` the deterministic specification returns `a`. -/
theorem _root_.BonsaiProof.Scheme.Natural.ofTable_of_mem_support_run (hg : Natural g)
    (h : (a, c') ∈ support
      ((simulateQ hashSpec.romImpl (g (OracleComp gameSpec) Hashes.oracle)).run c))
    {f : QueryImpl hashSpec Id} (hf : c'.AgreesWithFn f) : (g Id (Hashes.ofTable f)).run = a :=
  hg.ofTable_of_ofCache (hg.ofCache_of_mem_support_run h) hf

/-! ### The trace of a specification function lies in the cache -/

/-- The table `f` as a handler that also appends each evaluation to a log: the handler form of
`Hashes.logging`. -/
def logImpl (f : QueryImpl hashSpec Id) : QueryImpl hashSpec (StateT (Array Query) Id) :=
  ⟨fun point => do
    let out ← (f point : Id point.Out)
    modify (·.push ⟨point, out⟩)
    return out⟩

theorem ofImpl_logImpl (f : QueryImpl hashSpec Id) :
    Hashes.ofImpl (logImpl f) = (Hashes.ofTable f).logging :=
  rfl

/-- If the cache `c` settles the computation `oa` at `a` and the table `f` agrees with `c`, then
the logged run of `oa` under `f` returns `a`, and it appends to the log only evaluations that `c`
holds. -/
theorem forall_mem_run_logImpl {f : QueryImpl hashSpec Id} (hf : c.AgreesWithFn f)
    (oa : OracleComp hashSpec α) (h : simulateQ c.toPartialImpl oa = some a) (log : Array Query)
    (hlog : ∀ q ∈ log, c q.point = some q.out) :
    ((simulateQ (logImpl f) oa).run log).run.1 = a ∧
      ∀ q ∈ ((simulateQ (logImpl f) oa).run log).run.2, c q.point = some q.out := by
  induction oa using OracleComp.inductionOn generalizing log with
  | pure x => exact ⟨Option.some.inj h, hlog⟩
  | query_bind t k ih =>
    rw [simulateQ_bind, simulateQ_spec_query] at h
    obtain ⟨u, hu, h⟩ := Option.bind_eq_some_iff.mp h
    rw [QueryCache.toPartialImpl_apply] at hu
    have hfu : f t = u := hf hu
    have hstep : (logImpl f t).run log = pure (u, log.push ⟨t, u⟩) := by
      subst hfu
      rfl
    rw [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, hstep, pure_bind]
    refine ih u h _ fun q hq => ?_
    rcases Array.mem_push.mp hq with hq | rfl
    · exact hlog q hq
    · exact hu

/-- **The trace lies in the cache.** If a specification function with the hash functions read
from the cache `c` returns `a`, and the table `f` agrees with `c`, then the function with the
logging hash functions of `f` returns `a`, and every evaluation in its log is held by `c`. -/
theorem _root_.BonsaiProof.Scheme.Natural.trace_of_ofCache (hg : Natural g)
    (h : g Option (Hashes.ofCache c) = some a)
    {f : QueryImpl hashSpec Id} (hf : c.AgreesWithFn f) :
    ((g (StateT (Array Query) Id) (Hashes.ofTable f).logging).run #[]).run.1 = a ∧
      ∀ q ∈ ((g (StateT (Array Query) Id) (Hashes.ofTable f).logging).run #[]).run.2,
        c q.point = some q.out := by
  rw [← hg.simulateQ_oracle_hash] at h
  rw [← ofImpl_logImpl, ← hg.simulateQ_oracle_hash]
  exact forall_mem_run_logImpl hf _ h #[] (by simp)

/-- `Natural.trace_of_ofCache` for `verifyTrace`: under a table that agrees with a cache that
settles `verify`, every evaluation in the verification trace is held by the cache. -/
theorem verifyTrace_of_ofCache {pk ctx M sig : Bytes} {b : Bool}
    (h : verify (Hashes.ofCache c) pk ctx M sig = some b) {f : QueryImpl hashSpec Id}
    (hf : c.AgreesWithFn f) :
    (verifyTrace (Hashes.ofTable f) pk ctx M sig).run.1 = b ∧
      ∀ q ∈ (verifyTrace (Hashes.ofTable f) pk ctx M sig).run.2, c q.point = some q.out :=
  (natural_verify pk ctx M sig).trace_of_ofCache h hf

end ReadCache

/-! ## The experiment -/

section Experiment

/-- What one run of the experiment computes: the key material, the adversary's output, the log of
its signing queries with their answers, and the verdict of the final verification. -/
structure Transcript where
  K : Vector UInt8 40
  S : Node
  sk : SecretKey
  ctx : Bytes
  M : Bytes
  sig : Bytes
  signed : QueryLog signSpec
  valid : Bool

/-- The public-key bytes that the adversary receives. -/
def Transcript.pk (t : Transcript) : Bytes := t.sk.publicKey.encode

/-- Whether the adversary wins: its output verifies and the pair of its context and its message
was not a signing query. -/
def Transcript.wins (t : Transcript) : Bool := t.valid && !t.signed.wasQueried (t.ctx, t.M)

/-- `Games.experiment`, returning everything it computed instead of the winning bit. -/
def transcript (mode : Mode) (A : Adversary) : OracleComp gameSpec Transcript := do
  let K ← $ᵗ Vector UInt8 40
  let S ← $ᵗ Node
  let sk ← keyGen Hashes.oracle ⟨K⟩ S mode
  let pk := sk.publicKey.encode
  let ((ctx, M, sig), signed) ← runWithLoggedOracle (signingOracle sk) (A.main pk)
  let valid ← verify Hashes.oracle pk ctx M sig
  return { K, S, sk, ctx, M, sig, signed, valid }

/-- The experiment is the winning bit of its transcript. -/
theorem experiment_eq_map_transcript (mode : Mode) (A : Adversary) :
    experiment mode A = Transcript.wins <$> transcript mode A := by
  simp [experiment, transcript, Transcript.wins]

/-- The advantage is the probability that the transcript wins, measured together with the final
cache. An event that every winning transcript and its final cache satisfy bounds the advantage. -/
theorem advantage_eq_prEvent_transcript (mode : Mode) (A : Adversary) :
    advantage mode A =
      Pr{let z ← (simulateQ hashSpec.romImpl (transcript mode A)).run ∅}[z.1.wins = true] := by
  simp [advantage, experiment_eq_map_transcript, StateT.run'_eq]

variable {mode : Mode} {A : Adversary} {cache : hashSpec.QueryCache}

/-- An outcome of the experiment is the winning bit of a transcript with the same final cache. -/
theorem exists_transcript_of_mem_support_run_experiment {b : Bool} {c : hashSpec.QueryCache}
    (h : (b, c) ∈ support ((simulateQ hashSpec.romImpl (experiment mode A)).run cache)) :
    ∃ t : Transcript,
      (t, c) ∈ support ((simulateQ hashSpec.romImpl (transcript mode A)).run cache) ∧
        t.wins = b := by
  rw [experiment_eq_map_transcript, simulateQ_map, StateT.run_map, support_map] at h
  obtain ⟨⟨t, c'⟩, ht, heq⟩ := h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
  exact ⟨t, ht, rfl⟩

/-- A transcript arises from the three stages of the experiment in sequence, each run from the
cache that the previous one left: key generation, the adversary with its signing oracle, and
verification. -/
theorem exists_stages_of_mem_support_run_transcript {z : Transcript × hashSpec.QueryCache}
    (hz : z ∈ support ((simulateQ hashSpec.romImpl (transcript mode A)).run cache)) :
    ∃ c₁ c₂ : hashSpec.QueryCache,
      (z.1.sk, c₁) ∈ support
        ((simulateQ hashSpec.romImpl (keyGen Hashes.oracle ⟨z.1.K⟩ z.1.S mode)).run cache) ∧
      (((z.1.ctx, z.1.M, z.1.sig), z.1.signed), c₂) ∈ support
        ((simulateQ hashSpec.romImpl
          (runWithLoggedOracle (signingOracle z.1.sk) (A.main z.1.pk))).run c₁) ∧
      (z.1.valid, z.2) ∈ support
        ((simulateQ hashSpec.romImpl
          (verify Hashes.oracle z.1.pk z.1.ctx z.1.M z.1.sig)).run c₂) := by
  unfold transcript at hz
  simp only [simulateQ_bind, StateT.run_bind, mem_support_bind_iff, simulateQ_pure,
    StateT.run_pure, support_pure, Set.mem_singleton_iff, simulateQ_romImpl_liftM_run,
    support_map, Set.mem_image] at hz
  obtain ⟨_, ⟨K, -, rfl⟩, _, ⟨S, -, rfl⟩, ⟨sk, c₁⟩, hk, ⟨⟨⟨ctx, M, sig⟩, signed⟩, c₂⟩, ha,
    ⟨valid, c₃⟩, hv, rfl⟩ := hz
  exact ⟨c₁, c₂, hk, ha, hv⟩

/-- The answer of the signing oracle, as a natural family: `sign`, then the encoding. -/
theorem natural_signingOracle (sk : SecretKey) (ctx M : Bytes) :
    Natural fun _ _ H => (·.map Signature.encode) <$> sign H sk ctx M :=
  (natural_sign sk ctx M).map _

/-- **A run of the experiment evaluates only points of its final cache.** Take a run of the
experiment against the lazily sampled random oracle, with transcript `z.1` and final cache `z.2`.
With the hash functions read from `z.2`, failing at every point that `z.2` does not hold:

- key generation from `K` and `S` returns the key of the transcript;
- `sign` under that key returns every answer of the signing oracle, on the context and the
  message of its query;
- `verify` returns the verdict of the transcript on the adversary's output. -/
theorem transcript_reads_cache {z : Transcript × hashSpec.QueryCache}
    (hz : z ∈ support ((simulateQ hashSpec.romImpl (transcript mode A)).run cache)) :
    keyGen (Hashes.ofCache z.2) ⟨z.1.K⟩ z.1.S mode = some z.1.sk ∧
    (∀ e ∈ z.1.signed,
      (·.map Signature.encode) <$> sign (Hashes.ofCache z.2) z.1.sk e.1.1 e.1.2 = some e.2) ∧
    verify (Hashes.ofCache z.2) z.1.pk z.1.ctx z.1.M z.1.sig = some z.1.valid := by
  obtain ⟨c₁, c₂, hk, ha, hv⟩ := exists_stages_of_mem_support_run_transcript hz
  have h₂ : c₂ ≤ z.2 := le_snd_of_mem_support_run_romImpl _ hv
  have h₁ : c₁ ≤ c₂ := le_snd_of_mem_support_run_romImpl _ ha
  refine ⟨?_, fun e he => ?_, ?_⟩
  · exact (natural_keyGen _ _ _).ofCache_mono (h₁.trans h₂)
      ((natural_keyGen _ _ _).ofCache_of_mem_support_run hk)
  · obtain ⟨s₁, s₂, -, hs₂, hmem⟩ :=
      QueryImpl.exists_le_mem_support_run_of_mem_log_add_withLogging hashSpec.romImpl
        (fun ob _ _ h => le_snd_of_mem_support_run_romImpl ob h)
        (signingOracle z.1.sk) (A.main z.1.pk) ha he
    have hsign : signingOracle z.1.sk e.1 =
        (·.map Signature.encode) <$> sign Hashes.oracle z.1.sk e.1.1 e.1.2 := by
      simp [signingOracle]
    rw [hsign] at hmem
    exact (natural_signingOracle _ _ _).ofCache_mono (hs₂.trans h₂)
      ((natural_signingOracle _ _ _).ofCache_of_mem_support_run hmem)
  · exact (natural_verify _ _ _ _).ofCache_of_mem_support_run hv

/-- **The forgery's verification trace consists of oracle queries of the run.** For a run of the
experiment with final cache `z.2` and a table `f` that agrees with `z.2`, every evaluation in the
trace of `verify` on the adversary's output, with the hash functions of `f`, is an entry of
`z.2`: the point was queried during the run and the oracle answered with that result. -/
theorem verifyTrace_mem_cache {z : Transcript × hashSpec.QueryCache}
    (hz : z ∈ support ((simulateQ hashSpec.romImpl (transcript mode A)).run cache))
    {f : QueryImpl hashSpec Id} (hf : z.2.AgreesWithFn f) :
    ∀ q ∈ (verifyTrace (Hashes.ofTable f) z.1.pk z.1.ctx z.1.M z.1.sig).run.2,
      z.2 q.point = some q.out :=
  (verifyTrace_of_ofCache (transcript_reads_cache hz).2.2 hf).2

/-- **The experiment is consistent with every table that extends its final cache.** Take a run of
the experiment against the lazily sampled random oracle, with transcript `z.1` and final cache
`z.2`, and a table `f` that agrees with `z.2`. Then, for the deterministic specification with the
hash functions of `f`:

- key generation from `K` and `S` gives the key of the transcript;
- every answer of the signing oracle is the answer of `sign` under that key, on the context and
  the message of its query;
- `verify` returns the verdict of the transcript on the adversary's output. -/
theorem transcript_consistent {z : Transcript × hashSpec.QueryCache}
    (hz : z ∈ support ((simulateQ hashSpec.romImpl (transcript mode A)).run cache))
    {f : QueryImpl hashSpec Id} (hf : z.2.AgreesWithFn f) :
    (keyGen (Hashes.ofTable f) ⟨z.1.K⟩ z.1.S mode).run = z.1.sk ∧
    (∀ e ∈ z.1.signed,
      (sign (Hashes.ofTable f) z.1.sk e.1.1 e.1.2).run.map Signature.encode = e.2) ∧
    (verify (Hashes.ofTable f) z.1.pk z.1.ctx z.1.M z.1.sig).run = z.1.valid := by
  obtain ⟨hk, hs, hv⟩ := transcript_reads_cache hz
  exact ⟨(natural_keyGen _ _ _).ofTable_of_ofCache hk hf,
    fun e he => (natural_signingOracle _ _ _).ofTable_of_ofCache (hs e he) hf,
    (natural_verify _ _ _ _).ofTable_of_ofCache hv hf⟩

/-- **A win is a forgery against every table that extends the final cache.** If the adversary
wins a run of the experiment with final cache `z.2`, then for every table `f` that agrees with
`z.2`, in the deterministic specification with the hash functions of `f`: the adversary's output
verifies under the public key that key generation gives from `K` and `S`, the pair of its context
and its message differs from the pair of every signing query, and every signing answer is the
answer of `sign` under that key. The signing queries include the refused ones, whose context has
more than 255 bytes. -/
theorem forgery_of_wins {z : Transcript × hashSpec.QueryCache}
    (hz : z ∈ support ((simulateQ hashSpec.romImpl (transcript mode A)).run cache))
    (hwin : z.1.wins = true) {f : QueryImpl hashSpec Id} (hf : z.2.AgreesWithFn f) :
    let sk := (keyGen (Hashes.ofTable f) ⟨z.1.K⟩ z.1.S mode).run
    (verify (Hashes.ofTable f) sk.publicKey.encode z.1.ctx z.1.M z.1.sig).run = true ∧
    ∀ e ∈ z.1.signed, e.1 ≠ (z.1.ctx, z.1.M) ∧
      (sign (Hashes.ofTable f) sk e.1.1 e.1.2).run.map Signature.encode = e.2 := by
  obtain ⟨hk, hs, hv⟩ := transcript_consistent hz hf
  simp only [Transcript.wins, Bool.and_eq_true, Bool.not_eq_true',
    QueryLog.wasQueried_eq_decide_mem_map_fst, decide_eq_false_iff_not, List.mem_map,
    not_exists, not_and] at hwin
  rw [hk]
  exact ⟨hv.trans hwin.1, fun e he => ⟨hwin.2 e he, hs e he⟩⟩

end Experiment

/-! ## Relation to VCVio's EUF-CMA experiment -/

section VCVio

/-- Bonsai as a VCVio signature scheme over the experiment's oracles. A message is the pair of a
context and a message, a public key is a byte string, and a signature is
`Except SignError Bytes`: the signer's answer, an error for a context of more than 255 bytes or
an exhausted counter search. Verification rejects an error. -/
def scheme (mode : Mode) :
    SignatureAlg (OracleComp gameSpec) (Bytes × Bytes) Bytes SecretKey
      (Except SignError Bytes) where
  keygen := do
    let K ← $ᵗ Vector UInt8 40
    let S ← $ᵗ Node
    let sk ← keyGen Hashes.oracle ⟨K⟩ S mode
    return (sk.publicKey.encode, sk)
  sign _ sk query := signingOracle sk query
  verify pk query sig :=
    match sig with
    | .ok sig => verify Hashes.oracle pk query.1 query.2 sig
    | .error _ => pure false

/-- An adversary as a VCVio adversary against `scheme mode`: its context and its message become
the message, and its signature bytes become `.ok`. -/
def toUnforgeable (mode : Mode) (A : Adversary) : (scheme mode).UnforgeableAdversary where
  main pk := (fun out => ((out.1, out.2.1), Except.ok out.2.2)) <$> A.main pk

/-- `Games.experiment` is VCVio's EUF-CMA experiment for `scheme mode`. -/
theorem experiment_eq_unforgeableExperiment (mode : Mode) (A : Adversary) :
    experiment mode A = SignatureAlg.unforgeableExperiment (toUnforgeable mode A) := by
  simp only [experiment, SignatureAlg.unforgeableExperiment, scheme, toUnforgeable,
    SignatureAlg.runWithSigningOracle_eq_runWithLoggedOracle, bind_assoc, pure_bind]
  refine bind_congr fun K => bind_congr fun S => bind_congr fun sk => ?_
  simp only [runWithLoggedOracle, simulateQ_map, WriterT.run_map, bind_map_left]
  refine bind_congr fun out => bind_congr fun valid => ?_
  rw [Bool.and_comm]
  congr!

/-- `Games.advantage` is VCVio's EUF-CMA advantage for `scheme mode` in the random-oracle model
`ProbCompRuntime.rom`. -/
theorem advantage_eq_unforgeableAdvantage (mode : Mode) (A : Adversary) :
    advantage mode A =
      SignatureAlg.unforgeableAdvantage (ProbCompRuntime.rom hashSpec) (toUnforgeable mode A) := by
  rw [SignatureAlg.unforgeableAdvantage, ← experiment_eq_unforgeableExperiment,
    ProbCompRuntime.rom_evalDist, ← prEvent_eq_evalDist_singleton]
  simp [advantage]

end VCVio

end BonsaiProof.StandardModel
