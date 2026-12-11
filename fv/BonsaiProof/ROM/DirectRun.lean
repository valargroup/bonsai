import BonsaiProof.ROM.CollisionProvenance
import BonsaiProof.ROM.Target
import BonsaiProof.ROM.ForgedTrace
import BonsaiProof.Scheme.SpecLemmas

/-!
# The run of the direct finish

The run of the direct finish and its one decomposition: the experiment up to the end of the phase
before the adversary, and the rest. Every event bound of the direct finish takes the facts about
the run from this file.

- `honestStructure sk` is the honest structure on the path of every one of the `2^32` positions
  (`structureOn` over `allPositions`), and `directPre sk` is this computation in the
  experiment: the phase before the adversary, in both key modes.
- `directExp mode A` is the instrumented experiment with the phase `directPre` and no completion
  phase, `directBody mode A K S` is this experiment after the sampling of `K` and `S`, and
  `directRun mode A` is `directExp mode A` run against the random oracle with owners from the
  empty cache.
- `directPrefix mode` is the run up to the end of the phase `directPre`, and `directSuffix A y` is
  the rest, from the key material and the state `y`. `directRun_eq_prefix_bind` and
  `exists_prefix_of_mem_support` split the run. `advRun sk oa s` is the adversary's stage, with
  `advRun_ambient` and `advRun_sign` for one query of the adversary, and
  `advRun_sign_of_not_valid` for a signing query that the signer refuses.
- `PrefixFacts mode y` and `directPrefix_facts`: at the end of the phase, every logged point is
  cached and every cached point is logged, every owner is key generation or the phase, the cache
  settles the honest structure, a table that agrees with the cache gives the key, and every logged
  point is an evaluation of key generation or of the honest structure under such a table.
- `directSuffix_run` and `directSuffix_le`: the rest is the adversary's stage followed by the
  final verification, and it extends the log and the cache. It makes at most `q` hash queries
  with non-honest owners (`isQueryBoundP_instrumentedSuffix`).
- `tableOf c` is the table that extends the cache `c` with zero answers. A winning run is read
  under the table of its final cache.
- Facts on the run: `sk_S_mode_of_mem_support` and `keyGen_tableOf` (the key),
  `exists_cache_of_pre` and `honest_owner_of_evaluated` (the calls of the honest structure have
  honest owners), `honest_point_mem_trace` (every honestly sampled point is an evaluation of key
  generation, of the honest structure or of `signMessageWithContext` on some M'),
  `cached_of_verify_evaluated` and `verifySignature_of_wins` (the final verification), and
  `logged_after_prefix` (a point cached at the end with a non-honest owner is sampled after the
  phase).
- **Contexts.** The adversary signs and forges pairs of a context and a message, and the scheme
  hashes M', the message with its context. The facts on the run are stated on M': a winning
  output has an M' that `verifySignature` accepts and that is not a signed M'
  (`verifySignature_of_wins`), the entries of the signing log over M' (`Transcript.signedList`)
  are the answers of `signMessageWithContext` (`signedList_of_agrees`), and there are at most
  `qs` of them (`signedList_length_le`). A signing query with a context of more than 255 bytes
  is logged in `signed`, makes no hash query and is not in `signedList`.
- `prEvent_directRun_targetHit_le` is the designated-target lemma of `BonsaiProof/ROM/Target.lean`
  on the run, with the targets designated at the end of the phase. `prEvent_directRun_le_of_body`
  moves a bound that holds after the sampling of `K` and `S` to the run.
-/

open OracleSpec OracleComp ENNReal

namespace BonsaiProof.ROM

open BonsaiSpec.Scheme BonsaiSpec.Security.Oracle BonsaiSpec.Security.Games BonsaiProof.Scheme
  BonsaiProof.StandardModel

/-! ## The honest structure of all positions -/

/-- All `2^32` positions. -/
def allPositions : List UInt32 := (List.range UInt32.size).map UInt32.ofNat

/-- Every position is in `allPositions`. -/
theorem mem_allPositions (J : UInt32) : J ∈ allPositions :=
  List.mem_map.mpr ⟨J.toNat, List.mem_range.mpr J.toNat_lt, by simp⟩

/-- **The honest structure of a key**: the honest structure on the path of every position, as a
computation in any monad. It is the phase before the adversary of the direct finish. -/
def honestStructure (sk : SecretKey) (m : Type → Type) [Monad m] (H : Hashes m) : m Unit :=
  structureOn H sk.toSeeds allPositions

/-- The honest structure is natural in the monad. -/
theorem natural_honestStructure (sk : SecretKey) : Natural (honestStructure sk) :=
  natural_structureOn sk.toSeeds allPositions

/-- If an iteration in `Option` succeeds, every step succeeds. -/
theorem forM_option_mem {α : Type} {f : α → Option Unit} {l : List α}
    (h : l.forM f = some ()) {a : α} (ha : a ∈ l) : f a = some () := by
  induction l with
  | nil => cases ha
  | cons b l ih =>
    change (f b >>= fun _ => l.forM f) = some () at h
    cases hb : f b with
    | none => simp [hb] at h
    | some u =>
      rw [hb] at h
      rcases List.mem_cons.mp ha with rfl | ha
      · exact hb
      · exact ih h ha

/-! ## The table of a cache -/

/-- The table that answers a cached point with the cached answer and every other point with
zeros. -/
def tableOf (c : hashSpec.QueryCache) : QueryImpl hashSpec Id :=
  ⟨fun point => (c point).getD (zeroOut point)⟩

theorem tableOf_agrees (c : hashSpec.QueryCache) : c.AgreesWithFn (tableOf c) := by
  intro point out h
  simp [tableOf, h]

/-! ## The run, its prefix and its suffix -/

/-- The phase before the adversary of the direct finish: the honest structure of all positions,
in the experiment. -/
abbrev directPre (sk : SecretKey) : OracleComp gameSpec Unit :=
  honestStructure sk (OracleComp gameSpec) Hashes.oracle

/-- The experiment of the direct finish over owner-tagged queries: the instrumented experiment
with the phase `directPre` and no completion phase. -/
abbrev directExp (mode : Mode) (A : Adversary) : OracleComp ownedGameSpec Transcript :=
  instrumented mode A directPre fun _ => pure ()

/-- The experiment of the direct finish after the sampling of `K` and `S`. -/
abbrev directBody (mode : Mode) (A : Adversary) (K : Vector UInt8 40) (S : Node) :
    OracleComp ownedGameSpec Transcript :=
  instrumentedBody mode A directPre (fun _ => pure ()) K S

/-- The experiment of the direct finish samples `K` and `S` and then runs `directBody`. -/
theorem directExp_eq_body (mode : Mode) (A : Adversary) :
    directExp mode A = (do
      let K ← $ᵗ Vector UInt8 40
      let S ← $ᵗ Node
      directBody mode A K S) :=
  rfl

/-- The instrumented experiment of the direct finish, run against the random oracle with owners
from the empty cache: the honest structure of all positions is computed before the adversary
runs, and there is no completion phase. The result is the transcript and the final state (cache
and log of owners). -/
def directRun (mode : Mode) (A : Adversary) : ProbComp (Transcript × OwnedCache Owner hashSpec) :=
  (simulateQ (ownedRomImpl Owner hashSpec) (directExp mode A)).run OwnedCache.empty

/-- The run of the direct finish up to the end of the phase before the adversary: the key
material and the state. -/
def directPrefix (mode : Mode) :
    ProbComp ((Vector UInt8 40 × Node × SecretKey) × OwnedCache Owner hashSpec) :=
  (simulateQ (ownedRomImpl Owner hashSpec) (instrumentedPrefix mode directPre)).run
    OwnedCache.empty

/-- The run of the direct finish from the adversary on, from the key material and the state
`y`. -/
def directSuffix (A : Adversary)
    (y : (Vector UInt8 40 × Node × SecretKey) × OwnedCache Owner hashSpec) :
    ProbComp (Transcript × OwnedCache Owner hashSpec) :=
  (simulateQ (ownedRomImpl Owner hashSpec) (instrumentedSuffix A (fun _ => pure ()) y.1)).run y.2

/-- The adversary's stage against the random oracle with owners, from the state `s`. -/
noncomputable abbrev advRun (sk : SecretKey) {α : Type} (oa : OracleComp (gameSpec + signSpec) α)
    (s : OwnedCache Owner hashSpec) :
    ProbComp ((α × QueryLog signSpec) × OwnedCache Owner hashSpec) :=
  (simulateQ (ownedRomImpl Owner hashSpec)
    (runWithLoggedOracle (ownedSigningOracle sk) (simulateQ advTagImpl oa))).run s

/-- An ambient query of the adversary, then the rest. -/
theorem advRun_ambient (sk : SecretKey) {α : Type} (t : gameSpec.Domain) (t' : ownedGameSpec.Domain)
    (cast : ownedGameSpec.Range t' → gameSpec.Range t)
    (ht : advTagImpl (.inl t) = cast <$> liftM ((ownedGameSpec + signSpec).query (.inl t')))
    (k : gameSpec.Range t → OracleComp (gameSpec + signSpec) α) (s : OwnedCache Owner hashSpec) :
    advRun sk (liftM ((gameSpec + signSpec).query (.inl t)) >>= k) s =
      (ownedRomImpl Owner hashSpec t').run s >>= fun z => advRun sk (k (cast z.1)) z.2 := by
  unfold advRun
  rw [simulateQ_bind, simulateQ_spec_query, ht, runWithLoggedOracle_def, simulateQ_bind,
    simulateQ_map, simulateQ_spec_query]
  simp [QueryImpl.passthrough_add, runWithLoggedOracle_def]

/-- A signing query of the adversary, then the rest. The query is logged with its answer,
whether or not its context is valid. -/
theorem advRun_sign (sk : SecretKey) {α : Type} (query : Bytes × Bytes)
    (k : Except SignError Bytes → OracleComp (gameSpec + signSpec) α)
    (s : OwnedCache Owner hashSpec) :
    advRun sk (liftM ((gameSpec + signSpec).query (.inr query)) >>= k) s =
      (simulateQ (ownedRomImpl Owner hashSpec) (ownedSigningOracle sk query)).run s >>= fun z =>
        (fun z' => ((z'.1.1, ⟨query, z.1⟩ :: z'.1.2), z'.2)) <$> advRun sk (k z.1) z.2 := by
  unfold advRun
  rw [simulateQ_bind, simulateQ_spec_query,
    show advTagImpl (.inr query) =
      liftM ((ownedGameSpec + signSpec).query (.inr query)) from rfl,
    runWithLoggedOracle_def, simulateQ_bind, simulateQ_spec_query]
  simp [QueryImpl.passthrough_add, runWithLoggedOracle_def]

/-- A signing query of the adversary with a context of more than 255 bytes, then the rest: the
query is refused and logged, and the state of the oracle is unchanged. -/
theorem advRun_sign_of_not_valid (sk : SecretKey) {α : Type} {query : Bytes × Bytes}
    (h : validContext query = false)
    (k : Except SignError Bytes → OracleComp (gameSpec + signSpec) α)
    (s : OwnedCache Owner hashSpec) :
    advRun sk (liftM ((gameSpec + signSpec).query (.inr query)) >>= k) s =
      (fun z' => ((z'.1.1, ⟨query, .error .contextTooLong⟩ :: z'.1.2), z'.2)) <$>
        advRun sk (k (.error .contextTooLong)) s := by
  rw [advRun_sign, ownedSigningOracle_of_not_valid sk h, simulateQ_pure, StateT.run_pure,
    pure_bind]

/-- The run of the direct finish is its part before the adversary followed by the rest. -/
theorem directRun_eq_prefix_bind (mode : Mode) (A : Adversary) :
    directRun mode A = directPrefix mode >>= directSuffix A := by
  unfold directRun directExp directPrefix directSuffix
  rw [instrumented_eq_prefix_bind, simulateQ_bind, StateT.run_bind]

section Run

variable {mode : Mode} {A : Adversary} {q qs : ℕ}

/-- A run of the rest from a state at the end of the phase is a run of the direct finish. -/
theorem mem_support_directRun
    {y : (Vector UInt8 40 × Node × SecretKey) × OwnedCache Owner hashSpec}
    (hy : y ∈ support (directPrefix mode)) {z : Transcript × OwnedCache Owner hashSpec}
    (hz : z ∈ support (directSuffix A y)) : z ∈ support (directRun mode A) := by
  rw [directRun_eq_prefix_bind, mem_support_bind_iff]
  exact ⟨y, hy, hz⟩

/-- Every run of the direct finish passes through a state at the end of the phase. -/
theorem exists_prefix_of_mem_support {z : Transcript × OwnedCache Owner hashSpec}
    (hz : z ∈ support (directRun mode A)) :
    ∃ y ∈ support (directPrefix mode), z ∈ support (directSuffix A y) := by
  rwa [directRun_eq_prefix_bind, mem_support_bind_iff] at hz

/-- **An event bounded after the sampling of `K` and `S`.** A bound on an event of the public
seed and of the final result and state that holds for every `K` and `S`, on the experiment after
their sampling, holds on the run of the direct finish. -/
theorem prEvent_directRun_le_of_body
    {P : Node → Transcript × OwnedCache Owner hashSpec → Prop} {b : ℝ≥0∞}
    (h : ∀ K S, Pr{let z ← (simulateQ (ownedRomImpl Owner hashSpec)
      (directBody mode A K S)).run OwnedCache.empty}[P S z] ≤ b) :
    Pr{let z ← directRun mode A}[P z.1.S z] ≤ b := by
  unfold directRun
  rw [directExp_eq_body]
  simp only [simulateQ_bind, StateT.run_bind, ownedRomImpl_run_liftM, bind_map_left]
  refine prEvent_bind_le_of_forall_le _ _ _ fun K =>
    prEvent_bind_le_of_forall_le _ _ _ fun S => ?_
  refine (prEvent_mono_of_support _ _ _ fun z hz hP => ?_).trans (h K S)
  rw [(mem_support_run_instrumented_of_body hz).2] at hP
  exact hP

/-! ## The end of the phase before the adversary -/

/-- **The state at the end of the phase before the adversary**, for the key material `y.1` (the
key `K`, the public seed and the signing key) and the state `y.2`. -/
structure PrefixFacts (mode : Mode)
    (y : (Vector UInt8 40 × Node × SecretKey) × OwnedCache Owner hashSpec) : Prop where
  /-- Every logged point is cached. -/
  logged : y.2.Logged
  /-- Every cached point is logged. -/
  covered : y.2.Covered
  /-- No hash query had a non-honest owner. -/
  count : otherCount Owner.honest y.2 = 0
  /-- Every owner is key generation or the phase. -/
  owner : ∀ e ∈ y.2.log, e.1 = Owner.keyGen ∨ e.1 = Owner.pre
  /-- The cache settles the honest structure of the key, at every position. -/
  settled : ∀ J : UInt32, structureAt (Hashes.ofCache y.2.cache) y.1.2.2.toSeeds J = some ()
  /-- Under a table that agrees with the cache, key generation gives the key. -/
  key : ∀ {f : QueryImpl hashSpec Id}, y.2.cache.AgreesWithFn f →
    (keyGen (Hashes.ofTable f) ⟨y.1.1⟩ y.1.2.1 mode).run = y.1.2.2
  /-- Under a table that agrees with the cache, every logged point is an evaluation of key
  generation or of the honest structure. -/
  evaluated : ∀ {f : QueryImpl hashSpec Id}, y.2.cache.AgreesWithFn f → ∀ e ∈ y.2.log,
    (∃ q ∈ trace (keyGen (Hashes.ofTable f).logging ⟨y.1.1⟩ y.1.2.1 mode), q.point = e.2) ∨
    ∃ q ∈ trace (honestStructure y.1.2.2 (StateT (Array Query) Id) (Hashes.ofTable f).logging),
      q.point = e.2

namespace PrefixFacts

variable {y : (Vector UInt8 40 × Node × SecretKey) × OwnedCache Owner hashSpec}

/-- Every owner is honest. -/
theorem honest (h : PrefixFacts mode y) : ∀ e ∈ y.2.log, e.1.honest = true :=
  honest_of_otherCount_eq_zero Owner.honest h.count

/-- The public seed of the key is the sampled seed, and its mode is the mode of the
experiment. -/
theorem S_mode (h : PrefixFacts mode y) : y.1.2.2.S = y.1.2.1 ∧ y.1.2.2.mode = mode := by
  rw [← h.key (tableOf_agrees y.2.cache)]
  exact ⟨rfl, rfl⟩

end PrefixFacts

/-- **The end of the phase before the adversary.** This is the one place that reads the stages of
key generation and of the phase off the experiment. -/
theorem directPrefix_facts
    {y : (Vector UInt8 40 × Node × SecretKey) × OwnedCache Owner hashSpec}
    (hy : y ∈ support (directPrefix mode)) : PrefixFacts mode y := by
  have hcount : otherCount Owner.honest y.2 = 0 := Nat.le_zero.mp
    (otherCount_le_of_mem_support_run Owner.honest (isQueryBoundP_instrumentedPrefix mode _)
      OwnedCache.empty hy)
  have hlogged : y.2.Logged := logged_of_mem_support_run _ logged_empty hy
  have hcov : y.2.Covered := covered_of_mem_support_run _ covered_empty hy
  unfold directPrefix instrumentedPrefix at hy
  simp only [simulateQ_bind, StateT.run_bind, mem_support_bind_iff, simulateQ_pure,
    StateT.run_pure, support_pure, Set.mem_singleton_iff, ownedRomImpl_run_liftM, support_map,
    Set.mem_image] at hy
  obtain ⟨_, ⟨K, -, rfl⟩, _, ⟨S, -, rfl⟩, ⟨sk, s₁⟩, hk, ⟨_, s₁'⟩, hp, rfl⟩ := hy
  dsimp only at hk hp hcount hlogged hcov
  obtain ⟨hkrun, extk, hextk, hownk⟩ := tagged_run _ _ hk
  obtain ⟨hprun, extp, hextp, hownp⟩ := tagged_run _ _ hp
  have hl₁ : s₁.Logged := logged_of_mem_support_run _ logged_empty hk
  have hle : s₁.cache ≤ s₁'.cache := (le_of_mem_support_run _ hp).2
  have hmem : ∀ e ∈ s₁'.log, e ∈ extp ∨ e ∈ extk := by
    intro e he
    rw [hextp, hextk] at he
    simp only [List.mem_append] at he
    rcases he with h | h | h
    · exact .inl h
    · exact .inr h
    · simp [OwnedCache.empty] at h
  refine ⟨hlogged, hcov, hcount, fun e he => ?_,
    fun J => forM_option_mem ((natural_honestStructure sk).ofCache_of_mem_support_run hprun)
      (mem_allPositions J),
    fun hf => (natural_keyGen _ _ _).ofTable_of_mem_support_run hkrun (agreesWithFn_of_le hle hf),
    fun hf e he => ?_⟩
  · rcases hmem e he with h | h
    · exact .inr (hownp e h).1
    · exact .inl (hownk e h).1
  · rcases hmem e he with h | h
    · exact .inr ((natural_honestStructure sk).sampled_mem_trace hprun hf (hownp e h).2
        (hlogged e he))
    · exact .inl ((natural_keyGen ⟨K⟩ S mode).sampled_mem_trace hkrun (agreesWithFn_of_le hle hf)
        (hownk e h).2 (hl₁ e (by rw [hextk]; exact List.mem_append_left _ h)))

/-! ## From the adversary on -/

/-- The rest of the run extends the log and the cache of the state at the end of the phase. -/
theorem directSuffix_le
    {y : (Vector UInt8 40 × Node × SecretKey) × OwnedCache Owner hashSpec}
    {z : Transcript × OwnedCache Owner hashSpec} (hz : z ∈ support (directSuffix A y)) :
    y.2.log <:+ z.2.log ∧ y.2.cache ≤ z.2.cache :=
  le_of_mem_support_run _ hz

/-- **The rest of the run** is the adversary's stage followed by the final verification: the
transcript holds the key material and the signing log of the adversary's stage, and the
verification extends the log by entries of its own and extends the cache. This is the one place
that reads the stages of the adversary and of the verification off the experiment. -/
theorem directSuffix_run
    {y : (Vector UInt8 40 × Node × SecretKey) × OwnedCache Owner hashSpec}
    {z : Transcript × OwnedCache Owner hashSpec} (hz : z ∈ support (directSuffix A y)) :
    ∃ a ∈ support (advRun y.1.2.2 (A.main y.1.2.2.publicKey.encode) y.2), z.1.K = y.1.1 ∧
      z.1.S = y.1.2.1 ∧ z.1.sk = y.1.2.2 ∧ z.1.signed = a.1.2 ∧ ∃ ext, z.2.log = ext ++ a.2.log ∧
        (∀ e ∈ ext, e.1 = Owner.verify) ∧ a.2.cache ≤ z.2.cache := by
  unfold directSuffix instrumentedSuffix at hz
  simp only [simulateQ_bind, StateT.run_bind, mem_support_bind_iff, simulateQ_pure,
    StateT.run_pure, support_pure, Set.mem_singleton_iff, tagged_pure] at hz
  obtain ⟨a, ha, ⟨valid, s₃⟩, hv, _, rfl, rfl⟩ := hz
  obtain ⟨-, ext, hext, hown⟩ := tagged_run _ _ hv
  exact ⟨a, ha, rfl, rfl, rfl, rfl, ext, hext, fun e he => (hown e he).1,
    (le_of_mem_support_run _ hv).2⟩

/-- The key of the transcript is the key at the end of the phase. -/
theorem sk_of_mem_support_directSuffix
    {y : (Vector UInt8 40 × Node × SecretKey) × OwnedCache Owner hashSpec}
    {z : Transcript × OwnedCache Owner hashSpec} (hz : z ∈ support (directSuffix A y)) :
    z.1.sk = y.1.2.2 := by
  obtain ⟨-, -, -, -, h, -⟩ := directSuffix_run hz
  exact h

/-- A point that is cached at the end of the run is logged, and if its owner is not honest it was
sampled after the phase before the adversary. -/
theorem logged_after_prefix
    {y : (Vector UInt8 40 × Node × SecretKey) × OwnedCache Owner hashSpec}
    (hy : y ∈ support (directPrefix mode)) {z : Transcript × OwnedCache Owner hashSpec}
    (hz : z ∈ support (directSuffix A y)) {point : Point}
    (hc : (z.2.cache point).isSome = true) :
    ∃ o : Owner, (o, point) ∈ z.2.log ∧ (o.honest = false → y.2.cache point = none) := by
  have hp := directPrefix_facts hy
  obtain ⟨o, ho⟩ := covered_of_mem_support_run _ hp.covered hz _ hc
  refine ⟨o, ho, fun hoh => (mem_log_of_mem_support_run _ hz _ ho).resolve_left fun hmem => ?_⟩
  have := hp.honest _ hmem
  rw [hoh] at this
  cases this

/-- **Targets designated at the end of the phase before the adversary.** The designated-target
lemma `prEvent_bind_targetHit_le` on the run of the direct finish: let the targets `tgt x s₁`
be a function of the key material `x` and of the state `s₁` at the end of the phase. If the event
`E` of the final result and state implies a hit of these targets by a point sampled after `s₁`,
then `E` has probability at most `q * ε`. -/
theorem prEvent_directRun_targetHit_le {W T : Type} {tw : Point → Option W}
    {tag : (t : Point) → hashSpec.Range t → T} {ε : ℝ≥0∞}
    (hunif : ∀ t, (tw t).isSome = true → ∀ v : T,
      Pr{let u ← ($ᵗ hashSpec.Range t : ProbComp (hashSpec.Range t))}[tag t u = v] ≤ ε)
    (hA : A.QueryBound q qs)
    (tgt : Vector UInt8 40 × Node × SecretKey → OwnedCache Owner hashSpec → W → Option T)
    (E : Transcript × OwnedCache Owner hashSpec → Prop)
    (hE : ∀ y ∈ support (directPrefix mode), ∀ z ∈ support (directSuffix A y),
      E z → TargetHit Owner.honest tw tag (tgt y.1 y.2) y.2 z.2) :
    Pr{let z ← directRun mode A}[E z] ≤ q * ε := by
  unfold directRun directExp
  rw [instrumented_eq_prefix_bind]
  exact prEvent_bind_targetHit_le hunif (instrumentedPrefix mode directPre)
    (instrumentedSuffix A fun _ => pure ()) (isQueryBoundP_instrumentedSuffix hA _) logged_empty
    tgt E hE

/-! ## Facts on the run -/

/-- The public seed of the key of a transcript is the sampled seed, and its mode is the mode of
the experiment. -/
theorem sk_S_mode_of_mem_support {pre : SecretKey → OracleComp gameSpec Unit}
    {post : Transcript → OracleComp gameSpec Unit} {z : Transcript × OwnedCache Owner hashSpec}
    (hz : z ∈ support ((simulateQ (ownedRomImpl Owner hashSpec)
      (instrumented mode A pre post)).run OwnedCache.empty)) :
    z.1.sk.S = z.1.S ∧ z.1.sk.mode = mode := by
  have hk : (keyGen (Hashes.ofTable (tableOf z.2.cache)) ⟨z.1.K⟩ z.1.S mode).run = z.1.sk :=
    (natural_keyGen _ _ _).ofTable_of_ofCache
      (transcriptWith_reads_cache (mem_support_run_transcriptWith hz)).1 (tableOf_agrees _)
  rw [← hk]
  exact ⟨rfl, rfl⟩

/-- Under a table that agrees with the final cache, key generation gives the key of the
transcript. -/
theorem keyGen_of_agrees {z : Transcript × OwnedCache Owner hashSpec}
    (hz : z ∈ support (directRun mode A)) {f : QueryImpl hashSpec Id}
    (hf : z.2.cache.AgreesWithFn f) : (keyGen (Hashes.ofTable f) ⟨z.1.K⟩ z.1.S mode).run = z.1.sk :=
  (natural_keyGen _ _ _).ofTable_of_ofCache
    (transcriptWith_reads_cache (mem_support_run_transcriptWith hz)).1 hf

/-- Under the table of the final cache, key generation gives the key of the transcript. -/
theorem keyGen_tableOf {z : Transcript × OwnedCache Owner hashSpec}
    (hz : z ∈ support (directRun mode A)) :
    (keyGen (Hashes.ofTable (tableOf z.2.cache)) ⟨z.1.K⟩ z.1.S mode).run = z.1.sk :=
  keyGen_of_agrees hz (tableOf_agrees _)

/-- **The cache at the end of the phase before the adversary.** In a run of the direct finish there
is a cache, part of the final cache, that settles the honest structure of the key of the transcript
at every position, and all of whose points are logged in the final state with an honest owner. So
every point that the honest structure evaluates is sampled by an honest owner. -/
theorem exists_cache_of_pre {z : Transcript × OwnedCache Owner hashSpec}
    (hz : z ∈ support (directRun mode A)) :
    ∃ c : hashSpec.QueryCache, c ≤ z.2.cache ∧
      (∀ J : UInt32, structureAt (Hashes.ofCache c) z.1.sk.toSeeds J = some ()) ∧
      ∀ point, (c point).isSome = true → ∃ o : Owner, o.honest = true ∧ (o, point) ∈ z.2.log := by
  obtain ⟨y, hy, hz⟩ := exists_prefix_of_mem_support hz
  have hp := directPrefix_facts hy
  obtain ⟨hlog, hle⟩ := directSuffix_le hz
  rw [sk_of_mem_support_directSuffix hz]
  exact ⟨y.2.cache, hle, hp.settled, fun point hc =>
    let ⟨o, ho⟩ := hp.covered point hc
    ⟨o, hp.honest _ ho, hlog.subset ho⟩⟩

/-- **Every honestly sampled point is an evaluation of an honest phase.** In a run of the direct
finish, with a table `f` that agrees with the final cache: every point that the log gives an
honest owner is an evaluation, with the logging hash functions of `f`, of key generation, of the
honest structure, or of signing some message with its context `M'`: the signing oracle evaluates
`signMessageWithContext` on the encoding of its query, and nothing on a refused query. -/
theorem honest_point_mem_trace {z : Transcript × OwnedCache Owner hashSpec}
    (hz : z ∈ support (directRun mode A)) {f : QueryImpl hashSpec Id}
    (hf : z.2.cache.AgreesWithFn f) {o : Owner} {point : Point}
    (hmem : (o, point) ∈ z.2.log) (ho : o.honest = true) :
    (∃ q ∈ trace (keyGen (Hashes.ofTable f).logging ⟨z.1.K⟩ z.1.S mode), q.point = point) ∨
    (∃ q ∈ trace (honestStructure z.1.sk (StateT (Array Query) Id) (Hashes.ofTable f).logging),
      q.point = point) ∨
    ∃ M', ∃ q ∈ trace (signMessageWithContext (Hashes.ofTable f).logging z.1.sk M'),
      q.point = point := by
  obtain ⟨y, hy, hz⟩ := exists_prefix_of_mem_support hz
  have hp := directPrefix_facts hy
  obtain ⟨a, ha, hK, hS, hsk, -, ext, hext, hown, hle⟩ := directSuffix_run hz
  obtain ⟨exta, hexta, howna⟩ := adversary_stage _ _ hp.logged ha
  rw [hK, hS, hsk]
  rw [hext, hexta] at hmem
  simp only [List.mem_append] at hmem
  rcases hmem with hm | hm | hm
  · rw [show o = Owner.verify from hown _ hm] at ho
    cases ho
  · rcases howna _ hm with h | ⟨-, query, ca, cb, r, hrun, hn, hsome, hle'⟩
    · rw [show o = Owner.adversary from h] at ho
      cases ho
    · have hsign : signingOracle y.1.2.2 query =
          (·.map Signature.encode) <$> sign Hashes.oracle y.1.2.2 query.1 query.2 := by
        simp [signingOracle]
      rw [hsign] at hrun
      obtain ⟨q, hq, hqp⟩ :=
        (natural_signingOracle y.1.2.2 query.1 query.2).sampled_mem_trace hrun
          (agreesWithFn_of_le (hle'.trans hle) hf) hn hsome
      rw [trace_map] at hq
      obtain ⟨M', -, hq'⟩ := exists_trace_signMessageWithContext _ _ hq
      exact .inr (.inr ⟨M', q, hq', hqp⟩)
  · rcases hp.evaluated (agreesWithFn_of_le (directSuffix_le hz).2 hf) _ hm with h | h
    · exact .inl h
    · exact .inr (.inl h)

/-- **Calls of the honest structure have honest owners.** In a run of the direct finish, with a
table `f` that agrees with the final cache: the point of every call that the honest structure at
a position `J` evaluates under `f` is logged in the final state with an honest owner. With
`path_evaluated` and `digit_evaluated` this covers the honest calls of the
collision events and the accepted honest digit-hash calls. -/
theorem honest_owner_of_evaluated {z : Transcript × OwnedCache Owner hashSpec}
    (hz : z ∈ support (directRun mode A)) {f : QueryImpl hashSpec Id}
    (hf : z.2.cache.AgreesWithFn f) (J : UInt32) {c : Call}
    (hc : Evaluated (trace (structureAt (Hashes.ofTable f).logging z.1.sk.toSeeds J)) c) :
    ∃ o : Owner, o.honest = true ∧ (o, c.point) ∈ z.2.log := by
  obtain ⟨c₀, hle, hgc, hown⟩ := exists_cache_of_pre hz
  have htr := ((natural_structureAt _ _).trace_of_ofCache (hgc J) (agreesWithFn_of_le hle hf)).2
  obtain ⟨q, hq, hqp⟩ := hc
  exact hown _ (by rw [← hqp, htr q (mem_trace.mp hq)]; rfl)

/-- **Calls of the verification are cached.** In a run of the direct finish, with a table `f`
that agrees with the final cache: if the adversary's context and message have the encoding `M'`
and its signature decodes to `σ`, the point of every call that `verifySignature` evaluates on
`M'` and `σ` under `f` is in the final cache. With `forged_evaluated` and
`forged_digit_evaluated` this covers the forged calls of the collision events. -/
theorem cached_of_verify_evaluated {z : Transcript × OwnedCache Owner hashSpec}
    (hz : z ∈ support (directRun mode A)) {f : QueryImpl hashSpec Id}
    (hf : z.2.cache.AgreesWithFn f) {M' : Bytes}
    (hM' : messageWithContext z.1.ctx z.1.M = some M') {σ : Signature}
    (hσ : Signature.decode z.1.sig = some σ) {c : Call}
    (hc : Evaluated
      (trace (verifySignature (Hashes.ofTable f).logging z.1.sk.publicKey M' σ)) c) :
    (z.2.cache c.point).isSome = true := by
  have htv := (verifyTrace_of_ofCache
    (transcriptWith_reads_cache (mem_support_run_transcriptWith hz)).2.2 hf).2
  obtain ⟨q, hq, hqp⟩ := hc
  rw [← trace_verify (Hashes.ofTable f) z.1.pk z.1.ctx z.1.M z.1.sig _ M' σ
    (SpecLemmas.PublicKey.decode_encode _) hM' hσ] at hq
  rw [← hqp, htv q hq]
  rfl

/-- **The verification of a winning run.** In a winning run of the direct finish the adversary's
context and message have an encoding `M'`, its signature decodes to some `σ`, `M'` is not a
signed message with its context, and for every table `f` that agrees with the final cache,
`verifySignature` accepts `σ` on `M'` under the public key of the transcript with the hash
functions of `f`. -/
theorem verifySignature_of_wins {z : Transcript × OwnedCache Owner hashSpec}
    (hz : z ∈ support (directRun mode A)) (hwin : z.1.wins = true) :
    ∃ M' σ, messageWithContext z.1.ctx z.1.M = some M' ∧ Signature.decode z.1.sig = some σ ∧
      M' ∉ z.1.signedList.map Prod.fst ∧
      ∀ {f : QueryImpl hashSpec Id}, z.2.cache.AgreesWithFn f →
        (verifySignature (Hashes.ofTable f) z.1.sk.publicKey M' σ).run = true := by
  obtain ⟨M', hM', hfresh, h⟩ := forgery_of_wins_signedList hz hwin
  obtain ⟨-, ⟨σ, hσ, -⟩, -⟩ := h (tableOf_agrees z.2.cache)
  refine ⟨M', σ, hM', hσ, hfresh, fun {f} hf => ?_⟩
  obtain ⟨-, ⟨σ', hσ', hvs⟩, -⟩ := h hf
  obtain rfl : σ = σ' := Option.some.inj (hσ.symm.trans hσ')
  exact hvs

/-- The verification of a winning run, for a given encoding `M'` of the adversary's context and
message and a given decoding `σ` of its signature: `M'` is not a signed message with its context,
and `verifySignature` accepts `σ` on `M'` under every table that agrees with the final cache. -/
theorem verifySignature_of_wins_of {z : Transcript × OwnedCache Owner hashSpec}
    (hz : z ∈ support (directRun mode A)) (hwin : z.1.wins = true) {M' : Bytes}
    (hM' : messageWithContext z.1.ctx z.1.M = some M') {σ : Signature}
    (hσ : Signature.decode z.1.sig = some σ) :
    M' ∉ z.1.signedList.map Prod.fst ∧
      ∀ {f : QueryImpl hashSpec Id}, z.2.cache.AgreesWithFn f →
        (verifySignature (Hashes.ofTable f) z.1.sk.publicKey M' σ).run = true := by
  obtain ⟨M'', σ', hM'', hσ', hfresh, hvs⟩ := verifySignature_of_wins hz hwin
  obtain rfl : M' = M'' := Option.some.inj (hM'.symm.trans hM'')
  obtain rfl : σ = σ' := Option.some.inj (hσ.symm.trans hσ')
  exact ⟨hfresh, hvs⟩

/-- **The signing answers of a run.** In a run of the direct finish, with a table `f` that agrees
with the final cache: every entry of the signing log over messages with their contexts is the
answer of `signMessageWithContext` under the key of the transcript with the hash functions of
`f`. -/
theorem signedList_of_agrees {z : Transcript × OwnedCache Owner hashSpec}
    (hz : z ∈ support (directRun mode A)) {f : QueryImpl hashSpec Id}
    (hf : z.2.cache.AgreesWithFn f) :
    ∀ e ∈ z.1.signedList,
      (signMessageWithContext (Hashes.ofTable f) z.1.sk e.1).run.map
        (fun d => d.signature.encode) = e.2 := by
  intro e he
  obtain ⟨e₀, he₀, hm, hans⟩ := exists_of_mem_signedList he
  have hs := (transcriptWith_reads_cache (mem_support_run_transcriptWith hz)).2.1 e₀ he₀
  have hs' : (sign (Hashes.ofTable f) z.1.sk e₀.1.1 e₀.1.2).run.map Signature.encode = e₀.2 :=
    (natural_signingOracle _ _ _).ofTable_of_ofCache hs hf
  rw [hans, ← hs', sign_run_toOption _ _ hm]

/-- **The signing answers of a run, read from the final cache.** In a run of the direct finish,
the final cache settles `signMessageWithContext` under the key of the transcript on the message
of every entry of the signing log over messages with their contexts, and the entry holds its
answer: the signature bytes, or `none` for an exhausted counter search. -/
theorem signedList_reads_cache {z : Transcript × OwnedCache Owner hashSpec}
    (hz : z ∈ support (directRun mode A)) :
    ∀ e ∈ z.1.signedList, ∃ r : Option SignDetail,
      signMessageWithContext (Hashes.ofCache z.2.cache) z.1.sk e.1 = some r ∧
        e.2 = r.map fun d => d.signature.encode := by
  intro e he
  obtain ⟨e₀, he₀, hm, hans⟩ := exists_of_mem_signedList he
  have hs := (transcriptWith_reads_cache (mem_support_run_transcriptWith hz)).2.1 e₀ he₀
  unfold sign signDetail at hs
  rw [hm] at hs
  cases hd : signMessageWithContext (Hashes.ofCache z.2.cache) z.1.sk e.1 with
  | none => simp [hd] at hs
  | some r =>
    refine ⟨r, rfl, ?_⟩
    simp only [hd] at hs
    rw [hans]
    cases r with
    | none =>
      have h0 : Except.error SignError.counterExhausted = e₀.2 := by
        simpa [Except.map] using hs
      rw [← h0]
      rfl
    | some d =>
      have h0 : Except.ok d.signature.encode = e₀.2 := by simpa [Except.map] using hs
      rw [← h0]
      rfl

/-- **The signing budget of a run.** For an adversary with at most `qs` signing queries with a
valid context, the signing log over messages with their contexts of a run of the direct finish
has at most `qs` entries. The refused queries are in `z.1.signed` and are not counted. -/
theorem signedList_length_le (hA : A.QueryBound q qs)
    {z : Transcript × OwnedCache Owner hashSpec} (hz : z ∈ support (directRun mode A)) :
    z.1.signedList.length ≤ qs :=
  signedList_length_le_of_mem_support_instrumented hA
    (mem_support_of_mem_support_simulateQ_run _ _ _ hz)

end Run

end BonsaiProof.ROM
