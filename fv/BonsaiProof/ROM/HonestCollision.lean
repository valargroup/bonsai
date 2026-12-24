import VCVio.OracleComp.QueryTracking.RandomOracle.ExpectedPotential
import VCVio.OracleComp.QueryTracking.RandomOracle.Simulation
import VCVio.OracleComp.QueryTracking.QueryBound.Simulation
import BonsaiProof.ROM.ProbLemmas

/-!
# Collisions at honest points of a lazily sampled random oracle

A generic lemma about collisions and second preimages at an honest point, independent of Bonsai.
It is the probabilistic content of every collision class of the game sequence.

**Setting.** A computation queries a lazily sampled random oracle on a specification `spec`. Each
hash query carries an *owner* in a type `Ω` (`ownedSpec Ω spec`). The handler `ownedRomImpl` is the
random oracle of VCVio (`OracleSpec.romImpl`) with a ghost log: when a query at an uncached point
samples a fresh answer, the handler records the point with the owner of that query
(`OwnedCache.log`). The owner of a cache entry is therefore the owner of the query that *sampled*
it; later queries at the same point, by any owner, read the cache and leave the log unchanged.
Erasing the owners gives back the run under `romImpl` (`map_run_simulateQ_ownedRomImpl`).

**Parameters.** `honest : Ω → Bool` splits the owners. `tw : ι → Option W` is the tweak of a
point; points with tweak `none` take no part. `tag : (t : ι) → spec.Range t → T` is the part of an
answer that is compared (the identity, or a truncation), and `ε` bounds the probability that the
tag of a fresh answer takes a given value, at every point with a tweak.

**Statement** (`prEvent_honestCollision_le`). Run a computation that makes at most `q` hash
queries with non-honest owners, from the empty cache. The probability that at the end

- the entries with honest owners have at most one point per tweak (`HonestUnique`), and
- some entry with an honest owner and some other cached point have the same tweak and equal tags
  (`HonestCollision`)

is at most `q * ε`. The bound does not depend on the number of honest queries. The uniqueness
condition is part of the event, so the theorem has no hypothesis on the computation other than the
query bound; `prEvent_honestCollision_le_of_honestUnique` is the form for a computation whose
honest entries are unique per tweak on every run.

**Proof.** A potential argument (`prEvent_bad_le_tsum`, from VCVio's
`OracleComp.expected_credit_of_increments`). The potential is `ε` times the number of non-honest
entries whose tweak has an honest entry (`charged`). A fresh non-honest sample at a tweak that has
an honest entry collides with that one entry with probability at most `ε` and raises the count by
one. A fresh honest sample at a tweak with no honest entry collides with one of the `k` earlier
non-honest entries of the tweak with probability at most `k * ε` and raises the count by `k`. A
fresh honest sample at a tweak that already has an honest entry breaks uniqueness. The final
count is at most the number of non-honest entries, which is at most `q`.

**Ownership is by sampling, not by use.** The statement is false if "honest entry" means "a
point that some honest query read". A computation whose non-honest part queries `q` points of one
tweak, and whose honest part then queries one of two of them that collide, has one honest point
per tweak and a collision with probability about `q² * ε`. An application must therefore show that
the honest points of its event were sampled by honest queries, or bound separately the event that
an honest query reads an entry sampled by a non-honest one.

**Constant.** `1 * q * ε`: one unit per non-honest query, for both orders of sampling.

**Credits.** `Credit so P Φ` says that `Φ` is a potential for the event `P` under the handler `so`:
no step lowers `Φ`, and from a state without `P` one step reaches `P` with probability at most `w`
while it raises `Φ` by at least `w` on every outcome. These are the two hypotheses of VCVio's
`OracleComp.expected_credit_of_increments`. `BonsaiProof/ROM/Target.lean` and
`BonsaiProof/ROM/CoveragePairs.lean` state their potentials in this form (`credit_freshHit`,
`credit_pair`), and `BonsaiProof/ROM/JointPotential.lean` adds them.

- `Credit.prEvent_le`: from a state without `P`, the probability that a run ends in `P` is at
  most the expectation of the final potential.
- `Credit.or`: the sum of two potentials is a potential for the disjunction of their events.
-/

open OracleSpec OracleComp ENNReal

namespace BonsaiProof.ROM

/-! ## Credits -/

section Credit

variable {ι σ : Type} {spec : OracleSpec ι}

/-- **A potential for an event.** No step of the handler `so` lowers `Φ`, and from a state
without `P` one step reaches `P` with probability at most some `w` and raises `Φ` by at least
`w` on every outcome. -/
structure Credit (so : QueryImpl spec (StateT σ ProbComp)) (P : σ → Prop) (Φ : σ → ℝ≥0∞) :
    Prop where
  /-- No step lowers the potential. -/
  mono : ∀ t s, ∀ z ∈ support ((so t).run s), Φ s ≤ Φ z.2
  /-- A step from a state without the event pays for the probability of the event. -/
  step : ∀ t s, ¬ P s → ∃ w, Pr{let z ← (so t).run s}[P z.2] ≤ w ∧
    ∀ z ∈ support ((so t).run s), w + Φ s ≤ Φ z.2

variable {so : QueryImpl spec (StateT σ ProbComp)} {P P₁ P₂ : σ → Prop} {Φ Φ₁ Φ₂ : σ → ℝ≥0∞}

/-- **The expected final potential bounds the event.** From a state without `P`, the probability
that a run ends in a state with `P` is at most the expectation of the final potential. -/
theorem Credit.prEvent_le (h : Credit so P Φ) {α : Type} (oa : OracleComp spec α) (s : σ)
    (hs : ¬ P s) :
    Pr{let z ← (simulateQ so oa).run s}[P z.2] ≤
      ∑' z, Pr{let u ← (simulateQ so oa).run s}[u = z] * Φ z.2 := by
  classical
  apply prEvent_le_expected_of_credit
  refine le_trans ?_ (expected_credit_of_increments so P Φ (fun t s z hz => h.mono t s z hz)
    h.step oa s)
  simp [hs]

/-- **Potentials add.** The sum of a potential for `P₁` and a potential for `P₂` is a potential
for `P₁ ∨ P₂`: a step pays for each event out of its own potential. -/
theorem Credit.or (h₁ : Credit so P₁ Φ₁) (h₂ : Credit so P₂ Φ₂) :
    Credit so (fun s => P₁ s ∨ P₂ s) (fun s => Φ₁ s + Φ₂ s) where
  mono t s z hz := add_le_add (h₁.mono t s z hz) (h₂.mono t s z hz)
  step t s hs := by
    obtain ⟨w₁, hw₁, hΦ₁⟩ := h₁.step t s fun h => hs (.inl h)
    obtain ⟨w₂, hw₂, hΦ₂⟩ := h₂.step t s fun h => hs (.inr h)
    refine ⟨w₁ + w₂, (prEvent_or_le _ _ _).trans (add_le_add hw₁ hw₂), fun z hz => ?_⟩
    calc w₁ + w₂ + (Φ₁ s + Φ₂ s) = (w₁ + Φ₁ s) + (w₂ + Φ₂ s) := by ac_rfl
      _ ≤ Φ₁ z.2 + Φ₂ z.2 := add_le_add (hΦ₁ z hz) (hΦ₂ z hz)

end Credit

/-! ## The random oracle with owners -/

section Owned

variable {ι : Type} (Ω : Type) (spec : OracleSpec ι)

/-- The hash oracles of `spec` with an owner attached to every query. The answer type of a query
is that of its point. -/
abbrev ownedSpec : OracleSpec (Ω × ι) := fun q => spec.Range q.2

/-- The state of the random oracle with owners: the cache, and the log of fresh samples. The log
holds, newest first, each point at which an answer was sampled, with the owner of the query that
sampled it. -/
structure OwnedCache where
  /-- The cache of the random oracle. -/
  cache : spec.QueryCache
  /-- The sampled points with the owners of the sampling queries, newest first. -/
  log : List (Ω × ι)

variable {Ω spec}

/-- The initial state: empty cache and empty log. -/
def OwnedCache.empty : OwnedCache Ω spec := ⟨∅, []⟩

variable [DecidableEq ι]

/-- The state after the query of owner `o` at the uncached point `t` sampled the answer `u`. -/
def OwnedCache.record (s : OwnedCache Ω spec) (o : Ω) (t : ι) (u : spec.Range t) :
    OwnedCache Ω spec :=
  ⟨s.cache.cacheQuery t u, (o, t) :: s.log⟩

variable [∀ t, SampleableType (spec.Range t)]

variable (Ω spec) in
/-- The lazily sampled random oracle on owner-tagged queries. A query at a cached point returns the
cached answer. A query at an uncached point samples a uniform answer, caches it, and logs the point
with the owner of the query. -/
def ownedOracle : QueryImpl (ownedSpec Ω spec) (StateT (OwnedCache Ω spec) ProbComp) :=
  ⟨fun q => StateT.mk fun s =>
    match s.cache q.2 with
    | some u => pure (u, s)
    | none => (fun u => (u, s.record q.1 q.2 u)) <$> ($ᵗ spec.Range q.2)⟩

variable (Ω spec) in
/-- The random-oracle model with owners: uniform sampling passes through, and hash queries go to
`ownedOracle`. It is `OracleSpec.romImpl` with the ghost log. -/
def ownedRomImpl :
    QueryImpl (unifSpec + ownedSpec Ω spec) (StateT (OwnedCache Ω spec) ProbComp) :=
  (QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (OwnedCache Ω spec) ProbComp) +
    ownedOracle Ω spec

theorem ownedRomImpl_run_inl (n : ℕ) (s : OwnedCache Ω spec) :
    (ownedRomImpl Ω spec (.inl n)).run s = (·, s) <$> (unifSpec.query n : ProbComp _) := by
  simp [ownedRomImpl]

theorem ownedRomImpl_run_of_some (o : Ω) {t : ι} {s : OwnedCache Ω spec} {u : spec.Range t}
    (h : s.cache t = some u) : (ownedRomImpl Ω spec (.inr (o, t))).run s = pure (u, s) := by
  simp [ownedRomImpl, ownedOracle, h]

theorem ownedRomImpl_run_of_none (o : Ω) {t : ι} {s : OwnedCache Ω spec}
    (h : s.cache t = none) :
    (ownedRomImpl Ω spec (.inr (o, t))).run s =
      (fun u => (u, s.record o t u)) <$> ($ᵗ spec.Range t) := by
  simp [ownedRomImpl, ownedOracle, h]

/-! ### Attaching and erasing owners -/

variable (Ω spec) in
/-- Forgets the owner of every hash query. -/
def eraseImpl : QueryImpl (unifSpec + ownedSpec Ω spec) (OracleComp (unifSpec + spec)) :=
  ⟨fun
    | .inl n => liftM ((unifSpec + spec).query (.inl n))
    | .inr q => liftM ((unifSpec + spec).query (.inr q.2))⟩

/-- The computation with the owners of its hash queries forgotten. -/
def erase {α : Type} (oa : OracleComp (unifSpec + ownedSpec Ω spec) α) :
    OracleComp (unifSpec + spec) α :=
  simulateQ (eraseImpl Ω spec) oa

variable (spec) in
/-- Gives every hash query the owner `o`. -/
def tagImpl (o : Ω) : QueryImpl (unifSpec + spec) (OracleComp (unifSpec + ownedSpec Ω spec)) :=
  ⟨fun
    | .inl n => liftM ((unifSpec + ownedSpec Ω spec).query (.inl n))
    | .inr t => liftM ((unifSpec + ownedSpec Ω spec).query (.inr (o, t)))⟩

/-- The computation `oa` with all its hash queries owned by `o`. -/
def tagged {α : Type} (o : Ω) (oa : OracleComp (unifSpec + spec) α) :
    OracleComp (unifSpec + ownedSpec Ω spec) α :=
  simulateQ (tagImpl spec o) oa

omit [DecidableEq ι] [∀ t, SampleableType (spec.Range t)] in
@[simp] theorem erase_pure {α : Type} (a : α) :
    erase (pure a : OracleComp (unifSpec + ownedSpec Ω spec) α) = pure a := by
  simp [erase]

omit [DecidableEq ι] [∀ t, SampleableType (spec.Range t)] in
@[simp] theorem erase_bind {α β : Type} (oa : OracleComp (unifSpec + ownedSpec Ω spec) α)
    (ob : α → OracleComp (unifSpec + ownedSpec Ω spec) β) :
    erase (oa >>= ob) = erase oa >>= fun a => erase (ob a) := by
  simp [erase]

omit [DecidableEq ι] [∀ t, SampleableType (spec.Range t)] in
@[simp] theorem erase_map {α β : Type} (f : α → β)
    (oa : OracleComp (unifSpec + ownedSpec Ω spec) α) : erase (f <$> oa) = f <$> erase oa := by
  simp [erase]

omit [DecidableEq ι] [∀ t, SampleableType (spec.Range t)] in
/-- Uniform sampling has no owner to erase. -/
@[simp] theorem erase_liftM {α : Type} (oa : ProbComp α) :
    erase (liftM oa : OracleComp (unifSpec + ownedSpec Ω spec) α) = liftM oa := by
  change simulateQ (eraseImpl Ω spec) (simulateQ ⟨fun t => liftM (unifSpec.query t)⟩ oa) =
    simulateQ ⟨fun t => liftM (unifSpec.query t)⟩ oa
  refine QueryImpl.simulateQ_simulateQ_eq_of_apply (fun t => ?_) oa
  change simulateQ (eraseImpl Ω spec)
    (liftM ((unifSpec + ownedSpec Ω spec).query (.inl t))) = _
  rw [simulateQ_spec_query]
  rfl

omit [DecidableEq ι] [∀ t, SampleableType (spec.Range t)] in
/-- Attaching an owner and erasing it gives back the computation. -/
@[simp] theorem erase_tagged {α : Type} (o : Ω) (oa : OracleComp (unifSpec + spec) α) :
    erase (tagged o oa) = oa := by
  induction oa using OracleComp.inductionOn with
  | pure a => simp [tagged, erase]
  | query_bind t k ih =>
    simp only [tagged, erase, simulateQ_bind, simulateQ_spec_query] at ih ⊢
    have ht : simulateQ (eraseImpl Ω spec) (tagImpl spec o t) =
        liftM ((unifSpec + spec).query t) := by
      rcases t with n | t <;> simp [tagImpl, eraseImpl]
    rw [ht]
    exact bind_congr ih

/-- **Projection.** A run against the random oracle with owners, with the log dropped from the
final state, is the run of the owner-erased computation against the random oracle `romImpl`, from
the same cache. The log does not change the distribution of outputs and caches. -/
theorem map_run_simulateQ_ownedRomImpl {α : Type}
    (oa : OracleComp (unifSpec + ownedSpec Ω spec) α) (s : OwnedCache Ω spec) :
    Prod.map id OwnedCache.cache <$> (simulateQ (ownedRomImpl Ω spec) oa).run s =
      (simulateQ spec.romImpl (erase oa)).run s.cache := by
  rw [erase, QueryImpl.simulateQ_simulateQ_eq_mk_of_apply (fun _ => rfl)]
  refine map_run_simulateQ_eq_of_query_map_eq _ _ OwnedCache.cache (fun t s => ?_) oa s
  rcases t with n | ⟨o, x⟩
  · change _ = (simulateQ spec.romImpl (liftM ((unifSpec + spec).query (.inl n)))).run s.cache
    rw [simulateQ_spec_query, ownedRomImpl_run_inl, Functor.map_map]
    exact (roSim.run_apply_inl _ n s.cache).symm
  · cases hx : s.cache x with
    | some u => simp [eraseImpl, ownedRomImpl_run_of_some o hx, hx]
    | none => simp [eraseImpl, ownedRomImpl_run_of_none o hx, hx, OwnedCache.record]

/-- The output of a run against the random oracle with owners has the distribution of the output
of the owner-erased computation in the random-oracle model. -/
theorem run'_simulateQ_ownedRomImpl {α : Type}
    (oa : OracleComp (unifSpec + ownedSpec Ω spec) α) (s : OwnedCache Ω spec) :
    (simulateQ (ownedRomImpl Ω spec) oa).run' s =
      (simulateQ spec.romImpl (erase oa)).run' s.cache := by
  rw [StateT.run'_eq, StateT.run'_eq, ← map_run_simulateQ_ownedRomImpl, Functor.map_map]
  rfl

end Owned

/-! ## Events on the state -/

section Events

variable {ι Ω W T : Type} {spec : OracleSpec ι}
  (honest : Ω → Bool) (tw : ι → Option W) (tag : (t : ι) → spec.Range t → T)

/-- Every logged point is cached. -/
def OwnedCache.Logged (s : OwnedCache Ω spec) : Prop :=
  ∀ e ∈ s.log, (s.cache e.2).isSome = true

/-- Every cached point is logged. -/
def OwnedCache.Covered (s : OwnedCache Ω spec) : Prop :=
  ∀ t, (s.cache t).isSome = true → ∃ o, (o, t) ∈ s.log

/-- **One honest point per tweak.** Two entries with honest owners and the same tweak are the same
point. Points without a tweak are not constrained. -/
def HonestUnique (s : OwnedCache Ω spec) : Prop :=
  ∀ e ∈ s.log, ∀ e' ∈ s.log, honest e.1 = true → honest e'.1 = true →
    (tw e.2).isSome = true → tw e.2 = tw e'.2 → e.2 = e'.2

/-- **A collision at an honest point.** Some entry `h` with an honest owner and some other cached
point `p` have the same tweak, and their answers have equal tags. -/
def HonestCollision (s : OwnedCache Ω spec) : Prop :=
  ∃ o h p, (o, h) ∈ s.log ∧ honest o = true ∧ p ≠ h ∧ (tw h).isSome = true ∧ tw h = tw p ∧
    ∃ u u', s.cache h = some u ∧ s.cache p = some u' ∧ tag h u = tag p u'

/-- The tweak of `t` has an entry with an honest owner in the log. -/
def Partner (log : List (Ω × ι)) (t : ι) : Prop :=
  ∃ e ∈ log, honest e.1 = true ∧ (tw e.2).isSome = true ∧ tw e.2 = tw t

/-- The form of `HonestCollision` that the potential argument uses: an entry with an honest owner
and an entry with a non-honest owner have the same tweak and equal tags. -/
def Hit (s : OwnedCache Ω spec) : Prop :=
  ∃ e ∈ s.log, ∃ e' ∈ s.log, honest e.1 = true ∧ honest e'.1 = false ∧
    (tw e.2).isSome = true ∧ tw e.2 = tw e'.2 ∧
    ∃ u u', s.cache e.2 = some u ∧ s.cache e'.2 = some u' ∧ tag e.2 u = tag e'.2 u'

/-- The number of entries with non-honest owners. -/
def otherCount (s : OwnedCache Ω spec) : ℕ := s.log.countP fun e => !honest e.1

/-- The bad event of the potential argument: the log names a point that is not cached, or the
honest points are unique per tweak and there is a hit. From a state whose logged points are
cached, only the second case arises. -/
def Bad (s : OwnedCache Ω spec) : Prop :=
  ¬ s.Logged ∨ (HonestUnique honest tw s ∧ Hit honest tw tag s)

/-- The hash queries with non-honest owners. Uniform sampling is not counted. -/
def IsOtherQuery : ℕ ⊕ (Ω × ι) → Prop
  | .inl _ => False
  | .inr q => honest q.1 = false

instance : DecidablePred (IsOtherQuery (ι := ι) honest) := by
  rintro (_ | _) <;> unfold IsOtherQuery <;> infer_instance

/-- A computation whose hash queries all have the honest owner `o` makes no hash query with a
non-honest owner. -/
theorem isQueryBoundP_tagged_of_honest {o : Ω} (ho : honest o = true) {α : Type}
    (oa : OracleComp (unifSpec + spec) α) :
    IsQueryBoundP (tagged o oa) (IsOtherQuery honest) 0 :=
  isQueryBoundP_simulateQ_zero oa fun t => by
    rcases t with n | t <;> simp [tagImpl, IsOtherQuery, ho]

/-- For a non-honest owner `o`, the hash queries of `tagged o oa` with non-honest owners are the
hash queries of `oa`. -/
theorem isQueryBoundP_tagged_iff {o : Ω} (ho : honest o = false) {α : Type}
    (oa : OracleComp (unifSpec + spec) α) (n : ℕ) :
    IsQueryBoundP (tagged o oa) (IsOtherQuery honest) n ↔
      IsQueryBoundP oa (fun t => t.isRight = true) n := by
  induction oa using OracleComp.inductionOn generalizing n with
  | pure a => simp [tagged]
  | query_bind t k ih =>
    rcases t with m | t
    · have ht : tagged o (liftM ((unifSpec + spec).query (.inl m)) >>= k) =
          liftM ((unifSpec + ownedSpec Ω spec).query (.inl m)) >>= fun u => tagged o (k u) := by
        simp [tagged, tagImpl]
      rw [ht, isQueryBoundP_query_bind_iff, isQueryBoundP_query_bind_iff]
      simp [IsOtherQuery, ih]
    · have ht : tagged o (liftM ((unifSpec + spec).query (.inr t)) >>= k) =
          liftM ((unifSpec + ownedSpec Ω spec).query (.inr (o, t))) >>=
            fun u => tagged o (k u) := by
        simp [tagged, tagImpl]
      rw [ht, isQueryBoundP_query_bind_iff, isQueryBoundP_query_bind_iff]
      simp [IsOtherQuery, ho, ih]

/-- Uniform sampling makes no hash query. -/
theorem isQueryBoundP_liftM_isOther {α : Type} (oa : ProbComp α) :
    IsQueryBoundP (liftM oa : OracleComp (unifSpec + ownedSpec Ω spec) α)
      (IsOtherQuery honest) 0 :=
  (isQueryBoundP_liftM_isRight oa).of_imp fun t ht => by
    rcases t with n | t
    · exact ht.elim
    · rfl

variable {honest tw tag} {s : OwnedCache Ω spec}

theorem logged_empty : (OwnedCache.empty : OwnedCache Ω spec).Logged := by
  simp [OwnedCache.Logged, OwnedCache.empty]

theorem covered_empty : (OwnedCache.empty : OwnedCache Ω spec).Covered := by
  intro t ht
  simp [OwnedCache.empty] at ht

theorem not_bad_empty : ¬ Bad honest tw tag (OwnedCache.empty : OwnedCache Ω spec) := by
  rintro (h | ⟨-, e, he, -⟩)
  · exact h logged_empty
  · simp [OwnedCache.empty] at he

variable (honest) in
/-- A state without entries of non-honest owners has only entries of honest owners. -/
theorem honest_of_otherCount_eq_zero (h : otherCount honest s = 0) :
    ∀ e ∈ s.log, honest e.1 = true := by
  intro e he
  have := List.countP_eq_zero.mp h e he
  simpa using this

/-- When every cached point is logged and the honest points are unique per tweak, the other point
of a collision at an honest point has a non-honest owner. -/
theorem hit_of_honestCollision (hcov : s.Covered) (hu : HonestUnique honest tw s)
    (h : HonestCollision honest tw tag s) : Hit honest tw tag s := by
  obtain ⟨o, h, p, hmem, ho, hne, hsome, htw, u, u', hc, hc', htag⟩ := h
  obtain ⟨o', hmem'⟩ := hcov p (by simp [hc'])
  cases ho' : honest o' with
  | false => exact ⟨_, hmem, _, hmem', ho, ho', hsome, htw, u, u', hc, hc', htag⟩
  | true => exact absurd (hu _ hmem _ hmem' ho ho' hsome htw).symm hne

theorem ne_of_mem_log {x : ι} (hs : s.Logged) (hx : s.cache x = none) {e : Ω × ι}
    (he : e ∈ s.log) : e.2 ≠ x := by
  rintro rfl
  simpa [hx] using hs e he

theorem partner_cons {log : List (Ω × ι)} {t : ι} (e : Ω × ι)
    (h : Partner honest tw log t) : Partner honest tw (e :: log) t :=
  let ⟨e₁, he₁, h⟩ := h
  ⟨e₁, List.mem_cons_of_mem _ he₁, h⟩

/-! ### One fresh sample -/

variable [DecidableEq ι] {o : Ω} {x : ι}

theorem logged_record (hs : s.Logged) (u : spec.Range x) : (s.record o x u).Logged := by
  intro e he
  rcases List.mem_cons.mp he with rfl | he
  · simp [OwnedCache.record]
  · simpa [OwnedCache.record, QueryCache.isSome_cacheQuery_apply_iff] using Or.inr (hs e he)

theorem covered_record (hs : s.Covered) (u : spec.Range x) : (s.record o x u).Covered := by
  intro t ht
  rcases (QueryCache.isSome_cacheQuery_apply_iff s.cache u).mp ht with rfl | ht
  · exact ⟨o, List.mem_cons_self⟩
  · obtain ⟨o', ho'⟩ := hs t ht
    exact ⟨o', List.mem_cons_of_mem _ ho'⟩

theorem honestUnique_of_record {u : spec.Range x}
    (h : HonestUnique honest tw (s.record o x u)) : HonestUnique honest tw s :=
  fun e he e' he' => h e (List.mem_cons_of_mem _ he) e' (List.mem_cons_of_mem _ he')

theorem record_cache_of_mem (hs : s.Logged) (hx : s.cache x = none) (u : spec.Range x)
    {e : Ω × ι} (he : e ∈ s.log) : (s.record o x u).cache e.2 = s.cache e.2 :=
  QueryCache.cacheQuery_of_ne _ _ (ne_of_mem_log hs hx he)

theorem bad_record (hs : s.Logged) {u : spec.Range x} (h : Bad honest tw tag (s.record o x u)) :
    HonestUnique honest tw (s.record o x u) ∧ Hit honest tw tag (s.record o x u) :=
  h.resolve_left (not_not_intro (logged_record hs u))

/-- A new hit after a fresh sample with a non-honest owner pairs the new entry with an honest
entry of its tweak. -/
theorem hit_record_other (hs : s.Logged) (hx : s.cache x = none) (ho : honest o = false)
    (hclean : ¬ Hit honest tw tag s) {u : spec.Range x}
    (h : Hit honest tw tag (s.record o x u)) :
    ∃ e ∈ s.log, honest e.1 = true ∧ (tw e.2).isSome = true ∧ tw e.2 = tw x ∧
      ∃ v, s.cache e.2 = some v ∧ tag e.2 v = tag x u := by
  obtain ⟨e, he, e', he', hh, hn, hsome, htw, u₁, u₂, hc, hc', htag⟩ := h
  rcases List.mem_cons.mp he with rfl | he
  · simp [ho] at hh
  rw [record_cache_of_mem hs hx u he] at hc
  rcases List.mem_cons.mp he' with rfl | he'
  · have hu : u₂ = u := by simpa [OwnedCache.record] using hc'.symm
    exact ⟨e, he, hh, hsome, htw, u₁, hc, hu ▸ htag⟩
  · rw [record_cache_of_mem hs hx u he'] at hc'
    exact absurd ⟨e, he, e', he', hh, hn, hsome, htw, u₁, u₂, hc, hc', htag⟩ hclean

/-- A new hit after a fresh sample with an honest owner, with the honest points still unique per
tweak, pairs the new entry with an earlier non-honest entry of its tweak, and the tweak had no
honest entry before. -/
theorem hit_record_honest (hs : s.Logged) (hx : s.cache x = none) (ho : honest o = true)
    (hclean : ¬ Hit honest tw tag s) {u : spec.Range x}
    (hu : HonestUnique honest tw (s.record o x u)) (h : Hit honest tw tag (s.record o x u)) :
    (tw x).isSome = true ∧ ¬ Partner honest tw s.log x ∧
      ∃ e' ∈ s.log, honest e'.1 = false ∧ tw x = tw e'.2 ∧
        ∃ v, s.cache e'.2 = some v ∧ tag x u = tag e'.2 v := by
  obtain ⟨e, he, e', he', hh, hn, hsome, htw, u₁, u₂, hc, hc', htag⟩ := h
  rcases List.mem_cons.mp he' with rfl | he'
  · simp [ho] at hn
  rw [record_cache_of_mem hs hx u he'] at hc'
  rcases List.mem_cons.mp he with rfl | he
  · have hu₁ : u₁ = u := by simpa [OwnedCache.record] using hc.symm
    refine ⟨hsome, ?_, e', he', hn, htw, u₂, hc', hu₁ ▸ htag⟩
    rintro ⟨e₁, he₁, hh₁, hsome₁, htw₁⟩
    exact ne_of_mem_log hs hx he₁
      (hu e₁ (List.mem_cons_of_mem _ he₁) (o, x) List.mem_cons_self hh₁ ho hsome₁ htw₁)
  · rw [record_cache_of_mem hs hx u he] at hc
    exact absurd ⟨e, he, e', he', hh, hn, hsome, htw, u₁, u₂, hc, hc', htag⟩ hclean

variable (honest) in
theorem otherCount_record (u : spec.Range x) :
    otherCount honest (s.record o x u) = otherCount honest s + if honest o then 0 else 1 := by
  change List.countP _ ((o, x) :: s.log) = _
  rw [List.countP_cons, otherCount]
  cases honest o <;> rfl

/-! ### Runs -/

variable [∀ t, SampleableType (spec.Range t)]

/-- One step leaves the state unchanged or records one fresh sample. -/
theorem step_cases (t : (unifSpec + ownedSpec Ω spec).Domain) (s : OwnedCache Ω spec)
    {z : (unifSpec + ownedSpec Ω spec).Range t × OwnedCache Ω spec}
    (hz : z ∈ support ((ownedRomImpl Ω spec t).run s)) :
    z.2 = s ∨ ∃ o x, ∃ u : spec.Range x,
      t = .inr (o, x) ∧ s.cache x = none ∧ z.2 = s.record o x u := by
  rcases t with n | ⟨o, x⟩
  · rw [ownedRomImpl_run_inl, support_map] at hz
    obtain ⟨_, -, rfl⟩ := hz
    exact .inl rfl
  · cases hx : s.cache x with
    | some u =>
      rw [ownedRomImpl_run_of_some o hx, support_pure, Set.mem_singleton_iff] at hz
      exact .inl (by rw [hz])
    | none =>
      rw [ownedRomImpl_run_of_none o hx, support_map] at hz
      obtain ⟨u, -, rfl⟩ := hz
      exact .inr ⟨o, x, u, rfl, hx, rfl⟩

/-- In every run from a state whose logged points are cached, the logged points are cached. -/
theorem logged_of_mem_support_run {α : Type} (oa : OracleComp (unifSpec + ownedSpec Ω spec) α)
    (hs : s.Logged) {z : α × OwnedCache Ω spec}
    (hz : z ∈ support ((simulateQ (ownedRomImpl Ω spec) oa).run s)) : z.2.Logged :=
  OracleComp.simulateQ_run_preservesInv (ownedRomImpl Ω spec) OwnedCache.Logged
    (fun t s hs z hz => by
      rcases step_cases t s hz with h | ⟨o, x, u, -, -, h⟩ <;> rw [h]
      exacts [hs, logged_record hs u]) oa s hs z hz

/-- In every run from a state whose cached points are logged, the cached points are logged. -/
theorem covered_of_mem_support_run {α : Type} (oa : OracleComp (unifSpec + ownedSpec Ω spec) α)
    (hs : s.Covered) {z : α × OwnedCache Ω spec}
    (hz : z ∈ support ((simulateQ (ownedRomImpl Ω spec) oa).run s)) : z.2.Covered :=
  OracleComp.simulateQ_run_preservesInv (ownedRomImpl Ω spec) OwnedCache.Covered
    (fun t s hs z hz => by
      rcases step_cases t s hz with h | ⟨o, x, u, -, -, h⟩ <;> rw [h]
      exacts [hs, covered_record hs u]) oa s hs z hz

/-- A run only extends the log and the cache. -/
theorem le_of_mem_support_run {α : Type} (oa : OracleComp (unifSpec + ownedSpec Ω spec) α)
    {z : α × OwnedCache Ω spec}
    (hz : z ∈ support ((simulateQ (ownedRomImpl Ω spec) oa).run s)) :
    s.log <:+ z.2.log ∧ s.cache ≤ z.2.cache :=
  OracleComp.simulateQ_run_preservesInv (ownedRomImpl Ω spec)
    (fun s' => s.log <:+ s'.log ∧ s.cache ≤ s'.cache)
    (fun t s' hs' z hz => by
      rcases step_cases t s' hz with h | ⟨o, x, u, -, hx, h⟩ <;> rw [h]
      exacts [hs', ⟨hs'.1.trans (List.suffix_cons _ _),
        hs'.2.trans (QueryCache.le_cacheQuery _ hx)⟩]) oa s ⟨List.suffix_refl _, le_rfl⟩ z hz

variable (honest) in
/-- **Counting.** A run that makes at most `q` hash queries with non-honest owners adds at most
`q` entries with non-honest owners to the log. -/
theorem otherCount_le_of_mem_support_run {α : Type}
    {oa : OracleComp (unifSpec + ownedSpec Ω spec) α} {q : ℕ}
    (hq : IsQueryBoundP oa (IsOtherQuery honest) q) (s : OwnedCache Ω spec)
    {z : α × OwnedCache Ω spec} (hz : z ∈ support ((simulateQ (ownedRomImpl Ω spec) oa).run s)) :
    otherCount honest z.2 ≤ otherCount honest s + q := by
  refine IsQueryBoundP.cost_le_of_mem_support_run_simulateQ (otherCount honest)
    (fun t _ s z hz => ?_) (fun t ht s z hz => ?_) hq s z hz
  · rcases step_cases t s hz with h | ⟨o, x, u, -, -, h⟩
    · rw [h]; exact Nat.le_succ _
    · rw [h, otherCount_record]
      split <;> omega
  · rcases step_cases t s hz with h | ⟨o, x, u, rfl, -, h⟩
    · rw [h]
    · have ho : honest o = true := by simpa [IsOtherQuery] using ht
      rw [h, otherCount_record, ho]
      rfl

end Events

/-! ## The potential argument -/

section Potential

/-! ### Counting and union bounds over lists -/

theorem countP_le_countP_cons {α : Type} (p : α → Bool) (a : α) (l : List α) :
    l.countP p ≤ (a :: l).countP p := by
  rw [List.countP_cons]
  exact Nat.le_add_right _ _

theorem countP_succ_le_countP_cons {α : Type} (p q : α → Bool) (a : α) (l : List α)
    (hq : q a = true) (h : ∀ b ∈ l, p b = true → q b = true) :
    l.countP p + 1 ≤ (a :: l).countP q := by
  rw [List.countP_cons_of_pos hq]
  exact Nat.add_le_add_right (List.countP_mono_left h) 1

/-- Two disjoint predicates that both imply a third count at most as much as the third. -/
theorem countP_add_countP_le {α : Type} (l : List α) (p q r : α → Bool)
    (hp : ∀ a ∈ l, p a = true → r a = true) (hq : ∀ a ∈ l, q a = true → r a = true)
    (hd : ∀ a ∈ l, p a = true → q a = true → False) :
    l.countP p + l.countP q ≤ l.countP r := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ih := ih (fun b hb => hp b (List.mem_cons_of_mem a hb))
      (fun b hb => hq b (List.mem_cons_of_mem a hb))
      (fun b hb => hd b (List.mem_cons_of_mem a hb))
    have hpa := hp a List.mem_cons_self
    have hqa := hq a List.mem_cons_self
    have hda := hd a List.mem_cons_self
    simp only [List.countP_cons]
    cases hpv : p a <;> cases hqv : q a <;> cases hrv : r a <;> simp_all <;> omega

variable {ι Ω W T : Type} {spec : OracleSpec ι} [DecidableEq W]
  (honest : Ω → Bool) (tw : ι → Option W) {tag : (t : ι) → spec.Range t → T}

instance (log : List (Ω × ι)) (t : ι) : Decidable (Partner honest tw log t) := by
  unfold Partner; infer_instance

/-- The potential, in units of `ε`: the number of entries with non-honest owners whose tweak has an
entry with an honest owner. Each such entry is charged once for the possible collision of the
pair. -/
def charged (s : OwnedCache Ω spec) : ℕ :=
  s.log.countP fun e' => !honest e'.1 && decide (Partner honest tw s.log e'.2)

theorem charged_le_otherCount (s : OwnedCache Ω spec) :
    charged honest tw s ≤ otherCount honest s :=
  List.countP_mono_left fun e _ h => by simp_all

variable {honest tw} [DecidableEq ι] {s : OwnedCache Ω spec} {o : Ω} {x : ι}

theorem charged_le_record (u : spec.Range x) :
    charged honest tw s ≤ charged honest tw (s.record o x u) := by
  refine (List.countP_mono_left fun e _ h => ?_).trans (countP_le_countP_cons ..)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h ⊢
  exact ⟨h.1, partner_cons _ h.2⟩

/-- A fresh non-honest sample at a tweak that has an honest entry is charged. -/
theorem charged_record_other (ho : honest o = false) (hp : Partner honest tw s.log x)
    (u : spec.Range x) : charged honest tw s + 1 ≤ charged honest tw (s.record o x u) := by
  have hnew : (!honest o && decide (Partner honest tw ((o, x) :: s.log) x)) = true := by
    simpa [ho] using partner_cons (o, x) hp
  refine countP_succ_le_countP_cons _
    (fun e' : Ω × ι => !honest e'.1 && decide (Partner honest tw ((o, x) :: s.log) e'.2))
    _ _ hnew fun e _ h => ?_
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h ⊢
  exact ⟨h.1, partner_cons _ h.2⟩

/-- A fresh honest sample at a tweak with no honest entry charges every non-honest entry of the
tweak, and none of them was charged before. -/
theorem charged_record_honest (ho : honest o = true) (hsome : (tw x).isSome = true)
    (hp : ¬ Partner honest tw s.log x) (u : spec.Range x) :
    charged honest tw s +
        (s.log.filter fun e' => !honest e'.1 && decide (tw x = tw e'.2)).length ≤
      charged honest tw (s.record o x u) := by
  rw [← List.countP_eq_length_filter]
  refine (countP_add_countP_le s.log _ _
    (fun e' => !honest e'.1 && decide (Partner honest tw ((o, x) :: s.log) e'.2))
    (fun e _ h => ?_) (fun e _ h => ?_) (fun e _ h h' => ?_)).trans (countP_le_countP_cons ..)
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h ⊢
    exact ⟨h.1, partner_cons _ h.2⟩
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h ⊢
    exact ⟨h.1, (o, x), List.mem_cons_self, ho, hsome, h.2⟩
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h h'
    obtain ⟨e₁, he₁, hh₁, hsome₁, htw₁⟩ := h.2
    exact hp ⟨e₁, he₁, hh₁, hsome₁, htw₁.trans h'.2.symm⟩

variable [∀ t, SampleableType (spec.Range t)] {ε : ℝ≥0∞}

/-- **One step of the charging argument.** From a state that is not bad, one query makes the state
bad with probability at most `w`, and raises the potential `ε * charged` by at least `w` on every
outcome. -/
theorem bad_step
    (hunif : ∀ t, (tw t).isSome = true → ∀ v : T,
      Pr{let u ← ($ᵗ spec.Range t : ProbComp (spec.Range t))}[tag t u = v] ≤ ε)
    (t : (unifSpec + ownedSpec Ω spec).Domain) (s : OwnedCache Ω spec)
    (hs : ¬ Bad honest tw tag s) :
    ∃ w, Pr{let z ← (ownedRomImpl Ω spec t).run s}[Bad honest tw tag z.2] ≤ w ∧
      ∀ z ∈ support ((ownedRomImpl Ω spec t).run s),
        w + ε * charged honest tw s ≤ ε * charged honest tw z.2 := by
  have hlog : s.Logged := by_contra fun h => hs (.inl h)
  have hclean : ¬ (HonestUnique honest tw s ∧ Hit honest tw tag s) := fun h => hs (.inr h)
  -- a step that does not sample
  have hsame : (∀ z ∈ support ((ownedRomImpl Ω spec t).run s), z.2 = s) →
      ∃ w, Pr{let z ← (ownedRomImpl Ω spec t).run s}[Bad honest tw tag z.2] ≤ w ∧
        ∀ z ∈ support ((ownedRomImpl Ω spec t).run s),
          w + ε * charged honest tw s ≤ ε * charged honest tw z.2 := fun h =>
    ⟨0, (prEvent_eq_zero_of_forall_mem_support _ _ fun z hz => by rw [h z hz]; exact hs).le,
      fun z hz => by rw [h z hz, zero_add]⟩
  rcases t with n | ⟨o, x⟩
  · refine hsame fun z hz => ?_
    rw [ownedRomImpl_run_inl, support_map] at hz
    obtain ⟨_, -, rfl⟩ := hz
    rfl
  cases hx : s.cache x with
  | some u =>
    refine hsame fun z hz => ?_
    rw [ownedRomImpl_run_of_some o hx, support_pure, Set.mem_singleton_iff] at hz
    rw [hz]
  | none =>
    rw [ownedRomImpl_run_of_none o hx]
    simp only [prEvent_map, support_map, Set.mem_image, forall_exists_index, and_imp,
      forall_apply_eq_imp_iff₂]
    -- a fresh sample that cannot make the state bad
    have hzero : (∀ u, ¬ Bad honest tw tag (s.record o x u)) →
        ∃ w, Pr{let u ← ($ᵗ spec.Range x : ProbComp _)}[Bad honest tw tag (s.record o x u)] ≤ w ∧
          ∀ u ∈ support ($ᵗ spec.Range x : ProbComp _),
            w + ε * charged honest tw s ≤ ε * charged honest tw (s.record o x u) := fun h =>
      ⟨0, (prEvent_eq_zero_of_forall_mem_support _ _ fun u _ => h u).le, fun u _ => by
        rw [zero_add]
        exact mul_le_mul_right (Nat.cast_le.mpr (charged_le_record u)) ε⟩
    by_cases hU : HonestUnique honest tw s
    swap
    · exact hzero fun u h => hU (honestUnique_of_record (bad_record hlog h).1)
    have hnohit : ¬ Hit honest tw tag s := fun h => hclean ⟨hU, h⟩
    cases ho : honest o with
    | false =>
      by_cases hp : Partner honest tw s.log x
      swap
      · refine hzero fun u h => hp ?_
        obtain ⟨e, he, hh, hsome, htw, -⟩ :=
          hit_record_other hlog hx ho hnohit (bad_record hlog h).2
        exact ⟨e, he, hh, hsome, htw⟩
      obtain ⟨⟨o₀, t₀⟩, he₀, hh₀, hsome₀, htw₀⟩ := hp
      obtain ⟨v₀, hv₀⟩ := Option.isSome_iff_exists.mp (hlog _ he₀)
      refine ⟨ε, ?_, fun u _ => ?_⟩
      · refine (prEvent_mono_of_support _ _ (fun u => tag x u = tag t₀ v₀) fun u _ h => ?_).trans
          (hunif x (htw₀ ▸ hsome₀) _)
        obtain ⟨⟨o₁, t₁⟩, he, hh, hsome, htw, v, hc, htag⟩ :=
          hit_record_other hlog hx ho hnohit (bad_record hlog h).2
        obtain rfl : t₁ = t₀ := hU _ he _ he₀ hh hh₀ hsome (htw.trans htw₀.symm)
        obtain rfl : v₀ = v := Option.some.inj (hv₀.symm.trans hc)
        exact htag.symm
      · calc ε + ε * charged honest tw s = ε * ((charged honest tw s + 1 : ℕ) : ℝ≥0∞) := by
              rw [Nat.cast_add, Nat.cast_one, mul_add, mul_one, add_comm]
          _ ≤ _ := mul_le_mul_right
              (Nat.cast_le.mpr (charged_record_other ho ⟨_, he₀, hh₀, hsome₀, htw₀⟩ u)) ε
    | true =>
      by_cases hc : (tw x).isSome = true ∧ ¬ Partner honest tw s.log x
      swap
      · refine hzero fun u h => hc ?_
        obtain ⟨h₁, h₂, -⟩ :=
          hit_record_honest hlog hx ho hnohit (bad_record hlog h).1 (bad_record hlog h).2
        exact ⟨h₁, h₂⟩
      refine ⟨(s.log.filter fun e' => !honest e'.1 && decide (tw x = tw e'.2)).length * ε,
        ?_, fun u _ => ?_⟩
      · refine (prEvent_mono_of_support _ _ (fun u =>
            ∃ e' ∈ s.log.filter fun e' => !honest e'.1 && decide (tw x = tw e'.2),
              ∃ v, s.cache e'.2 = some v ∧ tag x u = tag e'.2 v) fun u _ h => ?_).trans
          (prEvent_exists_mem_list_le _ _ _ fun e' _ => ?_)
        · obtain ⟨-, -, e', he', hn, htw, hv⟩ :=
            hit_record_honest hlog hx ho hnohit (bad_record hlog h).1 (bad_record hlog h).2
          exact ⟨e', List.mem_filter.mpr ⟨he', by simp [hn, htw]⟩, hv⟩
        · cases hv : s.cache e'.2 with
          | none => simp
          | some v =>
            refine (prEvent_mono_of_support _ _ (fun u => tag x u = tag e'.2 v)
              fun u _ h => ?_).trans (hunif x hc.1 _)
            obtain ⟨v', hv', h⟩ := h
            obtain rfl : v = v' := Option.some.inj hv'
            exact h
      · calc _ = ε * ((charged honest tw s +
              (s.log.filter fun e' => !honest e'.1 && decide (tw x = tw e'.2)).length : ℕ) :
                ℝ≥0∞) := by
              rw [Nat.cast_add, mul_add, mul_comm, add_comm]
          _ ≤ _ := mul_le_mul_right (Nat.cast_le.mpr (charged_record_honest ho hc.1 hc.2 u)) ε

/-- **The charging argument.** From a state that is not bad, the probability that a run ends in a
bad state is at most the expectation of the final potential `ε * charged`. -/
theorem prEvent_bad_le_tsum
    (hunif : ∀ t, (tw t).isSome = true → ∀ v : T,
      Pr{let u ← ($ᵗ spec.Range t : ProbComp (spec.Range t))}[tag t u = v] ≤ ε)
    {α : Type} (oa : OracleComp (unifSpec + ownedSpec Ω spec) α) (s : OwnedCache Ω spec)
    (hs : ¬ Bad honest tw tag s) :
    Pr{let z ← (simulateQ (ownedRomImpl Ω spec) oa).run s}[Bad honest tw tag z.2] ≤
      ∑' z, Pr{let u ← (simulateQ (ownedRomImpl Ω spec) oa).run s}[u = z] *
        (ε * charged honest tw z.2) := by
  classical
  apply prEvent_le_expected_of_credit
  refine le_trans ?_ (expected_credit_of_increments (ownedRomImpl Ω spec)
    (fun s => Bad honest tw tag s) (fun s => ε * charged honest tw s)
    (fun t s z hz => ?_) (fun t s hs => bad_step hunif t s hs) oa s)
  · simp [hs]
  · rcases step_cases t s hz with h | ⟨o, x, u, -, -, h⟩
    · rw [h]
    · rw [h]
      exact mul_le_mul_right (Nat.cast_le.mpr (charged_le_record u)) ε

end Potential

/-! ## The bound -/

section Bound

variable {ι Ω W T : Type} {spec : OracleSpec ι} [DecidableEq ι]
  [∀ t, SampleableType (spec.Range t)]
  {honest : Ω → Bool} {tw : ι → Option W} {tag : (t : ι) → spec.Range t → T} {ε : ℝ≥0∞}

/-- **Collisions at honest points.** Let the tag of a fresh answer take each value with
probability at most `ε`, at every point that has a tweak. Run a computation that makes at most `q`
hash queries with non-honest owners against the random oracle with owners, from the empty cache.
The probability that, at the end, the entries with honest owners have at most one point per tweak
and some entry with an honest owner collides with another cached point of its tweak is at most
`q * ε`. The number of queries with honest owners does not enter. -/
theorem prEvent_honestCollision_le
    (hunif : ∀ t, (tw t).isSome = true → ∀ v : T,
      Pr{let u ← ($ᵗ spec.Range t : ProbComp (spec.Range t))}[tag t u = v] ≤ ε)
    {α : Type} (oa : OracleComp (unifSpec + ownedSpec Ω spec) α) {q : ℕ}
    (hq : IsQueryBoundP oa (IsOtherQuery honest) q) :
    Pr{let z ← (simulateQ (ownedRomImpl Ω spec) oa).run OwnedCache.empty}[
        HonestUnique honest tw z.2 ∧ HonestCollision honest tw tag z.2] ≤ q * ε := by
  classical
  calc _ ≤ Pr{let z ← (simulateQ (ownedRomImpl Ω spec) oa).run OwnedCache.empty}[
        Bad honest tw tag z.2] :=
        prEvent_mono_of_support _ _ _ fun z hz h =>
          .inr ⟨h.1, hit_of_honestCollision (covered_of_mem_support_run oa covered_empty hz)
            h.1 h.2⟩
    _ ≤ _ := prEvent_bad_le_tsum hunif oa _ not_bad_empty
    _ ≤ q * ε := tsum_prEvent_mul_le_of_forall_mem_support _ fun z hz => by
        rw [mul_comm]
        refine mul_le_mul_left (Nat.cast_le.mpr ?_) ε
        have h := otherCount_le_of_mem_support_run honest hq _ hz
        rw [show otherCount honest (OwnedCache.empty : OwnedCache Ω spec) = 0 from rfl,
          zero_add] at h
        exact (charged_le_otherCount honest tw z.2).trans h

/-- `prEvent_honestCollision_le` for a computation whose entries with honest owners have at most
one point per tweak at the end of every run: the probability of a collision at an honest point is
at most `q * ε`. -/
theorem prEvent_honestCollision_le_of_honestUnique
    (hunif : ∀ t, (tw t).isSome = true → ∀ v : T,
      Pr{let u ← ($ᵗ spec.Range t : ProbComp (spec.Range t))}[tag t u = v] ≤ ε)
    {α : Type} (oa : OracleComp (unifSpec + ownedSpec Ω spec) α) {q : ℕ}
    (hq : IsQueryBoundP oa (IsOtherQuery honest) q)
    (huniq : ∀ z ∈ support ((simulateQ (ownedRomImpl Ω spec) oa).run OwnedCache.empty),
      HonestUnique honest tw z.2) :
    Pr{let z ← (simulateQ (ownedRomImpl Ω spec) oa).run OwnedCache.empty}[
        HonestCollision honest tw tag z.2] ≤ q * ε :=
  (prEvent_mono_of_support _ _ _ fun z hz h => ⟨huniq z hz, h⟩).trans
    (prEvent_honestCollision_le hunif oa hq)

end Bound

end BonsaiProof.ROM
