import BonsaiProof.ROM.Instrumented
import BonsaiProof.Scheme.Calls
import VCVio.OracleComp.Constructions.SampleableType.Measure

/-!
# Collisions of F, H and T at honest points: the oracle side

The parts of the collision bound that concern the run of the instrumented experiment. The
deterministic parts are in `Calls.lean`, `Classify.lean` and `HonestTrace.lean` of
`BonsaiProof/Scheme/` and in `BonsaiProof/ROM/ForgedTrace.lean`, and
`BonsaiProof/ROM/CollisionBound.lean` puts the two together.

- `callTweak S` is the joint tweak of the roles F, H and T for the key with public seed `S`: the
  role and address of the call of F, H or T that evaluates a point (`Encodings.decode`), if its
  public seed is `S`. The calls of the other roles, and those under another seed, have no tweak.
- `nodeTag` is the 20-byte node that the specification reads from an answer, the tag of every
  collision and target event of the direct finish. `prEvent_nodeTag_le` is its uniformity for a
  fresh answer at every point, with `prEvent_first20_le` for the 64-byte answers.
- `FHTCollision S s` is the event on a final state, and `fhtCollision_of_collision` obtains it
  from a `Collision` under a table that agrees with the cache.
- **Provenance.** `Natural.sampled_mem_trace`: the points that a run of a specification function
  samples are evaluations of the function under every table that agrees with the final cache.
  `tagged_run` and `adversary_stage` describe the log after a phase with one owner and after the
  adversary's stage. A signing query with a context of more than 255 bytes samples no point
  (`validContext_of_sampled`), so every point owned by the signing oracle comes from a query with
  a valid context.
- **The bound.** The tweak depends on the public seed, which the experiment samples, so the
  generic lemma is applied after the sampling of `K` and `S` (`instrumentedBody`).
  `prEvent_le_of_fhtCollision`: an event that implies uniqueness and `FHTCollision` on every run
  has probability at most `q / 2^160`.
-/

open OracleSpec OracleComp ENNReal

namespace BonsaiProof.ROM

open BonsaiSpec.Scheme BonsaiSpec.Security.Oracle BonsaiSpec.Security.Games BonsaiProof.Scheme
  BonsaiProof.StandardModel

/-! ## The joint tweak of F, H and T -/

/-- The tweak of a point for the key with public seed `S`: the role and the address of the call of
F, H or T under `S` that evaluates the point. Points of other calls, and of calls under another
seed, have no tweak. -/
def callTweak (S : Node) (point : Point) : Option (Encodings.Role × Address) :=
  match Encodings.decode point with
  | some (.F S' A _) => if S' = S then some (.F, A) else none
  | some (.H S' A _ _) => if S' = S then some (.H, A) else none
  | some (.T S' A _) => if S' = S then some (.T, A) else none
  | _ => none

/-- A call of F, H or T of the key has its role and address as tweak. -/
theorem callTweak_of_isTweaked {S : Node} {c : Call} (hS : Encodings.OfSeed S c)
    (ht : IsTweaked c) :
    callTweak S c.point = Encodings.tweak c ∧ (Encodings.tweak c).isSome = true := by
  rw [callTweak, Encodings.decode_point c]
  cases c <;> simp_all [Encodings.OfSeed, IsTweaked, Encodings.role, Encodings.tweak,
    Encodings.address]

/-- A call of the key of another role has no tweak. -/
theorem callTweak_of_not_isTweaked {S : Node} {c : Call} (hS : Encodings.OfSeed S c)
    (ht : ¬ IsTweaked c) : callTweak S c.point = none := by
  rw [callTweak, Encodings.decode_point c]
  cases c <;> simp_all [IsTweaked, Encodings.role]

/-! ## The node of an answer -/

/-- The 20-byte node that the specification reads from an answer: the answer itself for BLAKE2s,
and `first20` of the 64-byte answer for BLAKE2b. -/
def nodeTag : (point : Point) → point.Out → Node
  | .blake2s _ _, out => out
  | .blake2b _ _, out => first20 out
  | .blake2bKey40 _ _ _, out => first20 out
  | .blake2bKey20 _ _ _, out => first20 out

/-- The digit hash under a table is the node of the answer at the point of its call. A proof
states the values of two digit-hash calls as nodes through this lemma: answers at two points have
types that are equal only after the points are evaluated. -/
theorem ofTable_G (f : QueryImpl hashSpec Id) (S : Node) (A : Address) (V : Node) (c : UInt32) :
    ((Hashes.ofTable f).G S A V c).run =
      nodeTag (Call.G S A V c).point (f (Call.G S A V c).point) := rfl

set_option maxRecDepth 8192 in
/-- `first20` of 64 uniform bytes takes each value with probability at most `2^-160`. -/
theorem prEvent_first20_le (v : Node) :
    Pr{let u ← ($ᵗ Vector UInt8 64 : ProbComp (Vector UInt8 64))}[first20 u = v] ≤
      1 / 2 ^ 160 := by
  have hcard : ∀ n, Fintype.card (Vector UInt8 n) = Fintype.card UInt8 ^ n := fun n => by
    rw [← Nat.card_eq_fintype_card, Nat.card_arrayVector, Nat.card_eq_fintype_card]
  have hle : (Finset.univ.filter fun u : Vector UInt8 64 => first20 u = v).card ≤
      Fintype.card UInt8 ^ 44 := by
    refine (Finset.card_le_card_of_injOn (t := Finset.univ)
      (fun u => Vector.ofFn fun i : Fin 44 => u[20 + i.val])
      (fun _ _ => Finset.mem_univ _) fun u hu u' hu' h => ?_).trans
      (le_of_eq (Finset.card_univ.trans (hcard 44)))
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hu hu'
    refine Vector.ext fun i hi => ?_
    by_cases h20 : i < 20
    · have h1 := congrArg (fun w : Node => w[i]) (hu.trans hu'.symm)
      simp only [first20, Vector.getElem_ofFn, Fin.getElem_fin] at h1
      exact h1
    · have h2 := congrArg (fun w : Vector UInt8 44 => w[i - 20]'(by omega)) h
      simp only [Vector.getElem_ofFn, show 20 + (i - 20) = i from by omega] at h2
      exact h2
  have h20 : ((Fintype.card UInt8 : ℕ) : ℝ≥0∞) ^ 20 = 2 ^ 160 := by
    rw [← FinEnum.card_eq_fintypeCard, FinEnum.card_UInt8, Nat.cast_pow, Nat.cast_ofNat,
      ← pow_mul]
  have h64 : ((Fintype.card UInt8 ^ 64 : ℕ) : ℝ≥0∞) =
      2 ^ 160 * ((Fintype.card UInt8 ^ 44 : ℕ) : ℝ≥0∞) := by
    rw [show (64 : ℕ) = 20 + 44 from rfl, pow_add, Nat.cast_mul, Nat.cast_pow, h20]
  rw [SampleableType.prEvent_uniformSample, hcard 64]
  refine ENNReal.div_le_of_le_mul ?_
  rw [h64, one_div, ← mul_assoc, ENNReal.inv_mul_cancel (by positivity) (by simp), one_mul]
  exact_mod_cast hle

/-- The node of a fresh answer takes each value with probability at most `2^-160`, at every
point. -/
theorem prEvent_nodeTag_le (point : Point) (v : Node) :
    Pr{let u ← ($ᵗ hashSpec.Range point : ProbComp (hashSpec.Range point))}[nodeTag point u = v] ≤
      1 / 2 ^ 160 := by
  rcases point with ⟨person, input⟩ | ⟨person, input⟩ | ⟨key, person, input⟩ | ⟨key, person, input⟩
  · change Pr{let u ← ($ᵗ Node : ProbComp Node)}[u = v] ≤ 1 / 2 ^ 160
    rw [SampleableType.prEvent_uniformSample_eq_singleton_natCard, Nat.card_arrayVector]
    have h8 : Nat.card UInt8 = 2 ^ 8 := by
      rw [Nat.card_eq_fintype_card, ← FinEnum.card_eq_fintypeCard, FinEnum.card_UInt8]
    rw [h8, ← pow_mul, one_div]
    norm_num
  all_goals exact prEvent_first20_le v

/-! ## The event on the final state -/

/-- **A collision of F, H or T at an honest point.** In the final state `s` of a run for a key
with public seed `S`: a call of F, H or T under `S` whose point was sampled by an honest owner,
and a different call under `S` of the same role at the same address, are both cached, and their
answers give the same node. -/
def FHTCollision (S : Node) (s : OwnedCache Owner hashSpec) : Prop :=
  ∃ (c c' : Call) (o : Owner), IsTweaked c ∧ Encodings.OfSeed S c ∧ IsTweaked c' ∧
    Encodings.OfSeed S c' ∧
    Encodings.tweak c = Encodings.tweak c' ∧ c' ≠ c ∧ (o, c.point) ∈ s.log ∧ o.honest = true ∧
    ∃ u u', s.cache c.point = some u ∧ s.cache c'.point = some u' ∧
      nodeTag c.point u = nodeTag c'.point u'

/-- A collision of F, H or T at an honest point is a collision at an honest point for the tweak
`callTweak S` and the tag `nodeTag`. -/
theorem honestCollision_of_fhtCollision {S : Node} {s : OwnedCache Owner hashSpec}
    (h : FHTCollision S s) : HonestCollision Owner.honest (callTweak S) nodeTag s := by
  obtain ⟨c, c', o, ht, hS, ht', hS', htw, hne, hlog, ho, u, u', hc, hc', htag⟩ := h
  refine ⟨o, _, c'.point, hlog, ho, fun hp => hne (Encodings.point_injective hp), ?_, ?_,
    u, u', hc, hc', htag⟩
  · rw [(callTweak_of_isTweaked hS ht).1]
    exact (callTweak_of_isTweaked hS ht).2
  · rw [(callTweak_of_isTweaked hS ht).1, (callTweak_of_isTweaked hS' ht').1, htw]

/-- **From the deterministic event to the event of the run.** Let `f` be a table that agrees with
the cache of the state `s`, whose logged points are cached. A collision of `Collision`
under the hash functions of `f`, between calls of F, H or T of the key with public seed `S`,
whose honest call was sampled by an honest owner and whose forged call is cached, is a collision
of F, H or T at an honest point of `s`. -/
theorem fhtCollision_of_collision {s : OwnedCache Owner hashSpec} (hs : s.Logged)
    {f : QueryImpl hashSpec Id} (hf : s.cache.AgreesWithFn f) {c c' : Call}
    (hc : Collision (Hashes.ofTable f) c c') (ht : IsTweaked c) {S : Node}
    (hS : Encodings.OfSeed S c) {o : Owner} (ho : o.honest = true) (hlog : (o, c.point) ∈ s.log)
    (hcached : (s.cache c'.point).isSome = true) : FHTCollision S s := by
  obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp (hs _ hlog)
  obtain ⟨u', hu'⟩ := Option.isSome_iff_exists.mp hcached
  have h1 : f c.point = u := hf hu
  have h2 : f c'.point = u' := hf hu'
  cases hc with
  | F S' A X X' ne eq =>
    have h3 : f (Call.F S' A X').point = f (Call.F S' A X).point := eq
    exact ⟨Call.F S' A X, Call.F S' A X', o, ht, hS, .inl rfl, hS, rfl,
      fun h => ne (by injection h), hlog, ho, u, u', hu, hu',
      (h1.symm.trans (h3.symm.trans h2) : u = u')⟩
  | G S' A V c V' c' ne eq => simp [IsTweaked, Encodings.role] at ht
  | H S' A L R L' R' ne eq =>
    have h3 : f (Call.H S' A L' R').point = f (Call.H S' A L R).point := eq
    exact ⟨Call.H S' A L R, Call.H S' A L' R', o, ht, hS, .inr (.inl rfl), hS, rfl,
      fun h => ne (by injection h with _ _ hL hR; rw [hL, hR]), hlog, ho, u, u', hu, hu',
      (h1.symm.trans (h3.symm.trans h2) : u = u')⟩
  | T S' A X X' ne eq =>
    have h3 : first20 (f (Call.T S' A X').point) = first20 (f (Call.T S' A X).point) := eq
    exact ⟨Call.T S' A X, Call.T S' A X', o, ht, hS, .inr (.inr rfl), hS, rfl,
      fun h => ne (by injection h), hlog, ho, u, u', hu, hu',
      (by rw [← h1, ← h2]; exact h3.symm : first20 u = first20 u')⟩

/-! ## Where the sampled points come from -/

section Provenance

/-- Every point that a run against the random oracle samples is logged by the same computation
under a table that agrees with the final cache, and the log only grows. -/
theorem exists_mem_run_logImpl_of_sampled {α : Type} (oa : OracleComp hashSpec α)
    {c c' : hashSpec.QueryCache} {a : α}
    (h : (a, c') ∈ support ((simulateQ hashSpec.randomOracle oa).run c))
    {f : QueryImpl hashSpec Id} (hf : c'.AgreesWithFn f) (log : Array Query) :
    (∀ q ∈ log, q ∈ ((simulateQ (logImpl f) oa).run log).run.2) ∧
      ∀ point, c point = none → (c' point).isSome = true →
        ∃ q ∈ ((simulateQ (logImpl f) oa).run log).run.2, q.point = point := by
  induction oa using OracleComp.inductionOn generalizing c log with
  | pure x =>
    rw [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at h
    obtain ⟨-, rfl⟩ := Prod.mk.inj h
    exact ⟨fun q hq => hq, fun point hn hs => by simp [hn] at hs⟩
  | query_bind t k ih =>
    rw [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at h
    obtain ⟨⟨u, c₁⟩, h₁, h₂⟩ := h
    have hc₁ : c₁ t = some u :=
      QueryImpl.withCaching_run_caches uniformSampleImpl t c (u, c₁) h₁
    have hle : c₁ ≤ c' :=
      QueryImpl.le_snd_of_mem_support_run_simulateQ_withCaching uniformSampleImpl (k u) h₂
    have hfu : f t = u := hf (hle hc₁)
    have hstep : (logImpl f t).run log = pure (u, log.push ⟨t, u⟩) := by
      subst hfu
      rfl
    rw [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, hstep, pure_bind]
    obtain ⟨ih₁, ih₂⟩ := ih u h₂ (log.push ⟨t, u⟩)
    refine ⟨fun q hq => ih₁ q (Array.mem_push.mpr (.inl hq)), fun point hn hs => ?_⟩
    by_cases hp : c₁ point = none
    · exact ih₂ point hp hs
    · have hpt : point = t := by
        by_contra hne
        refine hp ?_
        cases hct : c t with
        | some v =>
          rw [QueryImpl.withCaching_run_some uniformSampleImpl hct, support_pure,
            Set.mem_singleton_iff] at h₁
          rw [(Prod.mk.inj h₁).2]
          exact hn
        | none =>
          rw [QueryImpl.withCaching_run_none uniformSampleImpl hct, support_map] at h₁
          obtain ⟨v, -, hv⟩ := h₁
          rw [← (Prod.mk.inj hv).2, QueryCache.cacheQuery_of_ne _ _ hne]
          exact hn
      subst hpt
      exact ⟨⟨point, u⟩, ih₁ _ (Array.mem_push.mpr (.inr rfl)), rfl⟩

/-- **Sampled points are evaluations.** If a specification function, run against the random
oracle from the cache `c`, ends with the cache `c'`, then every point that `c'` holds and `c` does
not is an evaluation of the function with the logging hash functions of any table that agrees
with `c'`. -/
theorem _root_.BonsaiProof.Scheme.Natural.sampled_mem_trace {α : Type}
    {g : (m : Type → Type) → [Monad m] → Hashes m → m α} (hg : Natural g)
    {c c' : hashSpec.QueryCache} {a : α}
    (h : (a, c') ∈ support
      ((simulateQ hashSpec.romImpl (g (OracleComp gameSpec) Hashes.oracle)).run c))
    {f : QueryImpl hashSpec Id} (hf : c'.AgreesWithFn f) {point : Point}
    (hn : c point = none) (hs : (c' point).isSome = true) :
    ∃ q ∈ trace (g (StateT (Array Query) Id) (Hashes.ofTable f).logging), q.point = point := by
  rw [hg.simulateQ_oracle, show hashPart hashSpec.romImpl = hashSpec.randomOracle from rfl,
    ← hg.simulateQ_oracle_hash] at h
  have h' := (exists_mem_run_logImpl_of_sampled _ h hf #[]).2 point hn hs
  rwa [hg.simulateQ_oracle_hash, ofImpl_logImpl] at h'

/-- Uniform sampling leaves the state of the random oracle with owners unchanged. -/
theorem ownedRomImpl_run_liftM {α : Type} (oa : ProbComp α) (s : OwnedCache Owner hashSpec) :
    (simulateQ (ownedRomImpl Owner hashSpec) (liftM oa)).run s = (·, s) <$> oa := by
  have hq : ∀ t, simulateQ (ownedRomImpl Owner hashSpec)
      (liftM (unifSpec.query t) : OracleComp ownedGameSpec _) =
        ownedRomImpl Owner hashSpec (.inl t) := fun t => by
    change simulateQ (ownedRomImpl Owner hashSpec) (liftM (ownedGameSpec.query (.inl t))) = _
    rw [simulateQ_spec_query]
  change (simulateQ (ownedRomImpl Owner hashSpec)
    (simulateQ ⟨fun t => liftM (unifSpec.query t)⟩ oa)).run s = _
  rw [QueryImpl.simulateQ_simulateQ_eq_mk_of_apply hq]
  induction oa using OracleComp.inductionOn with
  | pure x => simp
  | query_bind t k ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, map_bind]
    rw [show (QueryImpl.mk fun t => ownedRomImpl Owner hashSpec (.inl t)) t =
      ownedRomImpl Owner hashSpec (.inl t) from rfl, ownedRomImpl_run_inl, bind_map_left]
    exact bind_congr fun u => ih u

/-- **A phase with one owner.** A run of a computation whose hash queries all have the owner `o`
is a run of the computation in the random-oracle model on the caches, and it extends the log by
entries with owner `o` at points that the initial cache does not hold. -/
theorem tagged_run {α : Type} (o : Owner) (oa : OracleComp gameSpec α)
    {s s' : OwnedCache Owner hashSpec} {a : α}
    (h : (a, s') ∈ support ((simulateQ (ownedRomImpl Owner hashSpec) (tagged o oa)).run s)) :
    (a, s'.cache) ∈ support ((simulateQ hashSpec.romImpl oa).run s.cache) ∧
      ∃ ext, s'.log = ext ++ s.log ∧ ∀ e ∈ ext, e.1 = o ∧ s.cache e.2 = none := by
  constructor
  · rw [← erase_tagged o oa, ← map_run_simulateQ_ownedRomImpl, support_map]
    exact ⟨(a, s'), h, rfl⟩
  · rw [tagged, QueryImpl.simulateQ_simulateQ_eq_mk_of_apply (fun _ => rfl)] at h
    have hinv := OracleComp.simulateQ_run_preservesInv
      (⟨fun t => simulateQ (ownedRomImpl Owner hashSpec) (tagImpl hashSpec o t)⟩ :
        QueryImpl gameSpec (StateT (OwnedCache Owner hashSpec) ProbComp))
      (fun s' => (∃ ext, s'.log = ext ++ s.log ∧ ∀ e ∈ ext, e.1 = o ∧ s.cache e.2 = none) ∧
        s.cache ≤ s'.cache)
      (fun t s₁ hs₁ z hz => ?_) oa s ⟨⟨[], rfl, by simp⟩, le_rfl⟩ (a, s') h
    · exact hinv.1
    · obtain ⟨⟨ext, hext, hown⟩, hle⟩ := hs₁
      rcases t with n | x
      · change z ∈ support ((simulateQ (ownedRomImpl Owner hashSpec)
          (liftM (ownedGameSpec.query (.inl n)))).run s₁) at hz
        rw [simulateQ_spec_query] at hz
        rcases step_cases _ s₁ hz with hz | ⟨_, _, _, ht, -, -⟩
        · rw [hz]
          exact ⟨⟨ext, hext, hown⟩, hle⟩
        · cases ht
      · change z ∈ support ((simulateQ (ownedRomImpl Owner hashSpec)
          (liftM (ownedGameSpec.query (.inr (o, x))))).run s₁) at hz
        rw [simulateQ_spec_query] at hz
        rcases step_cases _ s₁ hz with hz | ⟨o', x', u, ht, hx, hz⟩
        · rw [hz]
          exact ⟨⟨ext, hext, hown⟩, hle⟩
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Sum.inr.inj ht)
          rw [hz]
          refine ⟨⟨(o, x) :: ext, by simp [OwnedCache.record, hext], fun e he => ?_⟩,
            hle.trans (QueryCache.le_cacheQuery _ hx)⟩
          rcases List.mem_cons.mp he with rfl | he
          · refine ⟨rfl, ?_⟩
            cases hsx : s.cache x with
            | none => rfl
            | some v => rw [hle hsx] at hx; cases hx
          · exact hown e he

/-- **A refused signing query samples nothing.** If a run of the signing oracle on a query
samples a point, the context of the query is valid: it has at most 255 bytes. -/
theorem validContext_of_sampled {sk : SecretKey} {query : Bytes × Bytes}
    {ca cb : hashSpec.QueryCache} {r : Except SignError Bytes}
    (h : (r, cb) ∈ support ((simulateQ hashSpec.romImpl (signingOracle sk query)).run ca))
    {point : Point} (hn : ca point = none) (hs : (cb point).isSome = true) :
    validContext query = true := by
  by_contra hv
  rw [signingOracle_of_not_valid sk (by simpa using hv), simulateQ_pure, StateT.run_pure,
    support_pure, Set.mem_singleton_iff] at h
  obtain ⟨-, rfl⟩ := Prod.mk.inj h
  rw [hn] at hs
  cases hs

/-- **The adversary's stage.** A run of the tagged adversary with the owner-tagged signing oracle
extends the log by entries owned by the adversary, and by entries owned by the signing oracle,
each sampled in a run of the signing oracle on some query, a pair of a context and a message,
whose final cache is part of the final cache. The query has a valid context
(`validContext_of_sampled`): a refused query samples nothing. -/
theorem adversary_stage (sk : SecretKey) {α : Type} (oa : OracleComp (gameSpec + signSpec) α)
    {s₀ s : OwnedCache Owner hashSpec} {out : α × QueryLog signSpec} (hs₀ : s₀.Logged)
    (h : (out, s) ∈ support ((simulateQ (ownedRomImpl Owner hashSpec)
      (runWithLoggedOracle (ownedSigningOracle sk) (simulateQ advTagImpl oa))).run s₀)) :
    ∃ ext, s.log = ext ++ s₀.log ∧ ∀ e ∈ ext, e.1 = Owner.adversary ∨
      (e.1 = Owner.sign ∧ ∃ (query : Bytes × Bytes) (ca cb : hashSpec.QueryCache)
        (r : Except SignError Bytes),
        (r, cb) ∈ support ((simulateQ hashSpec.romImpl (signingOracle sk query)).run ca) ∧
          ca e.2 = none ∧ (cb e.2).isSome = true ∧ cb ≤ s.cache) := by
  classical
  let allowed : ownedGameSpec.Domain → Prop := fun t => ∀ o x, t = .inr (o, x) → o = .adversary
  let I : QueryLog signSpec → OwnedCache Owner hashSpec → Prop := fun _ s =>
    s.Logged ∧ ∃ ext, s.log = ext ++ s₀.log ∧ ∀ e ∈ ext, e.1 = Owner.adversary ∨
      (e.1 = Owner.sign ∧ ∃ (query : Bytes × Bytes) (ca cb : hashSpec.QueryCache)
        (r : Except SignError Bytes),
        (r, cb) ∈ support ((simulateQ hashSpec.romImpl (signingOracle sk query)).run ca) ∧
          ca e.2 = none ∧ (cb e.2).isSome = true ∧ cb ≤ s.cache)
  have hoa : AllQueriesSatisfy (simulateQ advTagImpl oa) (Sum.elim allowed fun _ => True) := by
    refine (isQueryBoundP_zero_iff _ _).1 (isQueryBoundP_simulateQ_zero oa fun t => ?_)
    rcases t with (n | point) | query <;>
      refine (isQueryBoundP_query_iff _ _ _).mpr fun hq => absurd ?_ hq
    · intro o x hx
      cases hx
    · intro o x hx
      obtain ⟨rfl, -⟩ := Prod.mk.inj (Sum.inr.inj hx)
      rfl
    · trivial
  refine (QueryImpl.holds_of_mem_support_run_add_withLogging (ownedRomImpl Owner hashSpec)
    (ownedSigningOracle sk) (allowed := allowed) I (fun t ht _ s hI z hz => ?_)
    (fun query _ s hI z hz => ?_) hoa (log₀ := []) ⟨hs₀, [], rfl, by simp⟩ h).2
  · obtain ⟨hlog, ext, hext, hw⟩ := hI
    rcases step_cases t s hz with hz | ⟨o, x, u, rfl, hx, hz⟩
    · rw [hz]
      exact ⟨hlog, ext, hext, hw⟩
    · rw [hz]
      refine ⟨logged_record hlog u, (o, x) :: ext, by simp [OwnedCache.record, hext],
        fun e he => ?_⟩
      rcases List.mem_cons.mp he with rfl | he
      · exact .inl (ht o x rfl)
      · exact (hw e he).imp id fun ⟨hs, query, ca, cb, r, h1, h2, h3, h4⟩ =>
          ⟨hs, query, ca, cb, r, h1, h2, h3, h4.trans (QueryCache.le_cacheQuery _ hx)⟩
  · obtain ⟨hlog, ext, hext, hw⟩ := hI
    obtain ⟨hrun, ext₂, hext₂, hown₂⟩ :=
      tagged_run Owner.sign (signingOracle sk query) (a := z.1) (s' := z.2) hz
    have hlog' : z.2.Logged := logged_of_mem_support_run _ hlog hz
    have hle := (le_of_mem_support_run _ hz).2
    refine ⟨hlog', ext₂ ++ ext, by rw [hext₂, hext, List.append_assoc], fun e he => ?_⟩
    rcases List.mem_append.mp he with he | he
    · exact .inr ⟨(hown₂ e he).1, query, s.cache, z.2.cache, z.1, hrun, (hown₂ e he).2,
        hlog' e (by rw [hext₂]; exact List.mem_append_left _ he), le_rfl⟩
    · exact (hw e he).imp id fun ⟨hs, query, ca, cb, r, h1, h2, h3, h4⟩ =>
        ⟨hs, query, ca, cb, r, h1, h2, h3, h4.trans hle⟩

/-- A computation without hash queries has no owner to attach. -/
@[simp] theorem tagged_pure {α : Type} (o : Owner) (a : α) :
    tagged o (pure a : OracleComp gameSpec α) = pure a := by
  simp [tagged]

/-- Post-processing the result of a logging computation does not change its evaluations. -/
theorem trace_map {α β : Type} (φ : α → β) (x : StateT (Array Query) Id α) :
    trace (φ <$> x) = trace x := by
  simp [trace]

end Provenance

/-! ## The bound, for a tweak that depends on the public seed -/

section Bound

variable {mode : Mode} {A : Adversary} {q qs : ℕ}

/-- The instrumented experiment after the sampling of `K` and `S`. -/
def instrumentedBody (mode : Mode) (A : Adversary) (pre : SecretKey → OracleComp gameSpec Unit)
    (post : Transcript → OracleComp gameSpec Unit) (K : Vector UInt8 40) (S : Node) :
    OracleComp ownedGameSpec Transcript := do
  let sk ← tagged .keyGen (keyGen Hashes.oracle ⟨K⟩ S mode)
  tagged .pre (pre sk)
  let pk := sk.publicKey.encode
  let ((ctx, M, sig), signed) ←
    runWithLoggedOracle (ownedSigningOracle sk) (simulateQ advTagImpl (A.main pk))
  let valid ← tagged .verify (verify Hashes.oracle pk ctx M sig)
  let t : Transcript := { K, S, sk, ctx, M, sig, signed, valid }
  tagged .post (post t)
  return t

/-- The instrumented experiment samples `K` and `S` and then runs `instrumentedBody`. -/
theorem instrumented_eq_body (mode : Mode) (A : Adversary)
    (pre : SecretKey → OracleComp gameSpec Unit) (post : Transcript → OracleComp gameSpec Unit) :
    instrumented mode A pre post = (do
      let K ← $ᵗ Vector UInt8 40
      let S ← $ᵗ Node
      instrumentedBody mode A pre post K S) :=
  rfl

/-- After the sampling of `K` and `S`, at most `q` hash queries have a non-honest owner. -/
theorem isQueryBoundP_instrumentedBody (hA : A.QueryBound q qs) (mode : Mode)
    (pre : SecretKey → OracleComp gameSpec Unit) (post : Transcript → OracleComp gameSpec Unit)
    (K : Vector UInt8 40) (S : Node) :
    IsQueryBoundP (instrumentedBody mode A pre post K S) (IsOtherQuery Owner.honest) q := by
  unfold instrumentedBody
  refine isQueryBoundP_zero_bind (isQueryBoundP_tagged_of_honest _ rfl _) fun sk => ?_
  refine isQueryBoundP_zero_bind (isQueryBoundP_tagged_of_honest _ rfl _) fun _ => ?_
  exact isQueryBoundP_adversary_verify (hA.hash _) sk _ fun z valid =>
    isQueryBoundP_zero_bind (isQueryBoundP_tagged_of_honest _ rfl _) fun _ =>
      isQueryBoundP_pure _ _ _

/-- A run of the experiment after the sampling of `K` and `S` is a run of the instrumented
experiment whose transcript has that `S`. -/
theorem mem_support_run_instrumented_of_body {pre : SecretKey → OracleComp gameSpec Unit}
    {post : Transcript → OracleComp gameSpec Unit} {K : Vector UInt8 40} {S : Node}
    {z : Transcript × OwnedCache Owner hashSpec}
    (hz : z ∈ support ((simulateQ (ownedRomImpl Owner hashSpec)
      (instrumentedBody mode A pre post K S)).run OwnedCache.empty)) :
    z ∈ support ((simulateQ (ownedRomImpl Owner hashSpec)
      (instrumented mode A pre post)).run OwnedCache.empty) ∧ z.1.S = S := by
  constructor
  · rw [instrumented_eq_body]
    simp only [simulateQ_bind, StateT.run_bind, mem_support_bind_iff, ownedRomImpl_run_liftM,
      support_map, Set.mem_image]
    exact ⟨_, ⟨K, by simp, rfl⟩, _, ⟨S, by simp, rfl⟩, hz⟩
  · have h := mem_support_of_mem_support_simulateQ_run _ _ _ hz
    simp only [instrumentedBody, mem_support_bind_iff, support_pure,
      Set.mem_singleton_iff] at h
    obtain ⟨_, -, _, -, _, -, _, -, _, -, h⟩ := h
    rw [h]

/-- **Collisions of F, H and T at honest points.** Let `E` be an event of the instrumented
experiment that implies, on every run, that the honestly sampled points have one call of F, H or T
per role and address under the public seed of the key, and that there is a collision of F, H or T
at an honest point. For an adversary of cost at most `q`, `E` has probability at most
`q / 2^160`. The three roles share the bound. -/
theorem prEvent_le_of_fhtCollision (hA : A.QueryBound q qs)
    (pre : SecretKey → OracleComp gameSpec Unit) (post : Transcript → OracleComp gameSpec Unit)
    (E : Transcript × OwnedCache Owner hashSpec → Prop)
    (hE : ∀ z ∈ support ((simulateQ (ownedRomImpl Owner hashSpec)
      (instrumented mode A pre post)).run OwnedCache.empty), E z →
        HonestUnique Owner.honest (callTweak z.1.S) z.2 ∧ FHTCollision z.1.S z.2) :
    Pr{let z ← (simulateQ (ownedRomImpl Owner hashSpec)
        (instrumented mode A pre post)).run OwnedCache.empty}[E z] ≤ q / 2 ^ 160 := by
  rw [instrumented_eq_body]
  simp only [simulateQ_bind, StateT.run_bind, ownedRomImpl_run_liftM, bind_map_left]
  refine prEvent_bind_le_of_forall_le _ _ _ fun K => prEvent_bind_le_of_forall_le _ _ _ fun S => ?_
  have h := prEvent_honestCollision_le (honest := Owner.honest) (tw := callTweak S)
    (tag := nodeTag) (ε := 1 / 2 ^ 160) (fun point _ v => prEvent_nodeTag_le point v) _
    (isQueryBoundP_instrumentedBody hA mode pre post K S)
  rw [mul_one_div] at h
  refine (prEvent_mono_of_support _ _ _ fun z hz hEz => ?_).trans h
  obtain ⟨hmem, hS⟩ := mem_support_run_instrumented_of_body hz
  obtain ⟨hu, hc⟩ := hE z hmem hEz
  rw [hS] at hu hc
  exact ⟨hu, honestCollision_of_fhtCollision hc⟩

end Bound

end BonsaiProof.ROM
