import BonsaiProof.Compression.LazyClass
import VCVio.OracleComp.SimSemantics.StateT.UntilBad

/-!
# Hidden inputs of BLAKE2s compressions

The generic hop of the compression model for values that a game derives from a hidden input:
the secrets of a key from SK.seed, and the challenges of SM-UD from hidden nodes. In the real
game such a value is the answer of a BLAKE2s compression whose block holds the hidden input. In
the ideal game it is a fresh uniform answer. The games differ only if a compression query is
made at the point of a hidden call, and the ideal game does not use the hidden inputs.

**Setting.** A program queries the compression oracles with an owner (`oSpec`) and makes hidden
calls (`hidSpec I`), one for each index of a type `I`. The point of the hidden call of the index
`i` with the secret `s` is `pt i s`, and `sec i` is the secret of the index `i`.

- `realImpl pt sec`: one lazily sampled compression function answers the compression queries
  and, at `pt i (sec i)`, the hidden call of `i`. Its log holds the fresh samples of the
  compression queries. Without the log it is `romImpl` on the program with the hidden calls as
  compression queries (`substImpl`, `map_run_realImpl`).
- `idealImpl`: the compression queries go to the lazily sampled compression function with its
  log, and the hidden calls to an independent lazily sampled function of the index. It does not
  mention `pt` or `sec`.
- `merge pt sec`: the state of the real handler for a state of the ideal one.
- `HidQueried pt sec`: the table of the compression function holds the point of a hidden call.

**Statements.**

- `dominated`: the ideal handler dominates the real one through `merge` until `HidQueried`
  (`QueryImpl.DominatedUntilBad` of VCVio), if hidden calls of different indices have different
  points.
- `prEvent_real_le`: an event of the output and the log of the real run is at most the event in
  the ideal run plus the probability of `HidQueried` in the ideal run. The events of the log
  are what the transfer of a class count between two games needs
  (`tsum_mul_le_add_of_prEvent_le`).
- `prEvent_hidQueried_le`: for secrets drawn so that a query is the point of a hidden call with
  probability at most `ε`, a table holds such a point with probability at most `ε` times the
  number of its logged points of the shape of these points.
- `prEvent_real_le_ideal_add`: the two together, for secrets drawn independently of the program.

The shape is a class of queries that is fixed before the run, as `classCount` needs it. The
points of the hidden calls may depend on a chaining value that the run samples.
-/

open OracleSpec OracleComp ENNReal

namespace BonsaiProof.Compression

open BonsaiSpec BonsaiSpec.Scheme BonsaiSpec.Security BonsaiSpec.Security.Compression
  BonsaiProof.ROM

/-- The hidden calls: one for each index, with the answer of a BLAKE2s compression. -/
abbrev hidSpec (I : Type) : OracleSpec I := fun _ => Vector UInt32 8

/-- The compression oracles with an owner, and the hidden calls. -/
abbrev ohSpec (I : Type) := oSpec + hidSpec I

section Hidden

variable {I Sct : Type} (pt : I → Sct → Input UInt32) (sec : I → Sct)

/-- The real hidden calls as compression queries: the owners are forgotten, and the hidden call
of the index `i` is the BLAKE2s compression at `pt i (sec i)`. -/
def substImpl : QueryImpl (ohSpec I) (OracleComp Security.Compression.gameSpec) :=
  ⟨fun t => match t with
    | .inl (.inl n) => liftM (Security.Compression.gameSpec.query (.inl n))
    | .inl (.inr q) => liftM (Security.Compression.gameSpec.query (.inr q.2))
    | .inr i => liftM (Security.Compression.gameSpec.query (.inr (.blake2s (pt i (sec i)))))⟩

/-- **The real handler**: one lazily sampled compression function answers the compression
queries and the hidden calls. The log holds the fresh samples of the compression queries, not
those of the hidden calls. -/
noncomputable def realImpl : QueryImpl (ohSpec I) (StateT OCache ProbComp) :=
  ⟨fun t => match t with
    | .inl t => ownedRomImpl Bool compSpec t
    | .inr i => StateT.mk fun s =>
        (fun z => (z.1, (⟨z.2, s.log⟩ : OCache))) <$>
          (compSpec.randomOracle (.blake2s (pt i (sec i)))).run s.cache⟩

variable [DecidableEq I]

/-- The state of the ideal handler: the lazily sampled compression function with its log, and
the lazily sampled answers of the hidden calls. -/
abbrev HidState (I : Type) := OCache × (hidSpec I).QueryCache

/-- **The ideal handler**: the compression queries go to the lazily sampled compression
function, and the hidden calls to an independent lazily sampled function of the index. -/
noncomputable def idealImpl : QueryImpl (ohSpec I) (StateT (HidState I) ProbComp) :=
  ⟨fun t => match t with
    | .inl t => StateT.mk fun st =>
        (fun z => (z.1, (z.2, st.2))) <$> (ownedRomImpl Bool compSpec t).run st.1
    | .inr i => StateT.mk fun st =>
        (fun z => (z.1, (st.1, z.2))) <$> ((hidSpec I).randomOracle i).run st.2⟩

open Classical in
/-- The index of the hidden call whose point is `y`, if there is one. -/
noncomputable def hidIdx (y : Input UInt32) : Option I :=
  if h : ∃ i, pt i (sec i) = y then some (Classical.choose h) else none

/-- The table of the real handler for a state of the ideal one: the answers of the hidden calls
at their points, over the table of the compression function. -/
noncomputable def mergeCache (c : compSpec.QueryCache) (d : (hidSpec I).QueryCache) :
    compSpec.QueryCache := QueryCache.ofFn fun x =>
  match x with
  | .blake2s y =>
    match hidIdx pt sec y with
    | some i => (d i).orElse fun _ => c (.blake2s y)
    | none => c (.blake2s y)
  | .blake2b y => c (.blake2b y)

/-- The state of the real handler for a state of the ideal one. -/
noncomputable def merge (st : HidState I) : OCache :=
  ⟨mergeCache pt sec st.1.cache st.2, st.1.log⟩

/-- A compression query was made at the point of a hidden call. -/
def HidQueried (st : HidState I) : Prop :=
  ∃ i, st.1.cache (.blake2s (pt i (sec i))) ≠ none

variable {pt sec}

omit [DecidableEq I] in
theorem hidIdx_pt (hinj : ∀ i i', pt i (sec i) = pt i' (sec i') → i = i') (i : I) :
    hidIdx pt sec (pt i (sec i)) = some i := by
  unfold hidIdx
  split_ifs with h
  · exact congrArg some (hinj _ _ (Classical.choose_spec h))
  · exact absurd ⟨i, rfl⟩ h

omit [DecidableEq I] in
theorem hidIdx_eq_none {y : Input UInt32} (hy : ∀ i, pt i (sec i) ≠ y) :
    hidIdx pt sec y = none := by
  unfold hidIdx
  split_ifs with h
  · exact absurd h.choose_spec (hy _)
  · rfl

omit [DecidableEq I] in
theorem mergeCache_hid (hinj : ∀ i i', pt i (sec i) = pt i' (sec i') → i = i')
    (c : compSpec.QueryCache) (d : (hidSpec I).QueryCache) (i : I) :
    mergeCache pt sec c d (.blake2s (pt i (sec i))) =
      (d i).orElse fun _ => c (.blake2s (pt i (sec i))) := by
  change (match hidIdx pt sec (pt i (sec i)) with
    | some i' => (d i').orElse fun _ => c (.blake2s (pt i (sec i)))
    | none => c (.blake2s (pt i (sec i))) : Option (Vector UInt32 8)) = _
  rw [hidIdx_pt hinj]

omit [DecidableEq I] in
theorem mergeCache_of_not_hid (c : compSpec.QueryCache) (d : (hidSpec I).QueryCache)
    {x : Security.Compression.Query} (hx : ∀ i, x ≠ .blake2s (pt i (sec i))) :
    mergeCache pt sec c d x = c x := by
  cases x with
  | blake2s y =>
    change (match hidIdx pt sec y with
      | some i' => (d i').orElse fun _ => c (.blake2s y)
      | none => c (.blake2s y) : Option (Vector UInt32 8)) = _
    rw [hidIdx_eq_none fun i hi => hx i (by rw [hi])]
  | blake2b y => rfl

omit [DecidableEq I] in
theorem mergeCache_empty (c : compSpec.QueryCache) : mergeCache pt sec c ∅ = c := by
  ext x : 1
  cases x with
  | blake2s y =>
    change (match hidIdx pt sec y with
      | some i' => ((∅ : (hidSpec I).QueryCache) i').orElse fun _ => c (.blake2s y)
      | none => c (.blake2s y) : Option (Vector UInt32 8)) = _
    split <;> rfl
  | blake2b y => rfl

omit [DecidableEq I] in
/-- A fresh answer of the compression function, outside the points of the hidden calls. -/
theorem mergeCache_cacheQuery (c : compSpec.QueryCache) (d : (hidSpec I).QueryCache)
    {x : Security.Compression.Query} (hx : ∀ i, x ≠ .blake2s (pt i (sec i))) (u : x.Out) :
    mergeCache pt sec (c.cacheQuery x u) d = (mergeCache pt sec c d).cacheQuery x u := by
  ext y : 1
  by_cases hy : y = x
  · subst hy
    rw [mergeCache_of_not_hid _ _ hx, QueryCache.cacheQuery_self, QueryCache.cacheQuery_self]
  · rw [QueryCache.cacheQuery_of_ne _ _ hy]
    cases y with
    | blake2s y =>
      change (match hidIdx pt sec y with
        | some i' => (d i').orElse fun _ => (c.cacheQuery x u) (.blake2s y)
        | none => (c.cacheQuery x u) (.blake2s y) : Option (Vector UInt32 8)) =
        (match hidIdx pt sec y with
        | some i' => (d i').orElse fun _ => c (.blake2s y)
        | none => c (.blake2s y) : Option (Vector UInt32 8))
      rw [QueryCache.cacheQuery_of_ne _ _ hy]
    | blake2b y => exact QueryCache.cacheQuery_of_ne _ _ hy

/-- A fresh answer of a hidden call. -/
theorem mergeCache_cacheQuery_hid (hinj : ∀ i i', pt i (sec i) = pt i' (sec i') → i = i')
    (c : compSpec.QueryCache) (d : (hidSpec I).QueryCache) (i : I) (u : Vector UInt32 8) :
    mergeCache pt sec c (d.cacheQuery i u) =
      (mergeCache pt sec c d).cacheQuery (.blake2s (pt i (sec i))) u := by
  ext y : 1
  by_cases hy : y = .blake2s (pt i (sec i))
  · subst hy
    rw [mergeCache_hid hinj, QueryCache.cacheQuery_self]
    exact (QueryCache.cacheQuery_self (spec := compSpec) _ (.blake2s (pt i (sec i))) u).symm
  · refine Eq.trans ?_ (QueryCache.cacheQuery_of_ne (spec := compSpec) _
      (t := .blake2s (pt i (sec i))) u hy).symm
    cases y with
    | blake2s y =>
      change (match hidIdx pt sec y with
        | some i' => ((d.cacheQuery i u) i').orElse fun _ => c (.blake2s y)
        | none => c (.blake2s y) : Option (Vector UInt32 8)) =
        (match hidIdx pt sec y with
        | some i' => (d i').orElse fun _ => c (.blake2s y)
        | none => c (.blake2s y) : Option (Vector UInt32 8))
      cases hi : hidIdx pt sec y with
      | none => rfl
      | some i' =>
        have hne : i' ≠ i := fun h => by
          subst h
          unfold hidIdx at hi
          split_ifs at hi with hex
          have := Classical.choose_spec hex
          rw [Option.some.inj hi] at this
          exact hy (by rw [this])
        simp only [QueryCache.cacheQuery_of_ne _ _ hne]
    | blake2b y => rfl

/-! ## The steps of the two handlers -/

omit [DecidableEq I] in
theorem realImpl_run_inl (t : oSpec.Domain) (s : OCache) :
    (realImpl pt sec (.inl t)).run s = (ownedRomImpl Bool compSpec t).run s := rfl

omit [DecidableEq I] in
theorem realImpl_run_hid (i : I) (s : OCache) :
    (realImpl pt sec (.inr i)).run s =
      (fun z => (z.1, (⟨z.2, s.log⟩ : OCache))) <$>
        (compSpec.randomOracle (.blake2s (pt i (sec i)))).run s.cache := rfl

theorem idealImpl_run_inl (t : oSpec.Domain) (st : HidState I) :
    (idealImpl (I := I) (.inl t)).run st =
      (fun z => (z.1, (z.2, st.2))) <$> (ownedRomImpl Bool compSpec t).run st.1 := rfl

theorem idealImpl_run_hid (i : I) (st : HidState I) :
    (idealImpl (I := I) (.inr i)).run st =
      (fun z => (z.1, (st.1, z.2))) <$> ((hidSpec I).randomOracle i).run st.2 := rfl

/-! ## Domination -/

/-- **The ideal handler dominates the real one until a compression query at the point of a
hidden call.** The points of the hidden calls of different indices are different. -/
theorem dominated (hinj : ∀ i i', pt i (sec i) = pt i' (sec i') → i = i') :
    QueryImpl.DominatedUntilBad (idealImpl (I := I)) (realImpl pt sec) (merge pt sec)
      (fun _ => True) (HidQueried pt sec) := by
  refine QueryImpl.DominatedUntilBad.of_evalDistEq_or_bad fun t st _ hb => ?_
  have hmain : ∀ i, st.1.cache (.blake2s (pt i (sec i))) = none := fun i => by
    by_contra h
    exact hb ⟨i, h⟩
  rcases t with (n | ⟨o, x⟩) | i
  · left
    rw [idealImpl_run_inl, ownedRomImpl_run_inl, realImpl_run_inl, ownedRomImpl_run_inl]
    simp only [Functor.map_map]
    exact EvalDistEq.rfl
  · cases hx : st.1.cache x with
    | some u =>
      left
      have hnh : ∀ i, x ≠ .blake2s (pt i (sec i)) := fun i hi => by
        subst hi
        rw [hmain i] at hx
        cases hx
      have hm : (merge pt sec st).cache x = some u := by
        rw [merge, mergeCache_of_not_hid _ _ hnh, hx]
      rw [idealImpl_run_inl, ownedRomImpl_run_of_some o hx, realImpl_run_inl,
        ownedRomImpl_run_of_some o hm]
      simp only [map_pure]
      exact EvalDistEq.rfl
    | none =>
      by_cases hh : ∃ i, x = .blake2s (pt i (sec i))
      · right
        intro z hz
        obtain ⟨i, rfl⟩ := hh
        rw [idealImpl_run_inl, ownedRomImpl_run_of_none o hx, Functor.map_map,
          support_map] at hz
        obtain ⟨u, -, rfl⟩ := hz
        exact ⟨i, by simp [OwnedCache.record]⟩
      · left
        have hnh : ∀ i, x ≠ .blake2s (pt i (sec i)) := fun i hi => hh ⟨i, hi⟩
        have hm : (merge pt sec st).cache x = none := by
          rw [merge, mergeCache_of_not_hid _ _ hnh, hx]
        rw [idealImpl_run_inl, ownedRomImpl_run_of_none o hx, realImpl_run_inl,
          ownedRomImpl_run_of_none o hm]
        simp only [Functor.map_map, merge, OwnedCache.record, mergeCache_cacheQuery _ _ hnh]
        exact EvalDistEq.rfl
  · cases hd : st.2 i with
    | some u =>
      left
      have hm : (merge pt sec st).cache (.blake2s (pt i (sec i))) = some u := by
        rw [merge, mergeCache_hid hinj, hd]
        rfl
      rw [idealImpl_run_hid, realImpl_run_hid, OracleSpec.randomOracle, OracleSpec.randomOracle,
        QueryImpl.withCaching_run_some _ hd, QueryImpl.withCaching_run_some _ hm]
      simp only [map_pure]
      exact EvalDistEq.rfl
    | none =>
      left
      have hm : (merge pt sec st).cache (.blake2s (pt i (sec i))) = none := by
        rw [merge, mergeCache_hid hinj, hd]
        exact hmain i
      rw [idealImpl_run_hid, realImpl_run_hid, OracleSpec.randomOracle, OracleSpec.randomOracle,
        QueryImpl.withCaching_run_none _ hd, QueryImpl.withCaching_run_none _ hm]
      simp only [Functor.map_map, merge, mergeCache_cacheQuery_hid hinj]
      exact EvalDistEq.rfl

/-- A step of the ideal handler on the compression oracles leaves the first component as it is
or records one fresh sample in it; a hidden call leaves it as it is. -/
theorem idealImpl_step_cases (t : (ohSpec I).Domain) (st : HidState I)
    {z : (ohSpec I).Range t × HidState I} (hz : z ∈ support ((idealImpl (I := I) t).run st)) :
    z.2.1 = st.1 ∨ ∃ o x, ∃ u : compSpec.Range x, st.1.cache x = none ∧
      z.2.1 = st.1.record o x u := by
  rcases t with t | j
  · rw [idealImpl_run_inl, support_map] at hz
    obtain ⟨y, hy, rfl⟩ := hz
    rcases step_cases t st.1 hy with h | ⟨o, x, u, -, hx, h⟩
    · exact .inl h
    · exact .inr ⟨o, x, u, hx, h⟩
  · rw [idealImpl_run_hid, support_map] at hz
    obtain ⟨y, -, rfl⟩ := hz
    exact .inl rfl

/-- The ideal handler keeps a compression query at the point of a hidden call. -/
theorem preservesInv_hidQueried :
    QueryImpl.PreservesInv (idealImpl (I := I)) (HidQueried pt sec) := by
  rintro t st ⟨i, hi⟩ z hz
  refine ⟨i, ?_⟩
  rcases idealImpl_step_cases t st hz with h | ⟨o, x, u, hx, h⟩
  · rwa [h]
  · rw [h]
    by_cases hxi : Security.Compression.Query.blake2s (pt i (sec i)) = x
    · subst hxi
      exact absurd hx hi
    · change (st.1.cache.cacheQuery x u) _ ≠ none
      rwa [QueryCache.cacheQuery_of_ne _ _ hxi]

/-- In every run of the ideal handler from a state whose cached points are logged, the cached
points are logged. -/
theorem covered_of_mem_support_ideal {α : Type} (oa : OracleComp (ohSpec I) α) {st : HidState I}
    (hs : st.1.Covered) {z : α × HidState I}
    (hz : z ∈ support ((simulateQ (idealImpl (I := I)) oa).run st)) : z.2.1.Covered :=
  OracleComp.simulateQ_run_preservesInv (idealImpl (I := I)) (fun st => st.1.Covered)
    (fun t st hs z hz => by
      rcases idealImpl_step_cases t st hz with h | ⟨o, x, u, -, h⟩ <;> rw [h]
      exacts [hs, covered_record hs u]) oa st hs z hz

/-- **Real against ideal.** An event of the output and the log with the real hidden calls is at
most the event with the ideal ones, plus the probability that the ideal run makes a compression
query at the point of a hidden call. -/
theorem prEvent_real_le (hinj : ∀ i i', pt i (sec i) = pt i' (sec i') → i = i') {α : Type}
    (oa : OracleComp (ohSpec I) α) (s : OCache)
    (P : α × List (Bool × Security.Compression.Query) → Prop) :
    Pr{let z ← (simulateQ (realImpl pt sec) oa).run s}[P (z.1, z.2.log)] ≤
      Pr{let z ← (simulateQ (idealImpl (I := I)) oa).run (s, ∅)}[P (z.1, z.2.1.log)] +
        Pr{let z ← (simulateQ (idealImpl (I := I)) oa).run (s, ∅)}[HidQueried pt sec z.2] := by
  have h := (dominated hinj).prEvent_simulateQ_run_le_map_or_bad (fun _ _ _ _ _ => trivial)
    preservesInv_hidQueried oa (s, ∅) trivial (fun z => P (z.1, z.2.log))
  rw [show merge pt sec (s, ∅) = s from by rw [merge, mergeCache_empty]] at h
  exact h.trans (prEvent_or_le _ _ _)

omit [DecidableEq I] in
/-- **Without the log, the real handler is the lazily sampled compression function** on the
program with the hidden calls as compression queries. -/
theorem map_run_realImpl {α : Type} (oa : OracleComp (ohSpec I) α) (s : OCache) :
    Prod.map id OwnedCache.cache <$> (simulateQ (realImpl pt sec) oa).run s =
      (simulateQ compSpec.romImpl (simulateQ (substImpl pt sec) oa)).run s.cache := by
  rw [← QueryImpl.simulateQ_compose]
  refine OracleComp.map_run_simulateQ_eq_of_query_map_eq_inv' (realImpl pt sec)
    (compSpec.romImpl ∘ₛ substImpl pt sec) (fun _ => True) OwnedCache.cache
    (fun _ _ _ _ _ => trivial) (fun t s _ => ?_) oa s trivial
  rcases t with (n | ⟨o, x⟩) | i
  · rw [realImpl_run_inl, ownedRomImpl_run_inl]
    change _ = (simulateQ compSpec.romImpl
      (liftM (Security.Compression.gameSpec.query (.inl n)))).run s.cache
    rw [simulateQ_spec_query]
    simp [unifFwdImpl]
  · change _ = (simulateQ compSpec.romImpl
      (liftM (Security.Compression.gameSpec.query (.inr x)))).run s.cache
    rw [simulateQ_spec_query, realImpl_run_inl]
    cases hx : s.cache x with
    | some u =>
      rw [ownedRomImpl_run_of_some o hx]
      exact ((QueryImpl.withCaching_run_some _ hx).trans (by simp)).symm
    | none =>
      rw [ownedRomImpl_run_of_none o hx]
      refine Eq.trans ?_ (QueryImpl.withCaching_run_none _ hx).symm
      simp [OwnedCache.record]
  · change _ = (simulateQ compSpec.romImpl
      (liftM (Security.Compression.gameSpec.query (.inr (.blake2s (pt i (sec i))))))).run s.cache
    rw [simulateQ_spec_query, realImpl_run_hid]
    exact (Functor.map_map _ _ _).trans (id_map _)

/-! ## Programs without hidden calls -/

omit [DecidableEq I] in
/-- The real handler on a program without hidden calls is the lazily sampled compression
function with its log. -/
theorem simulateQ_realImpl_liftM {α : Type} (x : OracleComp oSpec α) :
    simulateQ (realImpl pt sec) (liftM x : OracleComp (ohSpec I) α) =
      simulateQ (ownedRomImpl Bool compSpec) x :=
  QueryImpl.simulateQ_liftM_eq_of_query _ _ (fun t => simulateQ_spec_query _ (Sum.inl t)) x

/-- The ideal handler on a program without hidden calls is the lazily sampled compression
function with its log, and leaves the answers of the hidden calls. -/
theorem run_simulateQ_idealImpl_liftM {α : Type} (x : OracleComp oSpec α) (st : HidState I) :
    (simulateQ (idealImpl (I := I)) (liftM x : OracleComp (ohSpec I) α)).run st =
      (fun z => (z.1, (z.2, st.2))) <$> (simulateQ (ownedRomImpl Bool compSpec) x).run st.1 := by
  have e : simulateQ (idealImpl (I := I)) (liftM x : OracleComp (ohSpec I) α) =
      simulateQ (⟨fun t => idealImpl (I := I) (.inl t)⟩ :
        QueryImpl oSpec (StateT (HidState I) ProbComp)) x :=
    QueryImpl.simulateQ_liftM_eq_of_query _ _ (fun t => simulateQ_spec_query _ (Sum.inl t)) x
  rw [e]
  clear e
  induction x using OracleComp.inductionOn generalizing st with
  | pure a => simp
  | query_bind t k ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
    change (idealImpl (I := I) (.inl t)).run st >>= _ = _
    rw [idealImpl_run_inl]
    refine (bind_map_left _ _ _).trans ((bind_congr fun z => ?_).trans (map_bind _ _ _).symm)
    exact ih z.1 (z.2, st.2)

end Hidden

/-! ## Secrets that the ideal run does not use -/

section Secret

variable {I Sct : Type} [DecidableEq I] {pt : I → Sct → Input UInt32}

omit [DecidableEq I] in
/-- For secrets drawn so that a compression query is the point of a hidden call with probability
at most `ε`, a covered table holds the point of a hidden call with probability at most `ε` times
the number of its logged points of the shape of these points. -/
theorem prEvent_hidQueried_le {ms : ProbComp (I → Sct)} {ε : ℝ≥0∞}
    (shape : Security.Compression.Query → Bool)
    (hε : ∀ x : Security.Compression.Query,
      Pr{let sec ← ms}[∃ i, x = .blake2s (pt i (sec i))] ≤ ε)
    (hshape : ∀ i s, shape (.blake2s (pt i s)) = true) (st : HidState I) (hc : st.1.Covered) :
    Pr{let sec ← ms}[HidQueried pt sec st] ≤ ε * (st.1.log.countP fun e => shape e.2 : ℕ) := by
  have h := prEvent_exists_mem_list_le ms (st.1.log.filter fun e => shape e.2)
    (fun e sec => ∃ i, e.2 = .blake2s (pt i (sec i))) (ε := ε) fun e _ => hε e.2
  rw [← List.countP_eq_length_filter, mul_comm] at h
  refine (prEvent_mono _ _ _ fun sec hq => ?_).trans h
  obtain ⟨i, hi⟩ := hq
  obtain ⟨o, ho⟩ := hc _ (Option.isSome_iff_ne_none.mpr hi)
  exact ⟨(o, _), List.mem_filter.mpr ⟨ho, hshape i _⟩, i, rfl⟩

/-- **The hidden-input bound.** Draw the secrets independently of the program, so that a
compression query is the point of a hidden call with probability at most `ε`. An event of the
output with the real hidden calls is at most the event with the ideal ones, plus `ε` times the
expected number of logged points of the shape of the hidden calls in the ideal run. -/
theorem prEvent_real_le_ideal_add {ms : ProbComp (I → Sct)} {ε : ℝ≥0∞}
    (shape : Security.Compression.Query → Bool)
    (hinj : ∀ i i' s s', pt i s = pt i' s' → i = i')
    (hε : ∀ x : Security.Compression.Query,
      Pr{let sec ← ms}[∃ i, x = .blake2s (pt i (sec i))] ≤ ε)
    (hshape : ∀ i s, shape (.blake2s (pt i s)) = true) {α : Type}
    (oa : OracleComp (ohSpec I) α) (s : OCache) (hs : s.Covered)
    (P : α × List (Bool × Security.Compression.Query) → Prop) :
    Pr{let sec ← ms; let z ← (simulateQ (realImpl pt sec) oa).run s}[P (z.1, z.2.log)] ≤
      Pr{let z ← (simulateQ (idealImpl (I := I)) oa).run (s, ∅)}[P (z.1, z.2.1.log)] +
        ε * ∑' z, Pr{let u ← (simulateQ (idealImpl (I := I)) oa).run (s, ∅)}[u = z] *
          (z.2.1.log.countP fun e => shape e.2 : ℕ) := by
  set X := (simulateQ (idealImpl (I := I)) oa).run (s, ∅) with hX
  have hA := prEvent_bind_le_add_of_forall_le' ms
    (fun sec => (simulateQ (realImpl pt sec) oa).run s) (fun _ => X) (fun _ => X)
    (fun _ z => P (z.1, z.2.log)) (fun _ z => P (z.1, z.2.1.log))
    (fun sec z => HidQueried pt sec z.2)
    fun sec => prEvent_real_le (fun i i' h => hinj i i' _ _ h) oa s P
  refine hA.trans (add_le_add ?_ ?_)
  · exact prEvent_bind_le_of_forall_le' ms (fun _ => X) (fun _ z => P (z.1, z.2.1.log))
      fun _ => le_rfl
  · have hswap := prEvent_bind_bind_swap ms X fun sec z => pure (HidQueried pt sec z.2)
    have e := prEvent_bind_eq_tsum X (fun z => (fun sec => (z, sec)) <$> ms)
      fun y => HidQueried pt y.2 y.1.2
    simp only [prEvent_norm] at hswap e ⊢
    rw [hswap, e, ← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun z => ?_
    rw [mul_left_comm]
    by_cases hz : z ∈ support X
    · refine mul_le_mul_right ?_ _
      have h := prEvent_hidQueried_le shape hε hshape z.2
        (covered_of_mem_support_ideal oa hs hz)
      simpa only [prEvent_norm] using h
    · simp [prEvent_eq_zero_of_not_mem_support _ hz]

end Secret

end BonsaiProof.Compression
