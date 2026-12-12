import BonsaiProof.Compression.HiddenInput

/-!
# Hidden inputs of challenges beside public evaluations

The generic hop of the compression model for SM-UD: a game asks for challenges, each the digest
of a hidden input under a tweak, and evaluates the same function in public. In the real game a
challenge at the index `i` is the answer of the BLAKE2s compression at `pt i (sec i)`. In the
ideal game it is a fresh uniform answer.

**Setting.** A program queries the compression oracles with an owner (`oSpec`), asks for
challenges (`hidSpec I`) and for public evaluations (`pubSpec I Sct`), the compression at
`pt i s`. Both handlers keep a mark for each index: challenged, or evaluated in public. A
challenge at a marked index and a public evaluation at a challenged index are answered with
`junkS`. So an index is challenged at most once, and no public evaluation is at the index of a
challenge. A public evaluation is not logged.

- `realS pt sec`, `idealS pt`: the two handlers. The ideal one does not mention `sec`.
- `HidQS pt sec`: the table of the compression function holds the point of a challenge that was
  asked.
- `dominatedS`, `prEvent_realS_le`: the ideal handler dominates the real one until `HidQS`.
- `CovS`, `prEvent_hidQS_le`: a cached point is logged or is a public evaluation at an index
  that is not challenged, so `HidQS` has at most the probability `ε` times the number of logged
  points of the shape.
- `prEvent_realS_le_ideal_add`: the two together, for secrets drawn independently of the
  program.
-/

open OracleSpec OracleComp ENNReal

namespace BonsaiProof.Compression

open BonsaiSpec BonsaiSpec.Scheme BonsaiSpec.Security BonsaiSpec.Security.Compression
  BonsaiProof.ROM

/-- The public evaluations: one for each index and message, with the answer of a BLAKE2s
compression. -/
abbrev pubSpec (I Sct : Type) : OracleSpec (I × Sct) := fun _ => Vector UInt32 8

/-- The compression oracles with an owner, the challenges and the public evaluations. -/
abbrev osSpec (I Sct : Type) := oSpec + (hidSpec I + pubSpec I Sct)

/-- The marks of the indices: `some true` for a challenged index, `some false` for an index of a
public evaluation. -/
abbrev Marks (I : Type) := I → Option Bool

/-- The answer to a refused query. -/
def junkS : Vector UInt32 8 := Vector.replicate 8 0

/-- The lazily sampled compression function at a point of BLAKE2s, without a log entry. -/
noncomputable def peekS (y : Input UInt32) (s : OCache) : ProbComp (Vector UInt32 8 × OCache) :=
  (fun z => (z.1, (⟨z.2, s.log⟩ : OCache))) <$>
    (compSpec.randomOracle (.blake2s y)).run s.cache

theorem peekS_of_some {y : Input UInt32} {s : OCache} {u : Vector UInt32 8}
    (h : s.cache (.blake2s y) = some u) : peekS y s = pure (u, s) := by
  rw [peekS, OracleSpec.randomOracle, QueryImpl.withCaching_run_some _ h]
  rfl

theorem peekS_of_none {y : Input UInt32} {s : OCache} (h : s.cache (.blake2s y) = none) :
    peekS y s = (fun u : Vector UInt32 8 =>
      (u, (⟨s.cache.cacheQuery (.blake2s y) u, s.log⟩ : OCache))) <$>
        ($ᵗ Vector UInt32 8 : ProbComp _) := by
  rw [peekS, OracleSpec.randomOracle, QueryImpl.withCaching_run_none _ h]
  exact Functor.map_map _ _ _

/-- A lookup leaves the state, or adds one point to the table and nothing to the log. -/
theorem peekS_cases {y : Input UInt32} {s : OCache} {z : Vector UInt32 8 × OCache}
    (hz : z ∈ support (peekS y s)) :
    z.2 = s ∨ (s.cache (.blake2s y) = none ∧ ∃ u : Vector UInt32 8,
      z.2 = ⟨s.cache.cacheQuery (.blake2s y) u, s.log⟩) := by
  cases hc : s.cache (.blake2s y) with
  | some v =>
    rw [peekS_of_some hc, support_pure, Set.mem_singleton_iff] at hz
    exact .inl (by rw [hz])
  | none =>
    rw [peekS_of_none hc, support_map] at hz
    obtain ⟨u, -, rfl⟩ := hz
    exact .inr ⟨rfl, u, rfl⟩

theorem cacheQueryC_ne_none {c : compSpec.QueryCache} {x x' : Security.Compression.Query}
    (u : compSpec.Range x) (h : c x' ≠ none) : (c.cacheQuery x u) x' ≠ none := by
  by_cases e : x' = x
  · subst e
    rw [QueryCache.cacheQuery_self]
    exact Option.some_ne_none _
  · rwa [QueryCache.cacheQuery_of_ne _ _ e]

theorem ne_none_of_cacheQueryC {c : compSpec.QueryCache} {x x' : Security.Compression.Query}
    {u : compSpec.Range x} (h : (c.cacheQuery x u) x' ≠ none) (e : x' ≠ x) : c x' ≠ none := by
  rwa [QueryCache.cacheQuery_of_ne _ _ e] at h

section Step

variable {I Sct : Type} [DecidableEq I] (pt : I → Sct → Input UInt32) (sec : I → Sct)

/-- **The real handler**: a challenge at an unmarked index `i` is the compression at
`pt i (sec i)`, and a public evaluation at an index that is not challenged is the compression at
its point. -/
noncomputable def realS : QueryImpl (osSpec I Sct) (StateT (OCache × Marks I) ProbComp) :=
  ⟨fun t => match t with
    | .inl t => StateT.mk fun st =>
        (fun z => (z.1, (z.2, st.2))) <$> (ownedRomImpl Bool compSpec t).run st.1
    | .inr (.inl i) => StateT.mk fun st =>
        if st.2 i = none then
          (fun z => (z.1, (z.2, Function.update st.2 i (some true)))) <$>
            peekS (pt i (sec i)) st.1
        else pure (junkS, st)
    | .inr (.inr q) => StateT.mk fun st =>
        if st.2 q.1 = some true then pure (junkS, st)
        else (fun z => (z.1, (z.2, Function.update st.2 q.1 (some false)))) <$>
          peekS (pt q.1 q.2) st.1⟩

/-- The state of the ideal handler: the lazily sampled compression function with its log, the
answers of the challenges, and the marks. -/
abbrev StepState (I : Type) := HidState I × Marks I

/-- **The ideal handler**: a challenge at an unmarked index is a fresh uniform answer. -/
noncomputable def idealS : QueryImpl (osSpec I Sct) (StateT (StepState I) ProbComp) :=
  ⟨fun t => match t with
    | .inl t => StateT.mk fun st =>
        (fun z => (z.1, ((z.2, st.1.2), st.2))) <$> (ownedRomImpl Bool compSpec t).run st.1.1
    | .inr (.inl i) => StateT.mk fun st =>
        if st.2 i = none then
          (fun u : Vector UInt32 8 =>
            (u, ((st.1.1, st.1.2.cacheQuery i u), Function.update st.2 i (some true)))) <$>
              ($ᵗ Vector UInt32 8 : ProbComp _)
        else pure (junkS, st)
    | .inr (.inr q) => StateT.mk fun st =>
        if st.2 q.1 = some true then pure (junkS, st)
        else (fun z => (z.1, ((z.2, st.1.2), Function.update st.2 q.1 (some false)))) <$>
          peekS (pt q.1 q.2) st.1.1⟩

/-- The state of the real handler for a state of the ideal one. -/
noncomputable def mergeS (st : StepState I) : OCache × Marks I := (merge pt sec st.1, st.2)

/-- A compression query was made at the point of a challenge that was asked. -/
def HidQS (st : StepState I) : Prop :=
  ∃ i, st.2 i = some true ∧ st.1.1.cache (.blake2s (pt i (sec i))) ≠ none

/-- An index with an answer of a challenge is marked as challenged. -/
def InvS (st : StepState I) : Prop := ∀ i, st.1.2 i ≠ none → st.2 i = some true

/-- A cached point is logged, or it is a public evaluation at an index that is not
challenged. -/
def CovS (st : StepState I) : Prop :=
  ∀ x, st.1.1.cache x ≠ none →
    (∃ o, (o, x) ∈ st.1.1.log) ∨ ∃ i s, x = .blake2s (pt i s) ∧ st.2 i = some false

variable {pt sec}

omit [DecidableEq I] in
theorem hidIdx_some {y : Input UInt32} {i : I} (h : hidIdx pt sec y = some i) :
    pt i (sec i) = y := by
  unfold hidIdx at h
  split_ifs at h with hex
  have := Classical.choose_spec hex
  rwa [Option.some.inj h] at this

omit [DecidableEq I] in
/-- The merged table at a point that is not the point of an answered challenge. -/
theorem mergeCache_eq_of_none (c : compSpec.QueryCache) (d : (hidSpec I).QueryCache)
    {x : Security.Compression.Query} (hx : ∀ i, x = .blake2s (pt i (sec i)) → d i = none) :
    mergeCache pt sec c d x = c x := by
  cases x with
  | blake2s y =>
    change (match hidIdx pt sec y with
      | some i' => (d i').orElse fun _ => c (.blake2s y)
      | none => c (.blake2s y) : Option (Vector UInt32 8)) = _
    cases hi : hidIdx pt sec y with
    | none => rfl
    | some i' =>
      have h := hx i' (by rw [hidIdx_some hi])
      simp only [h]
      rfl
  | blake2b y => rfl

omit [DecidableEq I] in
/-- A fresh answer of the compression function, outside the points of the answered
challenges. -/
theorem mergeCache_cacheQuery_of_none (c : compSpec.QueryCache) (d : (hidSpec I).QueryCache)
    {x : Security.Compression.Query} (hx : ∀ i, x = .blake2s (pt i (sec i)) → d i = none)
    (u : x.Out) :
    mergeCache pt sec (c.cacheQuery x u) d = (mergeCache pt sec c d).cacheQuery x u := by
  ext y : 1
  by_cases hy : y = x
  · subst hy
    rw [mergeCache_eq_of_none _ _ hx, QueryCache.cacheQuery_self, QueryCache.cacheQuery_self]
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

omit [DecidableEq I] in
/-- A fresh answer of a BLAKE2s compression, outside the points of the answered challenges. -/
theorem mergeCache_cacheQuery_blake2s (c : compSpec.QueryCache) (d : (hidSpec I).QueryCache)
    {y : Input UInt32}
    (hx : ∀ i, Security.Compression.Query.blake2s y = .blake2s (pt i (sec i)) → d i = none)
    (u : Vector UInt32 8) :
    mergeCache pt sec (c.cacheQuery (.blake2s y) u) d =
      (mergeCache pt sec c d).cacheQuery (.blake2s y) u :=
  mergeCache_cacheQuery_of_none c d hx u

/-! ## The steps of the two handlers -/

theorem realS_run_inl (t : oSpec.Domain) (st : OCache × Marks I) :
    (realS pt sec (.inl t)).run st =
      (fun z => (z.1, (z.2, st.2))) <$> (ownedRomImpl Bool compSpec t).run st.1 := rfl

theorem realS_run_hid (i : I) (st : OCache × Marks I) :
    (realS pt sec (.inr (.inl i))).run st =
      if st.2 i = none then
        (fun z => (z.1, (z.2, Function.update st.2 i (some true)))) <$>
          peekS (pt i (sec i)) st.1
      else pure (junkS, st) := rfl

theorem realS_run_pub (q : I × Sct) (st : OCache × Marks I) :
    (realS pt sec (.inr (.inr q))).run st =
      if st.2 q.1 = some true then pure (junkS, st)
      else (fun z => (z.1, (z.2, Function.update st.2 q.1 (some false)))) <$>
        peekS (pt q.1 q.2) st.1 := rfl

theorem idealS_run_inl (t : oSpec.Domain) (st : StepState I) :
    (idealS (Sct := Sct) pt (.inl t)).run st =
      (fun z => (z.1, ((z.2, st.1.2), st.2))) <$>
        (ownedRomImpl Bool compSpec t).run st.1.1 := rfl

theorem idealS_run_hid (i : I) (st : StepState I) :
    (idealS (Sct := Sct) pt (.inr (.inl i))).run st =
      if st.2 i = none then
        (fun u : Vector UInt32 8 =>
          (u, ((st.1.1, st.1.2.cacheQuery i u), Function.update st.2 i (some true)))) <$>
            ($ᵗ Vector UInt32 8 : ProbComp _)
      else pure (junkS, st) := rfl

theorem idealS_run_pub (q : I × Sct) (st : StepState I) :
    (idealS pt (.inr (.inr q))).run st =
      if st.2 q.1 = some true then pure (junkS, st)
      else (fun z => (z.1, ((z.2, st.1.2), Function.update st.2 q.1 (some false)))) <$>
        peekS (pt q.1 q.2) st.1.1 := rfl

/-! ## Domination -/

/-- **The ideal handler dominates the real one until a compression query at the point of a
challenge that was asked.** The points of different indices are different. -/
theorem dominatedS (hinj : ∀ i i' s s', pt i s = pt i' s' → i = i') :
    QueryImpl.DominatedUntilBad (idealS (I := I) pt) (realS pt sec) (mergeS pt sec)
      InvS (HidQS pt sec) := by
  have hinj' : ∀ i i', pt i (sec i) = pt i' (sec i') → i = i' := fun i i' h => hinj _ _ _ _ h
  refine QueryImpl.DominatedUntilBad.of_evalDistEq_or_bad fun t st hinv hb => ?_
  have hmain : ∀ i, st.2 i = some true →
      st.1.1.cache (.blake2s (pt i (sec i))) = none := fun i hi => by
    by_contra h
    exact hb ⟨i, hi, h⟩
  have hd : ∀ i, st.2 i ≠ some true → st.1.2 i = none := fun i hi => by
    by_contra h
    exact hi (hinv i h)
  rcases t with (n | ⟨o, x⟩) | i | ⟨i, s⟩
  · left
    rw [idealS_run_inl, ownedRomImpl_run_inl, realS_run_inl, ownedRomImpl_run_inl]
    simp only [Functor.map_map, mergeS]
    exact EvalDistEq.rfl
  · have hnh : ∀ u, st.1.1.cache x = some u →
        ∀ i, x = .blake2s (pt i (sec i)) → st.1.2 i = none := fun u hu i hi =>
      hd i fun hmk => by
        subst hi
        rw [hmain i hmk] at hu
        cases hu
    rw [idealS_run_inl, realS_run_inl]
    simp only [mergeS]
    cases hx : st.1.1.cache x with
    | some u =>
      left
      have hm : (merge pt sec st.1).cache x = some u := by
        rw [merge, mergeCache_eq_of_none _ _ (hnh u hx), hx]
      rw [ownedRomImpl_run_of_some o hx, ownedRomImpl_run_of_some o hm]
      simp only [map_pure]
      exact EvalDistEq.rfl
    | none =>
      by_cases hh : ∃ i, x = .blake2s (pt i (sec i)) ∧ st.2 i = some true
      · right
        intro z hz
        obtain ⟨i, rfl, hmk⟩ := hh
        rw [ownedRomImpl_run_of_none o hx, Functor.map_map, support_map] at hz
        obtain ⟨u, -, rfl⟩ := hz
        exact ⟨i, hmk, by simp [OwnedCache.record]⟩
      · left
        have hn : ∀ i, x = .blake2s (pt i (sec i)) → st.1.2 i = none := fun i hi =>
          hd i fun hmk => hh ⟨i, hi, hmk⟩
        have hm : (merge pt sec st.1).cache x = none := by
          rw [merge, mergeCache_eq_of_none _ _ hn, hx]
        rw [ownedRomImpl_run_of_none o hx, ownedRomImpl_run_of_none o hm]
        simp only [Functor.map_map, merge, OwnedCache.record,
          mergeCache_cacheQuery_of_none _ _ hn]
        exact EvalDistEq.rfl
  · rw [idealS_run_hid]
    rw [realS_run_hid]
    simp only [mergeS]
    by_cases hmk : st.2 i = none
    · have hdi : st.1.2 i = none := hd i (by rw [hmk]; simp)
      simp only [hmk, ↓reduceIte]
      cases hc : st.1.1.cache (.blake2s (pt i (sec i))) with
      | some v =>
        right
        intro z hz
        rw [support_map] at hz
        obtain ⟨u, -, rfl⟩ := hz
        exact ⟨i, by simp, by simp [hc]⟩
      | none =>
        left
        have hm : (merge pt sec st.1).cache (.blake2s (pt i (sec i))) = none := by
          rw [merge, mergeCache_hid hinj', hdi]
          exact hc
        rw [peekS_of_none hm]
        simp only [Functor.map_map, merge, mergeCache_cacheQuery_hid hinj']
        exact EvalDistEq.rfl
    · left
      simp only [hmk, ↓reduceIte, map_pure]
      exact EvalDistEq.rfl
  · rw [idealS_run_pub]
    rw [realS_run_pub]
    simp only [mergeS]
    left
    by_cases hmk : st.2 i = some true
    · simp only [hmk, ↓reduceIte, map_pure]
      exact EvalDistEq.rfl
    · have hn : ∀ i', Security.Compression.Query.blake2s (pt i s) = .blake2s (pt i' (sec i')) →
          st.1.2 i' = none := fun i' hi' => by
        have h := hinj _ _ _ _ (Security.Compression.Query.blake2s.inj hi')
        subst h
        exact hd i hmk
      have hmc : (merge pt sec st.1).cache (.blake2s (pt i s)) =
          st.1.1.cache (.blake2s (pt i s)) := mergeCache_eq_of_none _ _ hn
      simp only [hmk, ↓reduceIte]
      cases hc : st.1.1.cache (.blake2s (pt i s)) with
      | some v =>
        rw [peekS_of_some hc, peekS_of_some (hmc.trans hc)]
        simp only [map_pure]
        exact EvalDistEq.rfl
      | none =>
        rw [peekS_of_none hc, peekS_of_none (hmc.trans hc)]
        simp only [Functor.map_map, merge, mergeCache_cacheQuery_blake2s _ _ hn]
        exact EvalDistEq.rfl

/-! ## The invariants of the ideal run -/

/-- A step of the ideal handler leaves the table, or adds one point to it. A mark `some true`
stays, an answer of a challenge is at an index with that mark, and a point that the step adds
without a log entry is a public evaluation at an index that is then marked `some false`. -/
theorem idealS_step (t : (osSpec I Sct).Domain) (st : StepState I)
    {z : (osSpec I Sct).Range t × StepState I} (hz : z ∈ support ((idealS pt t).run st)) :
    (∀ i, st.2 i = some true → z.2.2 i = some true) ∧
    (∀ i, st.2 i = some false → z.2.2 i = some false) ∧
    (∀ i, z.2.1.2 i ≠ none → st.1.2 i ≠ none ∨ z.2.2 i = some true) ∧
    (∀ x, st.1.1.cache x ≠ none → z.2.1.1.cache x ≠ none) ∧
    (∀ e ∈ st.1.1.log, e ∈ z.2.1.1.log) ∧
    (∀ x, z.2.1.1.cache x ≠ none → st.1.1.cache x ≠ none ∨ (∃ o, (o, x) ∈ z.2.1.1.log) ∨
      ∃ i s, x = .blake2s (pt i s) ∧ z.2.2 i = some false) := by
  rcases t with t | i | ⟨i, s⟩
  · rw [idealS_run_inl, support_map] at hz
    obtain ⟨y, hy, rfl⟩ := hz
    rcases step_cases t st.1.1 hy with h | ⟨o, x, u, -, hx, h⟩
    · simp only [h]
      exact ⟨fun _ h => h, fun _ h => h, fun _ h => .inl h, fun _ h => h, fun _ h => h,
        fun _ h => .inl h⟩
    · simp only [h]
      refine ⟨fun _ h => h, fun _ h => h, fun _ h => .inl h, fun x' hx' => ?_,
        fun e he => List.mem_cons_of_mem _ he, fun x' hx' => ?_⟩
      · exact cacheQueryC_ne_none u hx'
      · by_cases e : x' = x
        · subst e
          exact .inr (.inl ⟨o, by simp [OwnedCache.record]⟩)
        · exact .inl (ne_none_of_cacheQueryC hx' e)
  · rw [idealS_run_hid] at hz
    by_cases hmk : st.2 i = none
    · simp only [hmk, ↓reduceIte, support_map] at hz
      obtain ⟨u, -, rfl⟩ := hz
      refine ⟨fun j hj => ?_, fun j hj => ?_, fun j hj => ?_, fun _ h => h, fun _ h => h,
        fun _ h => .inl h⟩
      · have hne : j ≠ i := fun e => by rw [e, hmk] at hj; cases hj
        simpa [Function.update_of_ne hne] using hj
      · have hne : j ≠ i := fun e => by rw [e, hmk] at hj; cases hj
        simpa [Function.update_of_ne hne] using hj
      · by_cases e : j = i
        · subst e
          exact .inr (by simp)
        · left
          change (st.1.2.cacheQuery i u) j ≠ none at hj
          rwa [QueryCache.cacheQuery_of_ne _ _ e] at hj
    · simp only [hmk, ↓reduceIte, support_pure, Set.mem_singleton_iff] at hz
      subst hz
      exact ⟨fun _ h => h, fun _ h => h, fun _ h => .inl h, fun _ h => h, fun _ h => h,
        fun _ h => .inl h⟩
  · rw [idealS_run_pub] at hz
    by_cases hmk : st.2 i = some true
    · simp only [hmk, ↓reduceIte, support_pure, Set.mem_singleton_iff] at hz
      subst hz
      exact ⟨fun _ h => h, fun _ h => h, fun _ h => .inl h, fun _ h => h, fun _ h => h,
        fun _ h => .inl h⟩
    · simp only [hmk, ↓reduceIte] at hz
      have hmarks : (∀ j, st.2 j = some true →
            Function.update st.2 i (some false) j = some true) ∧
          (∀ j, st.2 j = some false → Function.update st.2 i (some false) j = some false) := by
        refine ⟨fun j hj => ?_, fun j hj => ?_⟩
        · have hne : j ≠ i := fun e => hmk (e ▸ hj)
          simpa [Function.update_of_ne hne] using hj
        · by_cases e : j = i
          · subst e
            simp
          · simpa [Function.update_of_ne e] using hj
      rw [support_map] at hz
      obtain ⟨y, hy, rfl⟩ := hz
      rcases peekS_cases hy with h | ⟨-, u, h⟩
      · simp only [h]
        exact ⟨hmarks.1, hmarks.2, fun _ h => .inl h, fun _ h => h, fun _ h => h,
          fun _ h => .inl h⟩
      · simp only [h]
        refine ⟨hmarks.1, hmarks.2, fun _ h => .inl h, fun x' hx' => ?_, fun _ h => h,
          fun x' hx' => ?_⟩
        · exact cacheQueryC_ne_none (x := .blake2s (pt i s)) u hx'
        · by_cases e : x' = .blake2s (pt i s)
          · exact .inr (.inr ⟨i, s, e, by simp⟩)
          · exact .inl (ne_none_of_cacheQueryC hx' e)

/-- A step of the ideal handler leaves the log, or a compression query adds its point with its
owner. -/
theorem idealS_log_cases (t : (osSpec I Sct).Domain) (st : StepState I)
    {z : (osSpec I Sct).Range t × StepState I} (hz : z ∈ support ((idealS pt t).run st)) :
    z.2.1.1.log = st.1.1.log ∨
      ∃ o x, t = .inl (.inr (o, x)) ∧ z.2.1.1.log = (o, x) :: st.1.1.log := by
  rcases t with t | i | ⟨i, s⟩
  · rw [idealS_run_inl, support_map] at hz
    obtain ⟨y, hy, rfl⟩ := hz
    rcases step_cases t st.1.1 hy with h | ⟨o, x, u, rfl, -, h⟩
    · exact .inl (by simp only [h])
    · exact .inr ⟨o, x, rfl, by simp only [h]; rfl⟩
  · rw [idealS_run_hid] at hz
    left
    by_cases hmk : st.2 i = none
    · simp only [hmk, ↓reduceIte, support_map] at hz
      obtain ⟨u, -, rfl⟩ := hz
      rfl
    · simp only [hmk, ↓reduceIte, support_pure, Set.mem_singleton_iff] at hz
      rw [hz]
  · rw [idealS_run_pub] at hz
    left
    by_cases hmk : st.2 i = some true
    · simp only [hmk, ↓reduceIte, support_pure, Set.mem_singleton_iff] at hz
      rw [hz]
    · simp only [hmk, ↓reduceIte] at hz
      rw [support_map] at hz
      obtain ⟨y, hy, rfl⟩ := hz
      rcases peekS_cases hy with h | ⟨-, u, h⟩ <;> simp only [h]

theorem preservesInv_invS : QueryImpl.PreservesInv (idealS (I := I) (Sct := Sct) pt) InvS := by
  intro t st hinv z hz
  obtain ⟨h1, -, h3, -⟩ := idealS_step t st hz
  intro i hi
  rcases h3 i hi with h | h
  · exact h1 i (hinv i h)
  · exact h

theorem preservesInv_hidQS :
    QueryImpl.PreservesInv (idealS (I := I) pt) (HidQS pt sec) := by
  rintro t st ⟨i, hmk, hi⟩ z hz
  obtain ⟨h1, -, -, h4, -⟩ := idealS_step t st hz
  exact ⟨i, h1 i hmk, h4 _ hi⟩

theorem preservesInv_covS : QueryImpl.PreservesInv (idealS (I := I) (Sct := Sct) pt) (CovS pt) := by
  intro t st hcov z hz
  obtain ⟨-, h2, -, -, h5, h6⟩ := idealS_step t st hz
  intro x hx
  rcases h6 x hx with h | h | h
  · rcases hcov x h with ⟨o, ho⟩ | ⟨i, s, rfl, hi⟩
    · exact .inl ⟨o, h5 _ ho⟩
    · exact .inr ⟨i, s, rfl, h2 i hi⟩
  · exact .inl h
  · exact .inr h

/-- **Real against ideal.** An event of the output and the log with the real challenges is at
most the event with the ideal ones, plus the probability that the ideal run makes a compression
query at the point of a challenge that was asked. -/
theorem prEvent_realS_le (hinj : ∀ i i' s s', pt i s = pt i' s' → i = i') {α : Type}
    (oa : OracleComp (osSpec I Sct) α) (s : OCache)
    (P : α × List (Bool × Security.Compression.Query) → Prop) :
    Pr{let z ← (simulateQ (realS pt sec) oa).run (s, fun _ => none)}[P (z.1, z.2.1.log)] ≤
      Pr{let z ← (simulateQ (idealS (I := I) pt) oa).run ((s, ∅), fun _ => none)}[
        P (z.1, z.2.1.1.log)] +
      Pr{let z ← (simulateQ (idealS (I := I) pt) oa).run ((s, ∅), fun _ => none)}[
        HidQS pt sec z.2] := by
  have h := (dominatedS (sec := sec) hinj).prEvent_simulateQ_run_le_map_or_bad
    preservesInv_invS preservesInv_hidQS oa ((s, ∅), fun _ => none)
    (fun i hi => absurd rfl hi) (fun z => P (z.1, z.2.1.log))
  rw [show mergeS pt sec ((s, ∅), fun _ => none) = (s, fun _ => none) from by
    rw [mergeS, merge, mergeCache_empty]] at h
  exact h.trans (prEvent_or_le _ _ _)

/-- **Ideal against real**, the reverse direction: an event of the output and the log with the
ideal challenges is at most the event with the real ones, plus the probability that the ideal
run makes a compression query at the point of a challenge that was asked. -/
theorem prEvent_idealS_le (hinj : ∀ i i' s s', pt i s = pt i' s' → i = i') {α : Type}
    (oa : OracleComp (osSpec I Sct) α) (s : OCache)
    (P : α × List (Bool × Security.Compression.Query) → Prop) :
    Pr{let z ← (simulateQ (idealS (I := I) pt) oa).run ((s, ∅), fun _ => none)}[
        P (z.1, z.2.1.1.log)] ≤
      Pr{let z ← (simulateQ (realS pt sec) oa).run (s, fun _ => none)}[P (z.1, z.2.1.log)] +
      Pr{let z ← (simulateQ (idealS (I := I) pt) oa).run ((s, ∅), fun _ => none)}[
        HidQS pt sec z.2] := by
  have h := (dominatedS (sec := sec) hinj).prEvent_simulateQ_run_map_and_not_bad_le
    preservesInv_invS preservesInv_hidQS oa ((s, ∅), fun _ => none)
    (fun i hi => absurd rfl hi) (fun z => P (z.1, z.2.1.log))
  rw [show mergeS pt sec ((s, ∅), fun _ => none) = (s, fun _ => none) from by
    rw [mergeS, merge, mergeCache_empty]] at h
  refine (prEvent_mono _ _ (fun z => (P (z.1, z.2.1.1.log) ∧ ¬ HidQS pt sec z.2) ∨
    HidQS pt sec z.2) fun z hz => ?_).trans ((prEvent_or_le _ _ _).trans (add_le_add h le_rfl))
  by_cases hb : HidQS pt sec z.2
  · exact .inr hb
  · exact .inl ⟨hz, hb⟩

/-- In the ideal run from a state whose cached points are logged, a cached point is logged or
is a public evaluation at an index that is not challenged. -/
theorem covS_of_mem_support_ideal {α : Type} (oa : OracleComp (osSpec I Sct) α) {s : OCache}
    (hs : s.Covered) {z : α × StepState I}
    (hz : z ∈ support ((simulateQ (idealS (I := I) pt) oa).run ((s, ∅), fun _ => none))) :
    CovS pt z.2 :=
  OracleComp.simulateQ_run_preservesInv (idealS (I := I) pt) (CovS pt) preservesInv_covS oa _
    (fun x hx => .inl (hs x (Option.isSome_iff_ne_none.mpr hx))) z hz

end Step

/-! ## Secrets that the ideal run does not use -/

section Secret

variable {I Sct : Type} [DecidableEq I] {pt : I → Sct → Input UInt32}

omit [DecidableEq I] in
/-- For secrets drawn so that a compression query is the point of a challenge with probability
at most `ε`, the table holds the point of a challenge that was asked with probability at most
`ε` times the number of its logged points of the shape of these points. -/
theorem prEvent_hidQS_le {ms : ProbComp (I → Sct)} {ε : ℝ≥0∞}
    (shape : Security.Compression.Query → Bool)
    (hinj : ∀ i i' s s', pt i s = pt i' s' → i = i')
    (hε : ∀ x : Security.Compression.Query,
      Pr{let sec ← ms}[∃ i, x = .blake2s (pt i (sec i))] ≤ ε)
    (hshape : ∀ i s, shape (.blake2s (pt i s)) = true) (st : StepState I) (hc : CovS pt st) :
    Pr{let sec ← ms}[HidQS pt sec st] ≤ ε * (st.1.1.log.countP fun e => shape e.2 : ℕ) := by
  have h := prEvent_exists_mem_list_le ms (st.1.1.log.filter fun e => shape e.2)
    (fun e sec => ∃ i, e.2 = .blake2s (pt i (sec i))) (ε := ε) fun e _ => hε e.2
  rw [← List.countP_eq_length_filter, mul_comm] at h
  refine (prEvent_mono _ _ _ fun sec hq => ?_).trans h
  obtain ⟨i, hmk, hi⟩ := hq
  rcases hc _ hi with ⟨o, ho⟩ | ⟨i', s', he, hmk'⟩
  · exact ⟨(o, _), List.mem_filter.mpr ⟨ho, hshape i _⟩, i, rfl⟩
  · have h := hinj _ _ _ _ (Security.Compression.Query.blake2s.inj he)
    subst h
    rw [hmk] at hmk'
    cases hmk'

/-- **The bound for challenges with hidden inputs.** Draw the secrets independently of the
program, so that a compression query is the point of a challenge with probability at most `ε`.
An event of the output and the log with the real challenges is at most the event with the ideal
ones, plus `ε` times the expected number of logged points of the shape of the challenges in the
ideal run. -/
theorem prEvent_realS_le_ideal_add {ms : ProbComp (I → Sct)} {ε : ℝ≥0∞}
    (shape : Security.Compression.Query → Bool)
    (hinj : ∀ i i' s s', pt i s = pt i' s' → i = i')
    (hε : ∀ x : Security.Compression.Query,
      Pr{let sec ← ms}[∃ i, x = .blake2s (pt i (sec i))] ≤ ε)
    (hshape : ∀ i s, shape (.blake2s (pt i s)) = true) {α : Type}
    (oa : OracleComp (osSpec I Sct) α) (s : OCache) (hs : s.Covered)
    (P : α × List (Bool × Security.Compression.Query) → Prop) :
    Pr{let sec ← ms; let z ← (simulateQ (realS pt sec) oa).run (s, fun _ => none)}[
        P (z.1, z.2.1.log)] ≤
      Pr{let z ← (simulateQ (idealS (I := I) pt) oa).run ((s, ∅), fun _ => none)}[
        P (z.1, z.2.1.1.log)] +
      ε * ∑' z, Pr{let u ← (simulateQ (idealS (I := I) pt) oa).run ((s, ∅), fun _ => none)}[
        u = z] * (z.2.1.1.log.countP fun e => shape e.2 : ℕ) := by
  set X := (simulateQ (idealS (I := I) pt) oa).run ((s, ∅), fun _ => none) with hX
  have hA := prEvent_bind_le_add_of_forall_le' ms
    (fun sec => (simulateQ (realS pt sec) oa).run (s, fun _ => none)) (fun _ => X) (fun _ => X)
    (fun _ z => P (z.1, z.2.1.log)) (fun _ z => P (z.1, z.2.1.1.log))
    (fun sec z => HidQS pt sec z.2)
    fun sec => prEvent_realS_le hinj oa s P
  refine hA.trans (add_le_add ?_ ?_)
  · exact prEvent_bind_le_of_forall_le' ms (fun _ => X) (fun _ z => P (z.1, z.2.1.1.log))
      fun _ => le_rfl
  · have hswap := prEvent_bind_bind_swap ms X fun sec z => pure (HidQS pt sec z.2)
    have e := prEvent_bind_eq_tsum X (fun z => (fun sec => (z, sec)) <$> ms)
      fun y => HidQS pt y.2 y.1.2
    simp only [prEvent_norm] at hswap e ⊢
    rw [hswap, e, ← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun z => ?_
    rw [mul_left_comm]
    by_cases hz : z ∈ support X
    · refine mul_le_mul_right ?_ _
      have h := prEvent_hidQS_le shape hinj hε hshape z.2 (covS_of_mem_support_ideal oa hs hz)
      simpa only [prEvent_norm] using h
    · simp [prEvent_eq_zero_of_not_mem_support _ hz]

/-- **The reverse bound for challenges with hidden inputs.** An event of the output and the
log with the ideal challenges is at most the event with the real ones, plus `ε` times the
expected number of logged points of the shape of the challenges in the ideal run. -/
theorem prEvent_idealS_le_real_add {ms : ProbComp (I → Sct)} {ε : ℝ≥0∞}
    (shape : Security.Compression.Query → Bool)
    (hinj : ∀ i i' s s', pt i s = pt i' s' → i = i')
    (hε : ∀ x : Security.Compression.Query,
      Pr{let sec ← ms}[∃ i, x = .blake2s (pt i (sec i))] ≤ ε)
    (hshape : ∀ i s, shape (.blake2s (pt i s)) = true) {α : Type}
    (oa : OracleComp (osSpec I Sct) α) (s : OCache) (hs : s.Covered)
    (P : α × List (Bool × Security.Compression.Query) → Prop) :
    Pr{let z ← (simulateQ (idealS (I := I) pt) oa).run ((s, ∅), fun _ => none)}[
        P (z.1, z.2.1.1.log)] ≤
      Pr{let sec ← ms; let z ← (simulateQ (realS pt sec) oa).run (s, fun _ => none)}[
        P (z.1, z.2.1.log)] +
      ε * ∑' z, Pr{let u ← (simulateQ (idealS (I := I) pt) oa).run ((s, ∅), fun _ => none)}[
        u = z] * (z.2.1.1.log.countP fun e => shape e.2 : ℕ) := by
  set X := (simulateQ (idealS (I := I) pt) oa).run ((s, ∅), fun _ => none) with hX
  have hL : Pr{let z ← X}[P (z.1, z.2.1.1.log)] =
      Pr{let sec ← ms; let z ← X}[P (z.1, z.2.1.1.log)] := by
    have e := (OracleComp.EvalDistEq.bind_const ms X).prEvent_eq fun z => P (z.1, z.2.1.1.log)
    simpa only [prEvent_norm] using e.symm
  rw [hL]
  have hA := prEvent_bind_le_add_of_forall_le' ms (fun _ => X)
    (fun sec => (simulateQ (realS pt sec) oa).run (s, fun _ => none)) (fun _ => X)
    (fun _ z => P (z.1, z.2.1.1.log)) (fun _ z => P (z.1, z.2.1.log))
    (fun sec z => HidQS pt sec z.2)
    fun sec => prEvent_idealS_le hinj oa s P
  refine hA.trans (add_le_add le_rfl ?_)
  have hswap := prEvent_bind_bind_swap ms X fun sec z => pure (HidQS pt sec z.2)
  have e := prEvent_bind_eq_tsum X (fun z => (fun sec => (z, sec)) <$> ms)
    fun y => HidQS pt y.2 y.1.2
  simp only [prEvent_norm] at hswap e ⊢
  rw [hswap, e, ← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun z => ?_
  rw [mul_left_comm]
  by_cases hz : z ∈ support X
  · refine mul_le_mul_right ?_ _
    have h := prEvent_hidQS_le shape hinj hε hshape z.2 (covS_of_mem_support_ideal oa hs hz)
    simpa only [prEvent_norm] using h
  · simp [prEvent_eq_zero_of_not_mem_support _ hz]

end Secret

end BonsaiProof.Compression
