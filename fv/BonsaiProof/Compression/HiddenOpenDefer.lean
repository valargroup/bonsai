import BonsaiProof.Compression.HiddenOpen
import BonsaiProof.ROM.Stopped
import VCVio.EvalDist.Monad.UniformTable

/-!
# Hidden inputs that the program may open: secrets sampled at the first opening

The ideal handler `idealO pt sec` of `HiddenOpen.lean` reads the secret of an index only when the
program opens it. Averaged over a uniform table of secrets, it is the handler `deferO pt` that
samples the secret of an index at its first opening, followed by the sampling of the other
secrets after the run (`fillO`). In the deferred run the bad event `BadO` has two parts, and each
is paid by the logged points of the shape of the hidden inputs:

- the flag, set by an opening whose freshly sampled secret has its point in the table: a
  potential (`Credit`) of `ε` times the logged points of opened indices pays for it, since the
  point of the opened index is logged unless the table was programmed there, and only an opened
  index is programmed;
- a challenged index that is not opened whose point is in the table at the end: its secret is a
  cell of the uniform table drawn after the run, so a union over the logged points of such
  indices bounds it.

Each logged point is charged once, at the opening of its index or at the end.

**Statements.**

- `intertwines_fillO`, `prEvent_idealO_eq_deferO`: averaged over a uniform table of secrets, the
  ideal run is the deferred run followed by `fillO` (`idealE` carries the table in its state,
  `run_idealE`).
- `evalDistEq_log_idealO_deferO`, `tsum_idealO_eq_deferO`: the log is the same in both runs.
- `DInvO`, `preservesInv_dInvO`, `credit_flagO`, `prEvent_fill_le`, `prEvent_badO_defer_le`:
  `BadO` after the deferred run and `fillO` has probability at most `ε` times the expected number
  of logged points of the shape.
- `prEvent_realO_le_idealO_add`: an event of the real run, with the secrets of a uniform table,
  is at most the event of the ideal run without `BadO`, plus `ε` times the expected number of
  logged points of the shape in the ideal run. `prEvent_idealO_le_realO_add`: the reverse
  direction.
-/

open OracleSpec OracleComp ENNReal

namespace BonsaiProof.Compression

open BonsaiSpec BonsaiSpec.Scheme BonsaiSpec.Security BonsaiSpec.Security.Compression
  BonsaiProof.ROM

/-- The secrets of the indices, sampled lazily. -/
abbrev secSpec (I Sct : Type) := I →ₒ Sct

/-- The state of the deferred handler: the state of the ideal one, and the secrets sampled so
far. -/
abbrev DOState (I Sct : Type) := OState I × (secSpec I Sct).QueryCache

section Defer

variable {I Sct : Type} [DecidableEq I] [SampleableType Sct] (pt : I → Sct → Input UInt32)

omit [SampleableType Sct] in
/-- The opening reads the secret of its index only. -/
theorem openStep_congr {sec sec' : I → Sct} {i : I} (h : sec i = sec' i) (st : OState I) :
    openStep pt sec i st = openStep pt sec' i st := by
  unfold openStep
  rw [h]

/-- **The deferred handler**: the ideal handler, with the secret of an index sampled at its first
opening. -/
noncomputable def deferO : QueryImpl (ooSpec I Sct) (StateT (DOState I Sct) ProbComp) :=
  ⟨fun t => match t with
    | .inl t => StateT.mk fun st =>
        (fun z => (z.1, (((z.2, st.1.1.2), st.1.2), st.2))) <$>
          (ownedRomImpl Bool compSpec t).run st.1.1.1
    | .inr (.inl i) => StateT.mk fun st =>
        if st.1.2.1 i = none then
          (fun u : Vector UInt32 8 =>
            (u, (((st.1.1.1, st.1.1.2.cacheQuery i u), Function.update st.1.2.1 i (some false),
              st.1.2.2), st.2))) <$> ($ᵗ Vector UInt32 8 : ProbComp _)
        else pure (junkS, st)
    | .inr (.inr i) => StateT.mk fun st =>
        if st.1.2.1 i = none then pure (none, st)
        else (fun z : Sct × (secSpec I Sct).QueryCache =>
          (some z.1, (if st.1.2.1 i = some false then openStep pt (fun _ => z.1) i st.1 else st.1,
            z.2))) <$> ((secSpec I Sct).randomOracle i).run st.2⟩

theorem deferO_run_inl (t : oSpec.Domain) (st : DOState I Sct) :
    (deferO pt (.inl t)).run st =
      (fun z => (z.1, (((z.2, st.1.1.2), st.1.2), st.2))) <$>
        (ownedRomImpl Bool compSpec t).run st.1.1.1 := rfl

theorem deferO_run_hid (i : I) (st : DOState I Sct) :
    (deferO pt (.inr (.inl i))).run st =
      if st.1.2.1 i = none then
        (fun u : Vector UInt32 8 =>
          (u, (((st.1.1.1, st.1.1.2.cacheQuery i u), Function.update st.1.2.1 i (some false),
            st.1.2.2), st.2))) <$> ($ᵗ Vector UInt32 8 : ProbComp _)
      else pure (junkS, st) := rfl

theorem deferO_run_open (i : I) (st : DOState I Sct) :
    (deferO pt (.inr (.inr i))).run st =
      if st.1.2.1 i = none then pure (none, st)
      else (fun z : Sct × (secSpec I Sct).QueryCache =>
        (some z.1, (if st.1.2.1 i = some false then openStep pt (fun _ => z.1) i st.1 else st.1,
          z.2))) <$> ((secSpec I Sct).randomOracle i).run st.2 := rfl

/-- **The ideal handler with the table of secrets in its state.** -/
noncomputable def idealE : QueryImpl (ooSpec I Sct) (StateT (OState I × (I → Sct)) ProbComp) :=
  ⟨fun t => StateT.mk fun st => (fun z => (z.1, (z.2, st.2))) <$> (idealO pt st.2 t).run st.1⟩

omit [SampleableType Sct] in
theorem idealE_run (t : (ooSpec I Sct).Domain) (st : OState I × (I → Sct)) :
    (idealE pt t).run st = (fun z => (z.1, (z.2, st.2))) <$> (idealO pt st.2 t).run st.1 := rfl

omit [SampleableType Sct] in
/-- The run of `idealE` is the run of `idealO` with the table of its state. -/
theorem run_idealE {α : Type} (oa : OracleComp (ooSpec I Sct) α) (st : OState I)
    (sec : I → Sct) :
    (simulateQ (idealE pt) oa).run (st, sec) =
      (fun z => (z.1, (z.2, sec))) <$> (simulateQ (idealO pt sec) oa).run st := by
  induction oa using OracleComp.inductionOn generalizing st with
  | pure a => simp
  | query_bind t k ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, idealE_run, bind_map_left,
      map_bind]
    exact bind_congr fun z => ih z.1 z.2

omit [DecidableEq I] [SampleableType Sct] in
/-- The table that answers from the sampled secrets where they have an entry, and from `g`
elsewhere. -/
def tabExt (c : (secSpec I Sct).QueryCache) (g : I → Sct) : I → Sct := fun i => (c i).getD (g i)

omit [SampleableType Sct] in
theorem tabExt_cacheQuery (c : (secSpec I Sct).QueryCache) (g : I → Sct) {i : I} (hc : c i = none)
    (u : Sct) : tabExt (c.cacheQuery i u) g = tabExt c (Function.update g i u) := by
  funext j
  by_cases e : j = i
  · subst e
    simp [tabExt, hc]
  · simp [tabExt, QueryCache.cacheQuery_of_ne _ _ e, Function.update_of_ne e]

/-- The table of secrets: the sampled secrets over a uniform table. -/
noncomputable def fillO [Fintype I] [SampleableType (I → Sct)] (st : DOState I Sct) :
    ProbComp (OState I × (I → Sct)) :=
  (fun g => (st.1, tabExt st.2 g)) <$> ($ᵗ (I → Sct) : ProbComp _)

variable [Fintype I] [SampleableType (I → Sct)]

/-- **The sampling of the other secrets intertwines the deferred handler with the ideal one.** -/
theorem intertwines_fillO : QueryImpl.Intertwines fillO (deferO pt) (idealE (Sct := Sct) pt) := by
  intro t st γ _ f
  obtain ⟨st, c⟩ := st
  rcases t with t | i | i
  · simp only [deferO_run_inl, idealE_run, idealO_run_inl, fillO, bind_map_left]
    exact OracleComp.evalDist_bind_bind_swap _ _ _
  · rw [deferO_run_hid]
    simp only [fillO, idealE_run, idealO_run_hid, bind_map_left]
    split_ifs with hm
    · simp only [bind_map_left]
      exact OracleComp.evalDist_bind_bind_swap _ _ _
    · simp only [pure_bind]
  · rw [deferO_run_open]
    simp only [fillO, idealE_run, idealO_run_open, bind_map_left]
    by_cases hm : st.2.1 i = none
    · simp [hm]
    · simp only [hm, ↓reduceIte]
      let : MeasurableSpace Sct := ⊤
      have hR : 𝒟[($ᵗ Sct : ProbComp Sct)] = ProbabilityTheory.uniformOn Set.univ :=
        SampleableType.evalDist_uniformSample
      have hT : 𝒟[($ᵗ (I → Sct) : ProbComp (I → Sct))] = ProbabilityTheory.uniformOn Set.univ :=
        SampleableType.evalDist_uniformSample
      cases hc : c i with
      | some v =>
        rw [OracleSpec.randomOracle, QueryImpl.withCaching_run_some _ hc]
        simp only [pure_bind, map_pure]
        refine evalDist_bind_congr_of_support _ _ _ fun g _ => ?_
        have hv : tabExt c g i = v := by simp [tabExt, hc]
        split_ifs with h1 h2
        · simp only [pure_bind, hv, openStep_congr pt (sec := tabExt c g)
            (sec' := fun _ => v) hv]
        · simp only [pure_bind, hv]
        · exact absurd (by cases hb : st.2.1 i with
            | none => exact absurd hb hm
            | some b => cases b <;> simp_all) h2
      | none =>
        rw [OracleSpec.randomOracle, QueryImpl.withCaching_run_none _ hc]
        simp only [bind_map_left, tabExt_cacheQuery c _ hc]
        have e : ∀ g : I → Sct, tabExt c g i = g i := fun g => by simp [tabExt, hc]
        have h1 := evalDist_bind_cell_extract ($ᵗ Sct : ProbComp Sct) ($ᵗ (I → Sct)) hR hT i
          fun g x => f (some x)
            (if st.2.1 i = some false then openStep pt (fun _ => x) i st else st, tabExt c g)
        refine h1.symm.trans ?_
        congr 1
        refine bind_congr fun g => ?_
        rw [e g]
        split_ifs with h2 h3
        · rw [pure_bind, openStep_congr pt (sec := tabExt c g) (sec' := fun _ => g i) (e g)]
        · rw [pure_bind]
        · exact absurd (by cases hb : st.2.1 i with
            | none => exact absurd hb hm
            | some b => cases b <;> simp_all) h3

omit [DecidableEq I] [SampleableType Sct] [Fintype I] [SampleableType (I → Sct)] in
theorem tabExt_empty (g : I → Sct) : tabExt (∅ : (secSpec I Sct).QueryCache) g = g := by
  funext i
  simp [tabExt]

/-- **The ideal run, averaged over a uniform table of secrets, is the deferred run followed by
the sampling of the other secrets.** -/
theorem prEvent_idealO_eq_deferO {α : Type} (oa : OracleComp (ooSpec I Sct) α) (st : OState I)
    (Q : α × OState I × (I → Sct) → Prop) :
    Pr{let sec ← ($ᵗ (I → Sct) : ProbComp _); let z ← (simulateQ (idealO pt sec) oa).run st}[
        Q (z.1, z.2, sec)] =
      Pr{let z ← (simulateQ (deferO pt) oa).run (st, ∅); let y ← fillO z.2}[Q (z.1, y)] := by
  classical
  have h := (intertwines_fillO pt).evalDist_simulateQ_run oa ((st, ∅) : DOState I Sct)
    (γ := Bool) fun a s' => (pure (decide (Q (a, s'))) : ProbComp Bool)
  simp only [fillO, bind_map_left, run_idealE, tabExt_empty] at h
  have aux : Pr{let y ← ($ᵗ (I → Sct) : ProbComp _) >>= fun sec =>
        (fun z => (z.1, z.2, sec)) <$> (simulateQ (idealO pt sec) oa).run st}[Q y] =
      Pr{let y ← (simulateQ (deferO pt) oa).run (st, ∅) >>= fun z =>
        (fun y => (z.1, y)) <$> fillO z.2}[Q y] := by
    rw [prEvent_eq_evalDist_decide, prEvent_eq_evalDist_decide]
    simp only [bind_assoc, bind_map_left, fillO]
    exact congrFun (congrArg DFunLike.coe h.symm) {true}
  simpa only [prEvent_norm] using aux

/-- A cell of a uniform table of secrets is a uniform secret. -/
theorem evalDistEq_table_apply (i : I) :
    ((fun g : I → Sct => g i) <$> ($ᵗ (I → Sct) : ProbComp _)) =ᵈ ($ᵗ Sct : ProbComp Sct) := by
  let : MeasurableSpace Sct := ⊤
  have hR : 𝒟[($ᵗ Sct : ProbComp Sct)] = ProbabilityTheory.uniformOn Set.univ :=
    SampleableType.evalDist_uniformSample
  have hT : 𝒟[($ᵗ (I → Sct) : ProbComp (I → Sct))] = ProbabilityTheory.uniformOn Set.univ :=
    SampleableType.evalDist_uniformSample
  refine EvalDistEq.of_evalDist_eq ?_
  have h := evalDist_bind_cell_extract ($ᵗ Sct : ProbComp Sct) ($ᵗ (I → Sct)) hR hT i
    fun _ x => (pure x : ProbComp Sct)
  rw [map_eq_bind_pure_comp]
  refine h.trans ?_
  rw [(EvalDistEq.bind_right ($ᵗ Sct : ProbComp Sct) fun u =>
    OracleComp.EvalDistEq.bind_const ($ᵗ (I → Sct)) (pure u : ProbComp Sct)).evalDist_eq, bind_pure]

end Defer

/-! ## The bound of the bad event in the deferred run -/

section Bound

variable {I Sct : Type} [DecidableEq I] [SampleableType Sct] {pt : I → Sct → Input UInt32}

variable (pt) in
/-- The index of a point of the shape of the hidden inputs. -/
noncomputable def ptIdx (x : Security.Compression.Query) : Option I :=
  open Classical in
  if h : ∃ i s, x = .blake2s (pt i s) then some h.choose else none

omit [DecidableEq I] [SampleableType Sct] in
theorem ptIdx_some {x : Security.Compression.Query} {i : I} (h : ptIdx pt x = some i) :
    ∃ s, x = .blake2s (pt i s) := by
  unfold ptIdx at h
  split_ifs at h with hex
  rw [← Option.some.inj h]
  exact hex.choose_spec

omit [DecidableEq I] [SampleableType Sct] in
theorem ptIdx_pt (hinj : ∀ i i' s s', pt i s = pt i' s' → i = i') (i : I) (s : Sct) :
    ptIdx pt (.blake2s (pt i s)) = some i := by
  cases h : ptIdx pt (.blake2s (pt i s)) with
  | none =>
    unfold ptIdx at h
    split_ifs at h with hex
    exact absurd ⟨i, s, rfl⟩ hex
  | some j =>
    obtain ⟨s', hs'⟩ := ptIdx_some h
    rw [hinj _ _ _ _ (Security.Compression.Query.blake2s.inj hs')]

variable (pt) in
/-- A point of the shape of the hidden inputs whose index has the mark `b`. -/
noncomputable def markAt (m : OMarks I) (b : Option Bool) (x : Security.Compression.Query) :
    Bool :=
  match ptIdx pt x with
  | some i => decide (m i = b)
  | none => false

variable (pt) in
/-- The invariant of the deferred run: the secrets are sampled at the opened indices only, and a
cached point is logged or is the point of an opened index. -/
def DInvO (st : DOState I Sct) : Prop :=
  (∀ i, st.1.2.1 i ≠ some true → st.2 i = none) ∧
    ∀ x, st.1.1.1.cache x ≠ none →
      (∃ o, (o, x) ∈ st.1.1.1.log) ∨ ∃ i s, x = .blake2s (pt i s) ∧ st.1.2.1 i = some true

/-- A query of the lazily sampled secrets returns a cached secret, or samples one at an index
without a secret. -/
theorem randomOracle_support' {i : I} {c : (secSpec I Sct).QueryCache}
    {y : Sct × (secSpec I Sct).QueryCache}
    (hy : y ∈ support (((secSpec I Sct).randomOracle i).run c)) :
    (y = (y.1, c) ∧ c i = some y.1) ∨ (c i = none ∧ y = (y.1, c.cacheQuery i y.1)) := by
  cases hd : c i with
  | some v =>
    rw [OracleSpec.randomOracle, QueryImpl.withCaching_run_some _ hd, support_pure,
      Set.mem_singleton_iff] at hy
    subst hy
    exact .inl ⟨rfl, rfl⟩
  | none =>
    rw [OracleSpec.randomOracle, QueryImpl.withCaching_run_none _ hd, support_map] at hy
    obtain ⟨u, -, rfl⟩ := hy
    exact .inr ⟨rfl, rfl⟩

/-- One step of the deferred handler extends the log, keeps the opened indices, and sets the flag
only at the opening of a challenged index that is not opened. -/
theorem deferO_step (t : (ooSpec I Sct).Domain) (st : DOState I Sct)
    {z : (ooSpec I Sct).Range t × DOState I Sct} (hz : z ∈ support ((deferO pt t).run st)) :
    st.1.1.1.log.Sublist z.2.1.1.1.log ∧ (∀ i, st.1.2.1 i = some true → z.2.1.2.1 i = some true) ∧
      (z.2.1.2.2 = true → st.1.2.2 = true ∨ ∃ i, t = .inr (.inr i) ∧ st.1.2.1 i = some false) := by
  rcases t with t | i | i
  · rw [deferO_run_inl, support_map] at hz
    obtain ⟨y, hy, rfl⟩ := hz
    refine ⟨?_, fun _ h => h, .inl⟩
    change st.1.1.1.log.Sublist y.2.log
    rcases step_cases t st.1.1.1 hy with e | ⟨o, x, u, -, -, e⟩
    · rw [e]
    · rw [e]
      exact List.sublist_cons_self _ _
  · rw [deferO_run_hid] at hz
    split_ifs at hz with hm
    · rw [support_map] at hz
      obtain ⟨u, -, rfl⟩ := hz
      refine ⟨List.Sublist.refl _, fun j hj => ?_, .inl⟩
      have e : j ≠ i := fun e => by subst e; rw [hm] at hj; cases hj
      change Function.update st.1.2.1 i (some false) j = some true
      rw [Function.update_of_ne e]
      exact hj
    · rw [support_pure, Set.mem_singleton_iff] at hz
      subst hz
      exact ⟨List.Sublist.refl _, fun _ h => h, .inl⟩
  · rw [deferO_run_open] at hz
    by_cases hm : st.1.2.1 i = none
    · simp only [hm, ↓reduceIte, support_pure, Set.mem_singleton_iff] at hz
      subst hz
      exact ⟨List.Sublist.refl _, fun _ h => h, .inl⟩
    · simp only [hm, ↓reduceIte, support_map] at hz
      obtain ⟨u, -, rfl⟩ := hz
      by_cases hf : st.1.2.1 i = some false
      · simp only [hf, ↓reduceIte]
        unfold openStep
        split_ifs
        · refine ⟨List.Sublist.refl _, fun j hj => ?_, .inl⟩
          by_cases e : j = i
          · subst e
            simp
          · change Function.update st.1.2.1 i (some true) j = some true
            rw [Function.update_of_ne e]
            exact hj
        · refine ⟨List.Sublist.refl _, fun j hj => ?_, fun _ => .inr ⟨i, rfl, hf⟩⟩
          by_cases e : j = i
          · subst e
            simp
          · change Function.update st.1.2.1 i (some true) j = some true
            rw [Function.update_of_ne e]
            exact hj
      · simp only [hf, ↓reduceIte]
        exact ⟨List.Sublist.refl _, fun _ h => h, .inl⟩

theorem preservesInv_dInvO : QueryImpl.PreservesInv (deferO pt) (DInvO (Sct := Sct) pt) := by
  rintro t st ⟨h1, h2⟩ z hz
  rcases t with t | i | i
  · rw [deferO_run_inl, support_map] at hz
    obtain ⟨y, hy, rfl⟩ := hz
    refine ⟨h1, fun x hx => ?_⟩
    change y.2.cache x ≠ none at hx
    change (∃ o, (o, x) ∈ y.2.log) ∨ ∃ i s, x = .blake2s (pt i s) ∧ st.1.2.1 i = some true
    rcases step_cases t st.1.1.1 hy with e | ⟨o, x', u, -, -, e⟩
    · rw [e] at hx ⊢
      exact h2 x hx
    · rw [e] at hx ⊢
      by_cases hxe : x = x'
      · subst hxe
        exact .inl ⟨o, List.mem_cons_self⟩
      · rcases h2 x (ne_none_of_cacheQueryC hx hxe) with ⟨o', ho'⟩ | h
        · exact .inl ⟨o', List.mem_cons_of_mem _ ho'⟩
        · exact .inr h
  · rw [deferO_run_hid] at hz
    by_cases hm : st.1.2.1 i = none
    · simp only [hm, ↓reduceIte, support_map] at hz
      obtain ⟨u, -, rfl⟩ := hz
      refine ⟨fun j hj => ?_, fun x hx => ?_⟩
      · by_cases e : j = i
        · subst e
          exact h1 j (by rw [hm]; simp)
        · change Function.update st.1.2.1 i (some false) j ≠ some true at hj
          rw [Function.update_of_ne e] at hj
          exact h1 j hj
      · rcases h2 x hx with h | ⟨j, s, hx, hj⟩
        · exact .inl h
        · have e : j ≠ i := fun e => by subst e; rw [hm] at hj; cases hj
          refine .inr ⟨j, s, hx, ?_⟩
          change Function.update st.1.2.1 i (some false) j = some true
          rw [Function.update_of_ne e]
          exact hj
    · simp only [hm, ↓reduceIte, support_pure, Set.mem_singleton_iff] at hz
      subst hz
      exact ⟨h1, h2⟩
  · rw [deferO_run_open] at hz
    by_cases hm : st.1.2.1 i = none
    · simp only [hm, ↓reduceIte, support_pure, Set.mem_singleton_iff] at hz
      subst hz
      exact ⟨h1, h2⟩
    · simp only [hm, ↓reduceIte, support_map] at hz
      obtain ⟨u, hu, rfl⟩ := hz
      have hc : ∀ j, j ≠ i → u.2 j = st.2 j := fun j e => by
        rcases randomOracle_support' hu with ⟨e', -⟩ | ⟨-, e'⟩ <;> rw [e']
        exact QueryCache.cacheQuery_of_ne _ _ e
      by_cases hf : st.1.2.1 i = some false
      · simp only [hf, ↓reduceIte]
        unfold openStep
        split_ifs with hp
        · refine ⟨fun j hj => ?_, fun x hx => ?_⟩
          · have e : j ≠ i := fun e => by subst e; simp at hj
            change Function.update st.1.2.1 i (some true) j ≠ some true at hj
            rw [Function.update_of_ne e] at hj
            rw [hc j e]
            exact h1 j hj
          · change (st.1.1.1.cache.cacheQuery (.blake2s (pt i u.1)) _) x ≠ none at hx
            by_cases hxe : x = .blake2s (pt i u.1)
            · exact .inr ⟨i, u.1, hxe, by simp⟩
            · rcases h2 x (ne_none_of_cacheQueryC hx hxe) with h | ⟨j, s, hx, hj⟩
              · exact .inl h
              · refine .inr ⟨j, s, hx, ?_⟩
                change Function.update st.1.2.1 i (some true) j = some true
                by_cases e : j = i
                · subst e
                  simp
                · rw [Function.update_of_ne e]
                  exact hj
        · refine ⟨fun j hj => ?_, fun x hx => ?_⟩
          · have e : j ≠ i := fun e => by subst e; simp at hj
            change Function.update st.1.2.1 i (some true) j ≠ some true at hj
            rw [Function.update_of_ne e] at hj
            rw [hc j e]
            exact h1 j hj
          · rcases h2 x hx with h | ⟨j, s, hx, hj⟩
            · exact .inl h
            · refine .inr ⟨j, s, hx, ?_⟩
              change Function.update st.1.2.1 i (some true) j = some true
              by_cases e : j = i
              · subst e
                simp
              · rw [Function.update_of_ne e]
                exact hj
      · simp only [hf, ↓reduceIte]
        refine ⟨fun j hj => ?_, h2⟩
        have e : j ≠ i := fun e => by
          subst e
          cases hb : st.1.2.1 j with
          | none => exact hm hb
          | some b => cases b <;> simp_all
        rw [hc j e]
        exact h1 j hj

omit [SampleableType Sct] in
/-- Opening a challenged index adds the logged points of its index to the points of opened
indices. -/
theorem countP_markAt_update {m : OMarks I} {i : I} (hm : m i = some false)
    (l : List (Bool × Security.Compression.Query)) :
    l.countP (fun e => markAt pt (Function.update m i (some true)) (some true) e.2) =
      l.countP (fun e => markAt pt m (some true) e.2) +
        l.countP (fun e => decide (ptIdx pt e.2 = some i)) := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    simp only [List.countP_cons, ih]
    have key : (if markAt pt (Function.update m i (some true)) (some true) e.2 = true then 1
        else 0) = (if markAt pt m (some true) e.2 = true then 1 else 0) +
          (if decide (ptIdx pt e.2 = some i) = true then 1 else 0) := by
      unfold markAt
      cases h : ptIdx pt e.2 with
      | none => simp
      | some j =>
        by_cases e' : j = i
        · subst e'
          simp [hm]
        · simp [e']
    rw [key]
    omega

omit [DecidableEq I] [SampleableType Sct] in
/-- The logged points of opened indices and of challenged indices that are not opened are points
of the shape of the hidden inputs. -/
theorem countP_markAt_add_le (shape : Security.Compression.Query → Bool)
    (hshape : ∀ i s, shape (.blake2s (pt i s)) = true) (m : OMarks I)
    (l : List (Bool × Security.Compression.Query)) :
    l.countP (fun e => markAt pt m (some true) e.2) +
        l.countP (fun e => markAt pt m (some false) e.2) ≤
      l.countP fun e => shape e.2 := by
  induction l with
  | nil => simp
  | cons e l ih =>
    simp only [List.countP_cons]
    have h : (if markAt pt m (some true) e.2 = true then 1 else 0) +
        (if markAt pt m (some false) e.2 = true then 1 else 0) ≤
        if shape e.2 = true then 1 else 0 := by
      unfold markAt
      cases h : ptIdx pt e.2 with
      | none => simp
      | some j =>
        obtain ⟨s, hs⟩ := ptIdx_some h
        rw [hs, hshape]
        cases hmj : m j with
        | none => simp [hmj]
        | some b => cases b <;> simp [hmj]
    omega

variable {ε : ℝ≥0∞}

/-- **The potential of the flag**: `ε` times the number of logged points of opened indices. An
opening samples the secret of its index, whose point is in the table with probability at most
`ε` times the number of logged points of the index, and these points become points of an opened
index. -/
theorem credit_flagO (hinj : ∀ i i' s s', pt i s = pt i' s' → i = i')
    (hε : ∀ i (x : Security.Compression.Query),
      Pr{let s ← ($ᵗ Sct : ProbComp Sct)}[x = .blake2s (pt i s)] ≤ ε) :
    Credit (deferO pt) (fun st : DOState I Sct => st.1.2.2 = true ∨ ¬ DInvO pt st)
      (fun st => ε * (st.1.1.1.log.countP fun e => markAt pt st.1.2.1 (some true) e.2 : ℕ)) where
  mono t st z hz := by
    obtain ⟨hl, hm, -⟩ := deferO_step t st hz
    refine mul_le_mul_of_nonneg_left (Nat.cast_le.mpr ((List.countP_mono_left fun e _ h => ?_).trans
      (hl.countP_le))) zero_le
    unfold markAt at h ⊢
    cases hi : ptIdx pt e.2 with
    | none => simp [hi] at h
    | some j =>
      simp only [hi, decide_eq_true_eq] at h ⊢
      exact hm j h
  step t st hP := by
    have hflag : st.1.2.2 = false := by
      cases h : st.1.2.2
      · rfl
      · exact absurd (.inl h) hP
    have hinv : DInvO pt st := by
      by_contra h
      exact hP (.inr h)
    have hPz : ∀ z ∈ support ((deferO pt t).run st), (z.2.1.2.2 = true ∨ ¬ DInvO pt z.2) →
        z.2.1.2.2 = true := fun z hz h =>
      h.resolve_right (not_not.mpr (preservesInv_dInvO t st hinv z hz))
    have hmono : ∀ z ∈ support ((deferO pt t).run st),
        (st.1.1.1.log.countP fun e => markAt pt st.1.2.1 (some true) e.2) ≤
          z.2.1.1.1.log.countP fun e => markAt pt z.2.1.2.1 (some true) e.2 := fun z hz => by
      obtain ⟨hl, hm, -⟩ := deferO_step t st hz
      refine (List.countP_mono_left fun e _ h => ?_).trans hl.countP_le
      unfold markAt at h ⊢
      cases hi : ptIdx pt e.2 with
      | none => simp [hi] at h
      | some j =>
        simp only [hi, decide_eq_true_eq] at h ⊢
        exact hm j h
    by_cases ho : ∃ i, t = .inr (.inr i) ∧ st.1.2.1 i = some false
    · obtain ⟨i, rfl, hm⟩ := ho
      have hci : st.2 i = none := hinv.1 i (by rw [hm]; simp)
      set L := st.1.1.1.log.countP fun e => decide (ptIdx pt e.2 = some i) with hL
      have hrun : (deferO pt (.inr (.inr i))).run st =
          (fun u : Sct => (some u, (openStep pt (fun _ => u) i st.1, st.2.cacheQuery i u))) <$>
            ($ᵗ Sct : ProbComp Sct) := by
        rw [deferO_run_open, OracleSpec.randomOracle, QueryImpl.withCaching_run_none _ hci]
        simp [hm, Functor.map_map]
      refine ⟨L * ε, ?_, fun z hz => ?_⟩
      · rw [hrun, prEvent_map]
        refine (prEvent_mono _ _ (fun u => ∃ e ∈ st.1.1.1.log.filter
            (fun e => decide (ptIdx pt e.2 = some i)), e.2 = .blake2s (pt i u)) fun u hu => ?_).trans
          ?_
        · have hc : st.1.1.1.cache (.blake2s (pt i u)) ≠ none := by
            rcases hu with hu | hu
            · simp only [openStep] at hu
              split_ifs at hu with hc
              · simp [hflag] at hu
              · exact hc
            · exact absurd (preservesInv_dInvO _ st hinv _ (by
                rw [hrun, support_map]; exact ⟨u, mem_support_uniformSample _, rfl⟩)) hu
          rcases hinv.2 _ hc with ⟨o, ho⟩ | ⟨j, s, hj, hjm⟩
          · exact ⟨(o, _), List.mem_filter.mpr ⟨ho, by simp [ptIdx_pt hinj]⟩, rfl⟩
          · have e := hinj _ _ _ _ (Security.Compression.Query.blake2s.inj hj)
            subst e
            rw [hm] at hjm
            cases hjm
        · have h := prEvent_exists_mem_list_le ($ᵗ Sct : ProbComp Sct)
            (st.1.1.1.log.filter fun e => decide (ptIdx pt e.2 = some i))
            (fun e u => e.2 = .blake2s (pt i u)) (ε := ε) fun e _ => hε i e.2
          rwa [← List.countP_eq_length_filter] at h
      · rw [hrun, support_map] at hz
        obtain ⟨u, -, rfl⟩ := hz
        have hs : (openStep pt (fun _ => u) i st.1).2.1 = Function.update st.1.2.1 i (some true) := by
          unfold openStep
          split_ifs <;> rfl
        have hlog : (openStep pt (fun _ => u) i st.1).1.1.log = st.1.1.1.log := by
          unfold openStep
          split_ifs <;> rfl
        change L * ε + ε * _ ≤ ε * ((((openStep pt (fun _ => u) i st.1).1.1.log.countP fun e =>
          markAt pt (openStep pt (fun _ => u) i st.1).2.1 (some true) e.2 : ℕ) : ℝ≥0∞))
        rw [hs, hlog, countP_markAt_update hm, ← hL]
        push_cast
        rw [mul_add, add_comm, mul_comm (L : ℝ≥0∞)]
    · refine ⟨0, le_of_eq (prEvent_eq_zero_of_forall_mem_support _ _ fun z hz h => ?_),
        fun z hz => by
          rw [zero_add]
          exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (hmono z hz)) zero_le⟩
      have hf := hPz z hz h
      obtain ⟨-, -, h3⟩ := deferO_step t st hz
      rcases h3 hf with h | h
      · rw [hflag] at h
        cases h
      · exact ho h

variable [Fintype I] [SampleableType (I → Sct)]

/-- **The secrets after the run.** In a state of the deferred run, the table holds the point of
a challenged index that is not opened, for the secrets of a uniform table at the indices without
a sampled secret, with probability at most `ε` times the number of logged points of such
indices. -/
theorem prEvent_fill_le (hinj : ∀ i i' s s', pt i s = pt i' s' → i = i')
    (hε : ∀ i (x : Security.Compression.Query),
      Pr{let s ← ($ᵗ Sct : ProbComp Sct)}[x = .blake2s (pt i s)] ≤ ε)
    (st : DOState I Sct) (hinv : DInvO pt st) :
    Pr{let g ← ($ᵗ (I → Sct) : ProbComp _)}[∃ i, st.1.2.1 i = some false ∧
        st.1.1.1.cache (.blake2s (pt i (tabExt st.2 g i))) ≠ none] ≤
      ε * (st.1.1.1.log.countP fun e => markAt pt st.1.2.1 (some false) e.2 : ℕ) := by
  have h := prEvent_exists_mem_list_le ($ᵗ (I → Sct) : ProbComp _)
    (st.1.1.1.log.filter fun e => markAt pt st.1.2.1 (some false) e.2)
    (fun e g => ∃ i, ptIdx pt e.2 = some i ∧ e.2 = .blake2s (pt i (g i))) (ε := ε)
    fun e he => by
      have hm := (List.mem_filter.mp he).2
      obtain ⟨i, hi⟩ : ∃ i, ptIdx pt e.2 = some i := by
        unfold markAt at hm
        cases h : ptIdx pt e.2 with
        | none => simp [h] at hm
        | some i => exact ⟨i, rfl⟩
      refine (prEvent_mono _ _ (fun g => e.2 = .blake2s (pt i (g i)))
        fun g hg => by
          obtain ⟨i', hi', he'⟩ := hg
          rw [hi] at hi'
          cases hi'
          exact he').trans ?_
      · have e' := (evalDistEq_table_apply i).prEvent_eq fun u => e.2 = .blake2s (pt i u)
        simp only [Functor.map_map] at e'
        refine le_of_eq_of_le ?_ (hε i e.2)
        simpa only [prEvent_norm] using e'
  rw [← List.countP_eq_length_filter, mul_comm] at h
  refine (prEvent_mono _ _ _ fun g hg => ?_).trans h
  obtain ⟨i, hm, hc⟩ := hg
  have hti : tabExt st.2 g i = g i := by simp [tabExt, hinv.1 i (by rw [hm]; simp)]
  rw [hti] at hc
  rcases hinv.2 _ hc with ⟨o, ho⟩ | ⟨j, s, hj, hjm⟩
  · refine ⟨(o, _), List.mem_filter.mpr ⟨ho, ?_⟩, i, ptIdx_pt hinj i _, rfl⟩
    simp [markAt, ptIdx_pt hinj, hm]
  · have e := hinj _ _ _ _ (Security.Compression.Query.blake2s.inj hj)
    subst e
    rw [hm] at hjm
    cases hjm

/-- The initial state of the deferred run, from a state of the compression function. -/
abbrev initD (s : OCache) : DOState I Sct := (((s, ∅), fun _ => none, false), ∅)

omit [DecidableEq I] [SampleableType Sct] [Fintype I] [SampleableType (I → Sct)] in
theorem dInvO_init {s : OCache} (hs : s.Covered) : DInvO pt (initD (I := I) (Sct := Sct) s) :=
  ⟨fun _ _ => rfl, fun x hx => .inl (hs x (Option.isSome_iff_ne_none.mpr hx))⟩

/-- **The bad event in the deferred run.** With the secrets of the indices that are not opened
drawn after the run, the ideal state is bad with probability at most `ε` times the expected
number of logged points of the shape of the hidden inputs. -/
theorem prEvent_badO_defer_le (hinj : ∀ i i' s s', pt i s = pt i' s' → i = i')
    (hε : ∀ i (x : Security.Compression.Query),
      Pr{let s ← ($ᵗ Sct : ProbComp Sct)}[x = .blake2s (pt i s)] ≤ ε)
    (shape : Security.Compression.Query → Bool) (hshape : ∀ i s, shape (.blake2s (pt i s)) = true)
    {α : Type} (oa : OracleComp (ooSpec I Sct) α) (s : OCache) (hs : s.Covered) :
    Pr{let z ← (simulateQ (deferO pt) oa).run (initD s); let y ← fillO z.2}[BadO pt y.2 y.1] ≤
      ε * ∑' z, Pr{let u ← (simulateQ (deferO pt) oa).run (initD s)}[u = z] *
        (z.2.1.1.1.log.countP fun e => shape e.2 : ℕ) := by
  classical
  set X := (simulateQ (deferO pt) oa).run (initD (I := I) (Sct := Sct) s) with hX
  have hXinv : ∀ z ∈ support X, DInvO pt z.2 := fun z hz =>
    OracleComp.simulateQ_run_preservesInv (deferO pt) (DInvO pt) preservesInv_dInvO oa _
      (dInvO_init hs) z hz
  set P : DOState I Sct → Prop := fun st => st.1.2.2 = true ∨ ¬ DInvO pt st with hP
  set Φ : DOState I Sct → ℝ≥0∞ := fun st =>
    ε * (st.1.1.1.log.countP fun e => markAt pt st.1.2.1 (some true) e.2 : ℕ) with hΦ
  set U : DOState I Sct → ℝ≥0∞ := fun st =>
    ε * (st.1.1.1.log.countP fun e => markAt pt st.1.2.1 (some false) e.2 : ℕ) with hU
  have hcred : Pr{let z ← X}[P z.2] ≤ ∑' z, Pr{let u ← X}[u = z] * Φ z.2 :=
    (credit_flagO hinj hε).prEvent_le oa _ fun h => h.elim (fun h => by cases h)
      fun h => h (dInvO_init hs)
  have hpt : ∀ z ∈ support X, Pr{let y ← fillO z.2}[BadO pt y.2 y.1] ≤
      (if P z.2 then 1 else 0) + U z.2 := fun z hz => by
    by_cases hp : P z.2
    · simp only [hp, ↓reduceIte]
      exact (prEvent_le_one _).trans le_self_add
    · simp only [hp, ↓reduceIte, zero_add]
      have hf : z.2.1.2.2 = false := by
        cases h : z.2.1.2.2
        · rfl
        · exact absurd (.inl h) hp
      refine le_trans ?_ (prEvent_fill_le hinj hε z.2 (hXinv z hz))
      rw [fillO, prEvent_map]
      refine prEvent_mono _ _ _ fun g hg => ?_
      rcases hg with h | h
      · change z.2.1.2.2 = true at h
        rw [hf] at h
        cases h
      · exact h
  have e1 : Pr{let z ← X; let y ← fillO z.2}[BadO pt y.2 y.1] =
      ∑' z, Pr{let u ← X}[u = z] * Pr{let y ← fillO z.2}[BadO pt y.2 y.1] :=
    prEvent_bind_eq_tsum_prEvent X _
  have e2 : Pr{let z ← X}[P z.2] = ∑' z, Pr{let u ← X}[u = z] * (if P z.2 then 1 else 0) := by
    rw [prEvent_eq_tsum_ite]
    refine tsum_congr fun z => ?_
    split_ifs <;> simp
  rw [e1]
  calc ∑' z, Pr{let u ← X}[u = z] * Pr{let y ← fillO z.2}[BadO pt y.2 y.1]
      ≤ ∑' z, Pr{let u ← X}[u = z] * ((if P z.2 then 1 else 0) + U z.2) :=
        tsum_prEvent_mul_le_tsum_of_support X hpt
    _ = Pr{let z ← X}[P z.2] + ∑' z, Pr{let u ← X}[u = z] * U z.2 := by
        rw [e2, ← tsum_add]
        exact tsum_congr fun z => mul_add _ _ _
    _ ≤ ∑' z, Pr{let u ← X}[u = z] * Φ z.2 + ∑' z, Pr{let u ← X}[u = z] * U z.2 :=
        add_le_add hcred le_rfl
    _ = ∑' z, Pr{let u ← X}[u = z] * (Φ z.2 + U z.2) := by
        rw [← tsum_add]
        exact tsum_congr fun z => (mul_add _ _ _).symm
    _ ≤ ∑' z, Pr{let u ← X}[u = z] * (ε * (z.2.1.1.1.log.countP fun e => shape e.2 : ℕ)) := by
        refine tsum_le_tsum fun z => mul_le_mul_of_nonneg_left ?_ zero_le
        rw [hΦ, hU, ← mul_add, ← Nat.cast_add]
        exact mul_le_mul_of_nonneg_left
          (Nat.cast_le.mpr (countP_markAt_add_le shape hshape _ _)) zero_le
    _ = ε * ∑' z, Pr{let u ← X}[u = z] * (z.2.1.1.1.log.countP fun e => shape e.2 : ℕ) := by
        rw [← ENNReal.tsum_mul_left]
        exact tsum_congr fun z => mul_left_comm _ _ _

variable (pt) in
/-- The log of the ideal run averaged over a uniform table of secrets is the log of the deferred
run. -/
theorem evalDistEq_log_idealO_deferO {α : Type} (oa : OracleComp (ooSpec I Sct) α)
    (st : OState I) :
    ((fun z => z.2.1.1.log) <$> (($ᵗ (I → Sct) : ProbComp _) >>= fun sec =>
        (simulateQ (idealO pt sec) oa).run st)) =ᵈ
      ((fun z => z.2.1.1.1.log) <$> (simulateQ (deferO pt) oa).run (st, ∅)) := by
  let : MeasurableSpace (List (Bool × Security.Compression.Query)) := ⊤
  have h := (intertwines_fillO pt).evalDist_simulateQ_run oa ((st, ∅) : DOState I Sct)
    (γ := List (Bool × Security.Compression.Query)) fun _ s' => (pure s'.1.1.1.log : ProbComp _)
  simp only [fillO, bind_map_left, run_idealE, tabExt_empty] at h
  refine EvalDistEq.of_evalDist_eq ?_
  rw [map_eq_bind_pure_comp, map_eq_bind_pure_comp, bind_assoc]
  simp only [Function.comp_def] at h ⊢
  refine h.symm.trans ?_
  exact (EvalDistEq.bind_right _ fun z : α × DOState I Sct => OracleComp.EvalDistEq.bind_const ($ᵗ (I → Sct))
    (pure z.2.1.1.1.log : ProbComp _)).evalDist_eq

variable (pt) in
/-- The expectation of a functional of the log is the same in the ideal run averaged over a
uniform table of secrets and in the deferred run. -/
theorem tsum_idealO_eq_deferO {α : Type} (oa : OracleComp (ooSpec I Sct) α) (st : OState I)
    (c : List (Bool × Security.Compression.Query) → ℝ≥0∞) :
    ∑' z, Pr{let u ← ($ᵗ (I → Sct) : ProbComp _) >>= fun sec =>
        (simulateQ (idealO pt sec) oa).run st}[u = z] * c z.2.1.1.log =
      ∑' z, Pr{let u ← (simulateQ (deferO pt) oa).run (st, ∅)}[u = z] * c z.2.1.1.1.log :=
  tsum_prEvent_mul_congr_of_evalDistEq (f := fun z : α × OState I => z.2.1.1.log)
    (g := fun z : α × DOState I Sct => z.2.1.1.1.log) (evalDistEq_log_idealO_deferO pt oa st) c

/-- **Real against ideal, with the secrets drawn from a uniform table.** An event of the output
and the log of the real run is at most the event of the ideal run without `BadO`, plus `ε` times
the expected number of logged points of the shape of the hidden inputs in the ideal run. -/
theorem prEvent_realO_le_idealO_add (hinj : ∀ i i' s s', pt i s = pt i' s' → i = i')
    (hε : ∀ i (x : Security.Compression.Query),
      Pr{let s ← ($ᵗ Sct : ProbComp Sct)}[x = .blake2s (pt i s)] ≤ ε)
    (shape : Security.Compression.Query → Bool) (hshape : ∀ i s, shape (.blake2s (pt i s)) = true)
    {α : Type} (oa : OracleComp (ooSpec I Sct) α) (s : OCache) (hs : s.Covered)
    (P : α × List (Bool × Security.Compression.Query) → Prop) :
    Pr{let sec ← ($ᵗ (I → Sct) : ProbComp _); let z ← ((simulateQ (realO pt sec) oa).run
        (s, fun _ => none))}[P (z.1, z.2.1.log)] ≤
      Pr{let sec ← ($ᵗ (I → Sct) : ProbComp _); let z ← ((simulateQ (idealO pt sec) oa).run
        (initD (I := I) (Sct := Sct) s).1)}[
          P (z.1, z.2.1.1.log) ∧ ¬ BadO pt sec z.2] +
      ε * ∑' z, Pr{let u ← ($ᵗ (I → Sct) : ProbComp _) >>= fun sec =>
          (simulateQ (idealO pt sec) oa).run (initD (I := I) (Sct := Sct) s).1}[u = z] *
        (z.2.1.1.log.countP fun e => shape e.2 : ℕ) := by
  have hA := prEvent_bind_le_add_of_forall_le' ($ᵗ (I → Sct) : ProbComp _)
    (fun sec => (simulateQ (realO pt sec) oa).run (s, fun _ => none))
    (fun sec => (simulateQ (idealO pt sec) oa).run (initD (I := I) (Sct := Sct) s).1)
    (fun sec => (simulateQ (idealO pt sec) oa).run (initD (I := I) (Sct := Sct) s).1)
    (fun _ z => P (z.1, z.2.1.log)) (fun sec z => P (z.1, z.2.1.1.log) ∧ ¬ BadO pt sec z.2)
    (fun sec z => BadO pt sec z.2) fun sec => by
      have h := (dominatedO pt sec hinj).prEvent_simulateQ_run_le_map_or_bad
        (preservesInv_invO pt sec hinj) (preservesInv_badO pt sec) oa
        ((s, ∅), fun _ => none, false) (invO_init pt sec s) (fun z => P (z.1, z.2.1.log))
      rw [mergeO_init] at h
      refine h.trans ((prEvent_mono _ _ (fun z => (P (z.1, z.2.1.1.log) ∧ ¬ BadO pt sec z.2) ∨
        BadO pt sec z.2) fun z hz => ?_).trans (prEvent_or_le _ _ _))
      by_cases hb : BadO pt sec z.2
      · exact .inr hb
      · exact .inl ⟨hz.resolve_right hb, hb⟩
  refine hA.trans (add_le_add le_rfl ?_)
  have e : Pr{let sec ← ($ᵗ (I → Sct) : ProbComp _); let z ← ((simulateQ (idealO pt sec) oa).run
      (initD (I := I) (Sct := Sct) s).1)}[BadO pt sec z.2] =
      Pr{let z ← (simulateQ (deferO pt) oa).run (initD s); let y ← fillO z.2}[BadO pt y.2 y.1] :=
    prEvent_idealO_eq_deferO pt oa _ fun w => BadO pt w.2.2 w.2.1
  rw [e, tsum_idealO_eq_deferO pt oa _ fun l => ((l.countP fun e => shape e.2 : ℕ) : ℝ≥0∞)]
  exact prEvent_badO_defer_le hinj hε shape hshape oa s hs

/-- **Real against ideal, with the marks.** As `prEvent_realO_le_idealO_add`, for an event that
also reads the final marks (the opened indices); the marks of the two runs agree through
`mergeO`. -/
theorem prEvent_realO_le_idealO_addM (hinj : ∀ i i' s s', pt i s = pt i' s' → i = i')
    (hε : ∀ i (x : Security.Compression.Query),
      Pr{let s ← ($ᵗ Sct : ProbComp Sct)}[x = .blake2s (pt i s)] ≤ ε)
    (shape : Security.Compression.Query → Bool) (hshape : ∀ i s, shape (.blake2s (pt i s)) = true)
    {α : Type} (oa : OracleComp (ooSpec I Sct) α) (s : OCache) (hs : s.Covered)
    (P : α × List (Bool × Security.Compression.Query) × OMarks I → Prop) :
    Pr{let sec ← ($ᵗ (I → Sct) : ProbComp _); let z ← ((simulateQ (realO pt sec) oa).run
        (s, fun _ => none))}[P (z.1, z.2.1.log, z.2.2)] ≤
      Pr{let sec ← ($ᵗ (I → Sct) : ProbComp _); let z ← ((simulateQ (idealO pt sec) oa).run
        (initD (I := I) (Sct := Sct) s).1)}[
          P (z.1, z.2.1.1.log, z.2.2.1) ∧ ¬ BadO pt sec z.2] +
      ε * ∑' z, Pr{let u ← ($ᵗ (I → Sct) : ProbComp _) >>= fun sec =>
          (simulateQ (idealO pt sec) oa).run (initD (I := I) (Sct := Sct) s).1}[u = z] *
        (z.2.1.1.log.countP fun e => shape e.2 : ℕ) := by
  have hA := prEvent_bind_le_add_of_forall_le' ($ᵗ (I → Sct) : ProbComp _)
    (fun sec => (simulateQ (realO pt sec) oa).run (s, fun _ => none))
    (fun sec => (simulateQ (idealO pt sec) oa).run (initD (I := I) (Sct := Sct) s).1)
    (fun sec => (simulateQ (idealO pt sec) oa).run (initD (I := I) (Sct := Sct) s).1)
    (fun _ z => P (z.1, z.2.1.log, z.2.2))
    (fun sec z => P (z.1, z.2.1.1.log, z.2.2.1) ∧ ¬ BadO pt sec z.2)
    (fun sec z => BadO pt sec z.2) fun sec => by
      have h := (dominatedO pt sec hinj).prEvent_simulateQ_run_le_map_or_bad
        (preservesInv_invO pt sec hinj) (preservesInv_badO pt sec) oa
        ((s, ∅), fun _ => none, false) (invO_init pt sec s)
        (fun z => P (z.1, z.2.1.log, z.2.2))
      rw [mergeO_init] at h
      refine h.trans ((prEvent_mono _ _ (fun z => (P (z.1, z.2.1.1.log, z.2.2.1) ∧
        ¬ BadO pt sec z.2) ∨ BadO pt sec z.2) fun z hz => ?_).trans (prEvent_or_le _ _ _))
      by_cases hb : BadO pt sec z.2
      · exact .inr hb
      · exact .inl ⟨hz.resolve_right hb, hb⟩
  refine hA.trans (add_le_add le_rfl ?_)
  have e : Pr{let sec ← ($ᵗ (I → Sct) : ProbComp _); let z ← ((simulateQ (idealO pt sec) oa).run
      (initD (I := I) (Sct := Sct) s).1)}[BadO pt sec z.2] =
      Pr{let z ← (simulateQ (deferO pt) oa).run (initD s); let y ← fillO z.2}[BadO pt y.2 y.1] :=
    prEvent_idealO_eq_deferO pt oa _ fun w => BadO pt w.2.2 w.2.1
  rw [e, tsum_idealO_eq_deferO pt oa _ fun l => ((l.countP fun e => shape e.2 : ℕ) : ℝ≥0∞)]
  exact prEvent_badO_defer_le hinj hε shape hshape oa s hs

/-- **Ideal against real**, the reverse direction. -/
theorem prEvent_idealO_le_realO_add (hinj : ∀ i i' s s', pt i s = pt i' s' → i = i')
    (hε : ∀ i (x : Security.Compression.Query),
      Pr{let s ← ($ᵗ Sct : ProbComp Sct)}[x = .blake2s (pt i s)] ≤ ε)
    (shape : Security.Compression.Query → Bool) (hshape : ∀ i s, shape (.blake2s (pt i s)) = true)
    {α : Type} (oa : OracleComp (ooSpec I Sct) α) (s : OCache) (hs : s.Covered)
    (P : α × List (Bool × Security.Compression.Query) → Prop) :
    Pr{let sec ← ($ᵗ (I → Sct) : ProbComp _); let z ← ((simulateQ (idealO pt sec) oa).run
        (initD (I := I) (Sct := Sct) s).1)}[
          P (z.1, z.2.1.1.log)] ≤
      Pr{let sec ← ($ᵗ (I → Sct) : ProbComp _); let z ← ((simulateQ (realO pt sec) oa).run
        (s, fun _ => none))}[P (z.1, z.2.1.log)] +
      ε * ∑' z, Pr{let u ← ($ᵗ (I → Sct) : ProbComp _) >>= fun sec =>
          (simulateQ (idealO pt sec) oa).run (initD (I := I) (Sct := Sct) s).1}[u = z] *
        (z.2.1.1.log.countP fun e => shape e.2 : ℕ) := by
  have hA := prEvent_bind_le_add_of_forall_le' ($ᵗ (I → Sct) : ProbComp _)
    (fun sec => (simulateQ (idealO pt sec) oa).run (initD (I := I) (Sct := Sct) s).1)
    (fun sec => (simulateQ (realO pt sec) oa).run (s, fun _ => none))
    (fun sec => (simulateQ (idealO pt sec) oa).run (initD (I := I) (Sct := Sct) s).1)
    (fun _ z => P (z.1, z.2.1.1.log)) (fun _ z => P (z.1, z.2.1.log))
    (fun sec z => BadO pt sec z.2) fun sec => prEvent_idealO_le pt sec hinj oa s P
  refine hA.trans (add_le_add le_rfl ?_)
  have e : Pr{let sec ← ($ᵗ (I → Sct) : ProbComp _); let z ← ((simulateQ (idealO pt sec) oa).run
      (initD (I := I) (Sct := Sct) s).1)}[BadO pt sec z.2] =
      Pr{let z ← (simulateQ (deferO pt) oa).run (initD s); let y ← fillO z.2}[BadO pt y.2 y.1] :=
    prEvent_idealO_eq_deferO pt oa _ fun w => BadO pt w.2.2 w.2.1
  rw [e, tsum_idealO_eq_deferO pt oa _ fun l => ((l.countP fun e => shape e.2 : ℕ) : ℝ≥0∞)]
  exact prEvent_badO_defer_le hinj hε shape hshape oa s hs

end Bound

end BonsaiProof.Compression
