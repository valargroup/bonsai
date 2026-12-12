import BonsaiProof.Compression.HiddenOpenDefer
import BonsaiProof.Compression.HonestShape

/-!
# T-openPRE in the compression model: the hit in the ideal end

In the ideal end of the hop with openings (`idealO pt sec` of `HiddenOpen.lean`), the answer of
a challenge is a fresh uniform value. A compression query of the program (the owner `false`) at
the point of an index answers a fresh uniform value as well, unless the point is cached. So the
answer of such a query hits the answer of the challenge of its index with the probability of a
hit of two independent uniform values, whichever of the two was sampled last. An opening
programs the table only at a point that is not cached, so it changes the answer of no logged
point.

- `HitO pt hit`: a logged compression query of the program at the point of a challenged index
  has an answer that hits the answer of the challenge.
- `chalAt`: a logged compression query of the program at the point of a challenged index.
- `HInv`, `preservesInv_hInv`: the logged points are cached, and an index without a mark has no
  answer of a challenge.
- `credit_hitO`, `prEvent_hitO_le`: **the hit has probability at most `ε` times the expected
  number of logged compression queries of the program of the shape of the hidden inputs.**
-/

open OracleSpec OracleComp ENNReal

namespace BonsaiProof.Compression

open BonsaiSpec BonsaiSpec.Scheme BonsaiSpec.Security BonsaiSpec.Security.Compression
  BonsaiProof.ROM

section Hit

variable {I Sct : Type} [DecidableEq I] {pt : I → Sct → Input UInt32} {sec : I → Sct}
  {hit : Vector UInt32 8 → Vector UInt32 8 → Prop}

variable (pt hit) in
/-- **The hit**: a logged compression query of the program at the point of an index whose
challenge has the answer `v`, with an answer `u` such that `hit v u`. -/
def HitO (st : OState I) : Prop :=
  ∃ (x : Input UInt32) (i : I) (v u : Vector UInt32 8), (false, .blake2s x) ∈ st.1.1.log ∧
    ptIdx pt (.blake2s x) = some i ∧ st.1.2 i = some v ∧ st.1.1.cache (.blake2s x) = some u ∧
      hit v u

variable (pt) in
/-- A logged compression query of the program at the point of a challenged index. -/
noncomputable def chalAt (d : (hidSpec I).QueryCache) (e : Bool × Security.Compression.Query) :
    Bool :=
  !e.1 && match ptIdx pt e.2 with
    | some i => (d i).isSome
    | none => false

/-- The invariant of the hit: the logged points are cached, and an index without a mark has no
answer of a challenge. -/
def HInv (st : OState I) : Prop := st.1.1.Logged ∧ ∀ i, st.2.1 i = none → st.1.2 i = none

omit [DecidableEq I] in
theorem logged_cacheQuery {s : OCache} (hs : s.Logged) (x : Security.Compression.Query)
    (u : compSpec.Range x) : (⟨s.cache.cacheQuery x u, s.log⟩ : OCache).Logged := by
  intro e he
  rw [QueryCache.isSome_cacheQuery_apply_iff]
  exact .inr (hs e he)

/-- One step of the ideal handler extends the log and the answers of the challenges. -/
theorem idealO_step (t : (ooSpec I Sct).Domain) (st : OState I)
    {z : (ooSpec I Sct).Range t × OState I} (hz : z ∈ support ((idealO pt sec t).run st)) :
    st.1.1.log.Sublist z.2.1.1.log ∧ ∀ i, st.1.2 i ≠ none → z.2.1.2 i ≠ none := by
  rcases t with t | i | i
  · rw [idealO_run_inl, support_map] at hz
    obtain ⟨y, hy, rfl⟩ := hz
    refine ⟨?_, fun _ h => h⟩
    change st.1.1.log.Sublist y.2.log
    rcases step_cases t st.1.1 hy with e | ⟨o, x, u, -, -, e⟩
    · rw [e]
    · rw [e]
      exact List.sublist_cons_self _ _
  · rw [idealO_run_hid] at hz
    by_cases hm : st.2.1 i = none
    · simp only [hm, ↓reduceIte, support_map] at hz
      obtain ⟨u, -, rfl⟩ := hz
      refine ⟨List.Sublist.refl _, fun j hj => ?_⟩
      change (st.1.2.cacheQuery i u) j ≠ none
      by_cases e : j = i
      · subst e
        simp
      · rwa [QueryCache.cacheQuery_of_ne _ _ e]
    · simp only [hm, ↓reduceIte, support_pure, Set.mem_singleton_iff] at hz
      subst hz
      exact ⟨List.Sublist.refl _, fun _ h => h⟩
  · rw [idealO_run_open] at hz
    by_cases hm : st.2.1 i = some false
    · simp only [hm, ↓reduceIte, support_pure, Set.mem_singleton_iff] at hz
      subst hz
      unfold openStep
      split_ifs
      · exact ⟨List.Sublist.refl _, fun _ h => h⟩
      · exact ⟨List.Sublist.refl _, fun _ h => h⟩
    · simp only [hm, ↓reduceIte, support_pure, Set.mem_singleton_iff] at hz
      subst hz
      exact ⟨List.Sublist.refl _, fun _ h => h⟩

theorem preservesInv_hInv : QueryImpl.PreservesInv (idealO pt sec) (HInv (I := I)) := by
  rintro t st ⟨h1, h2⟩ z hz
  rcases t with t | i | i
  · rw [idealO_run_inl, support_map] at hz
    obtain ⟨y, hy, rfl⟩ := hz
    refine ⟨?_, h2⟩
    change y.2.Logged
    rcases step_cases t st.1.1 hy with e | ⟨o, x, u, -, -, e⟩ <;> rw [e]
    exacts [h1, logged_record h1 u]
  · rw [idealO_run_hid] at hz
    by_cases hm : st.2.1 i = none
    · simp only [hm, ↓reduceIte, support_map] at hz
      obtain ⟨u, -, rfl⟩ := hz
      refine ⟨h1, fun j hj => ?_⟩
      have e : j ≠ i := fun e => by subst e; simp at hj
      change Function.update st.2.1 i (some false) j = none at hj
      rw [Function.update_of_ne e] at hj
      change (st.1.2.cacheQuery i u) j = none
      rw [QueryCache.cacheQuery_of_ne _ _ e]
      exact h2 j hj
    · simp only [hm, ↓reduceIte, support_pure, Set.mem_singleton_iff] at hz
      subst hz
      exact ⟨h1, h2⟩
  · rw [idealO_run_open] at hz
    by_cases hm : st.2.1 i = some false
    · simp only [hm, ↓reduceIte, support_pure, Set.mem_singleton_iff] at hz
      subst hz
      have h2' : ∀ j, Function.update st.2.1 i (some true) j = none → st.1.2 j = none :=
        fun j hj => by
          have e : j ≠ i := fun e => by subst e; simp at hj
          rw [Function.update_of_ne e] at hj
          exact h2 j hj
      unfold openStep
      split_ifs
      · exact ⟨logged_cacheQuery h1 _ _, h2'⟩
      · exact ⟨h1, h2'⟩
    · simp only [hm, ↓reduceIte, support_pure, Set.mem_singleton_iff] at hz
      subst hz
      exact ⟨h1, h2⟩

omit [DecidableEq I] in
theorem chalAt_mono {d d' : (hidSpec I).QueryCache} (h : ∀ i, d i ≠ none → d' i ≠ none)
    {e : Bool × Security.Compression.Query} (he : chalAt pt d e = true) : chalAt pt d' e = true := by
  unfold chalAt at he ⊢
  cases hi : ptIdx pt e.2 with
  | none => simp [hi] at he
  | some j =>
    simp only [hi, Bool.and_eq_true, Option.isSome_iff_ne_none] at he ⊢
    exact ⟨he.1, h j he.2⟩

/-- A challenge adds the logged compression queries of the program at the points of its index. -/
theorem countP_chalAt_cacheQuery {d : (hidSpec I).QueryCache} {i : I} (hd : d i = none)
    (v : Vector UInt32 8) (l : List (Bool × Security.Compression.Query)) :
    l.countP (chalAt pt (d.cacheQuery i v)) =
      l.countP (chalAt pt d) + l.countP fun e => !e.1 && decide (ptIdx pt e.2 = some i) := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    simp only [List.countP_cons, ih]
    have key : (if chalAt pt (d.cacheQuery i v) e = true then 1 else 0) =
        (if chalAt pt d e = true then 1 else 0) +
          (if (!e.1 && decide (ptIdx pt e.2 = some i)) = true then 1 else 0) := by
      unfold chalAt
      cases h : ptIdx pt e.2 with
      | none => simp
      | some j =>
        by_cases e' : j = i
        · subst e'
          simp [hd]
        · simp [e']
    rw [key]
    omega

variable {ε : ℝ≥0∞}

/-- **The potential of the hit**: `ε` times the number of logged compression queries of the
program at the points of challenged indices. -/
theorem credit_hitO
    (hε : ∀ v, Pr{let u ← ($ᵗ Vector UInt32 8 : ProbComp _)}[hit v u] ≤ ε)
    (hε' : ∀ u, Pr{let v ← ($ᵗ Vector UInt32 8 : ProbComp _)}[hit v u] ≤ ε) :
    Credit (idealO pt sec) (fun st : OState I => HitO pt hit st ∨ ¬ HInv st)
      (fun st => ε * (st.1.1.log.countP (chalAt pt st.1.2) : ℕ)) where
  mono t st z hz := by
    obtain ⟨hl, hd⟩ := idealO_step t st hz
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr ((List.countP_mono_left fun e _ h =>
      chalAt_mono hd h).trans hl.countP_le)) zero_le
  step t st hP := by
    have hnh : ¬ HitO pt hit st := fun h => hP (.inl h)
    have hinv : HInv st := by
      by_contra h
      exact hP (.inr h)
    have hPz : ∀ z ∈ support ((idealO pt sec t).run st), (HitO pt hit z.2 ∨ ¬ HInv z.2) →
        HitO pt hit z.2 := fun z hz h =>
      h.resolve_right (not_not.mpr (preservesInv_hInv t st hinv z hz))
    have hmono : ∀ z ∈ support ((idealO pt sec t).run st),
        st.1.1.log.countP (chalAt pt st.1.2) ≤ z.2.1.1.log.countP (chalAt pt z.2.1.2) :=
      fun z hz => by
        obtain ⟨hl, hd⟩ := idealO_step t st hz
        exact (List.countP_mono_left fun e _ h => chalAt_mono hd h).trans hl.countP_le
    -- Steps that do not change the hit.
    have hzero : (∀ z ∈ support ((idealO pt sec t).run st), HitO pt hit z.2 → HitO pt hit st) →
        ∃ w, Pr{let z ← (idealO pt sec t).run st}[HitO pt hit z.2 ∨ ¬ HInv z.2] ≤ w ∧
          ∀ z ∈ support ((idealO pt sec t).run st),
            w + ε * (st.1.1.log.countP (chalAt pt st.1.2) : ℕ) ≤
              ε * (z.2.1.1.log.countP (chalAt pt z.2.1.2) : ℕ) := fun h =>
      ⟨0, le_of_eq (prEvent_eq_zero_of_forall_mem_support _ _ fun z hz hz' =>
        hnh (h z hz (hPz z hz hz'))), fun z hz => by
          rw [zero_add]
          exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (hmono z hz)) zero_le⟩
    rcases t with (n | ⟨o, x⟩) | i | i
    · refine hzero fun z hz h => ?_
      rw [idealO_run_inl, ownedRomImpl_run_inl, support_map, support_map] at hz
      obtain ⟨_, ⟨_, -, rfl⟩, rfl⟩ := hz
      exact h
    · cases hx : st.1.1.cache x with
      | some u =>
        refine hzero fun z hz h => ?_
        rw [idealO_run_inl, ownedRomImpl_run_of_some o hx, map_pure, support_pure,
          Set.mem_singleton_iff] at hz
        subst hz
        exact h
      | none =>
        cases x with
        | blake2b y =>
          refine hzero fun z hz h => ?_
          rw [idealO_run_inl, ownedRomImpl_run_of_none o hx, Functor.map_map, support_map] at hz
          obtain ⟨u, -, rfl⟩ := hz
          obtain ⟨x', j, v, u', hl, hj, hv, hc, hh⟩ := h
          rcases List.mem_cons.mp hl with he | hl
          · simp at he
          · refine ⟨x', j, v, u', hl, hj, hv, ?_, hh⟩
            exact (QueryCache.cacheQuery_of_ne _ _ (by simp)).symm.trans hc
        | blake2s y =>
          have hold : ∀ (u : Vector UInt32 8) (x' : Input UInt32) (j : I) (v u' : Vector UInt32 8),
              (false, Security.Compression.Query.blake2s x') ∈ st.1.1.log →
              ptIdx pt (.blake2s x') = some j → st.1.2 j = some v →
              (st.1.1.record o (.blake2s y) u).cache (.blake2s x') = some u' → hit v u' →
              False := fun u x' j v u' hl hj hv hc hh => by
            have hne : Security.Compression.Query.blake2s x' ≠ .blake2s y := fun e => by
              have h1 := hinv.1 _ hl
              rw [e, hx] at h1
              cases h1
            exact hnh ⟨x', j, v, u', hl, hj, hv,
              (QueryCache.cacheQuery_of_ne _ _ hne).symm.trans hc, hh⟩
          by_cases hch : ∃ i v, o = false ∧ ptIdx pt (.blake2s y) = some i ∧ st.1.2 i = some v
          · obtain ⟨i, v, rfl, hi, hv⟩ := hch
            refine ⟨ε, ?_, fun z hz => ?_⟩
            · rw [idealO_run_inl, ownedRomImpl_run_of_none _ hx, Functor.map_map, prEvent_map]
              refine (prEvent_mono _ _ (fun u => hit v u) fun u hu => ?_).trans (hε v)
              have hu' : HitO pt hit ((st.1.1.record false (.blake2s y) u, st.1.2), st.2) :=
                hu.resolve_right (not_not.mpr (show HInv ((st.1.1.record false (.blake2s y) u, st.1.2),
                  st.2) from ⟨logged_record hinv.1 _, hinv.2⟩))
              obtain ⟨x', j, v', u', hl, hj, hv', hc, hh⟩ := hu'
              rcases List.mem_cons.mp hl with he | hl
              · obtain rfl : x' = y := by simpa using he
                rw [hi] at hj
                cases hj
                rw [hv] at hv'
                cases hv'
                have hu : u' = u := by
                  simp only [OwnedCache.record] at hc
                  exact (Option.some.inj ((QueryCache.cacheQuery_self _ _ _).symm.trans hc)).symm
                rw [← hu]
                exact hh
              · exact (hold u x' j v' u' hl hj hv' hc hh).elim
            · rw [idealO_run_inl, ownedRomImpl_run_of_none _ hx, Functor.map_map,
                support_map] at hz
              obtain ⟨u, -, rfl⟩ := hz
              have hc1 : chalAt pt st.1.2 (false, .blake2s y) = true := by simp [chalAt, hi, hv]
              change ε + ε * _ ≤
                ε * ((((false, .blake2s y) :: st.1.1.log).countP (chalAt pt st.1.2) : ℕ) : ℝ≥0∞)
              simp only [List.countP_cons, hc1, ↓reduceIte]
              push_cast
              rw [mul_add, mul_one, add_comm]
          · refine hzero fun z hz h => ?_
            rw [idealO_run_inl, ownedRomImpl_run_of_none o hx, Functor.map_map,
              support_map] at hz
            obtain ⟨u, -, rfl⟩ := hz
            obtain ⟨x', j, v, u', hl, hj, hv, hc, hh⟩ := h
            rcases List.mem_cons.mp hl with he | hl
            · simp only [Prod.mk.injEq, Security.Compression.Query.blake2s.injEq] at he
              obtain ⟨rfl, rfl⟩ := he
              exact (hch ⟨j, v, rfl, hj, hv⟩).elim
            · exact (hold u x' j v u' hl hj hv hc hh).elim
    · by_cases hm : st.2.1 i = none
      · have hdi : st.1.2 i = none := hinv.2 i hm
        set L := st.1.1.log.countP fun e => !e.1 && decide (ptIdx pt e.2 = some i) with hL
        have hrun : (idealO pt sec (.inr (.inl i))).run st =
            (fun u : Vector UInt32 8 =>
              (u, ((st.1.1, st.1.2.cacheQuery i u), Function.update st.2.1 i (some false),
                st.2.2))) <$> ($ᵗ Vector UInt32 8 : ProbComp _) := by
          rw [idealO_run_hid]
          simp only [hm, ↓reduceIte]
        refine ⟨L * ε, ?_, fun z hz => ?_⟩
        · rw [hrun, prEvent_map]
          refine (prEvent_mono _ _ (fun v => ∃ e ∈ st.1.1.log.filter
              (fun e => !e.1 && decide (ptIdx pt e.2 = some i)),
              ∃ (x : Input UInt32) (u : Vector UInt32 8), e.2 = .blake2s x ∧
                st.1.1.cache (.blake2s x) = some u ∧ hit v u) fun v hv => ?_).trans ?_
          · have hinv' := preservesInv_hInv (pt := pt) (sec := sec) _ st hinv _
              (by rw [hrun, support_map]; exact ⟨v, mem_support_uniformSample _, rfl⟩)
            obtain ⟨x, j, v', u, hl, hj, hv', hc, hh⟩ := hv.resolve_right (not_not.mpr hinv')
            by_cases e : j = i
            · subst e
              change (st.1.2.cacheQuery j v) j = some v' at hv'
              rw [QueryCache.cacheQuery_self] at hv'
              cases hv'
              exact ⟨(false, .blake2s x), List.mem_filter.mpr ⟨hl, by simp [hj]⟩, x, u, rfl, hc,
                hh⟩
            · exfalso
              change (st.1.2.cacheQuery i v) j = some v' at hv'
              rw [QueryCache.cacheQuery_of_ne _ _ e] at hv'
              exact hnh ⟨x, j, v', u, hl, hj, hv', hc, hh⟩
          · have h := prEvent_exists_mem_list_le ($ᵗ Vector UInt32 8 : ProbComp _)
              (st.1.1.log.filter fun e => !e.1 && decide (ptIdx pt e.2 = some i))
              (fun e v => ∃ (x : Input UInt32) (u : Vector UInt32 8), e.2 = .blake2s x ∧
                st.1.1.cache (.blake2s x) = some u ∧ hit v u) (ε := ε) fun e _ => by
                obtain ⟨o', x'⟩ := e
                cases x' with
                | blake2b y =>
                  refine le_of_eq_of_le (prEvent_eq_zero_of_forall_mem_support _ _
                    fun v _ hv => ?_) zero_le
                  obtain ⟨x, u, hx, -⟩ := hv
                  cases hx
                | blake2s y =>
                  cases hc : st.1.1.cache (.blake2s y) with
                  | none =>
                    refine le_of_eq_of_le (prEvent_eq_zero_of_forall_mem_support _ _
                      fun v _ hv => ?_) zero_le
                    obtain ⟨x, u, hx, hu, -⟩ := hv
                    cases hx
                    rw [hc] at hu
                    cases hu
                  | some u =>
                    refine (prEvent_mono _ _ (fun v => hit v u) fun v hv => ?_).trans (hε' u)
                    obtain ⟨x, u', hx, hu', hh⟩ := hv
                    cases hx
                    rw [hc] at hu'
                    cases hu'
                    exact hh
            rwa [← List.countP_eq_length_filter] at h
        · rw [hrun, support_map] at hz
          obtain ⟨v, -, rfl⟩ := hz
          change L * ε + ε * _ ≤ ε * ((st.1.1.log.countP (chalAt pt (st.1.2.cacheQuery i v)) :
            ℕ) : ℝ≥0∞)
          rw [countP_chalAt_cacheQuery hdi v, ← hL]
          push_cast
          rw [mul_add, add_comm, mul_comm (L : ℝ≥0∞)]
      · refine hzero fun z hz h => ?_
        rw [idealO_run_hid] at hz
        simp only [hm, ↓reduceIte, support_pure, Set.mem_singleton_iff] at hz
        subst hz
        exact h
    · refine hzero fun z hz h => ?_
      rw [idealO_run_open] at hz
      by_cases hm : st.2.1 i = some false
      · simp only [hm, ↓reduceIte, support_pure, Set.mem_singleton_iff] at hz
        subst hz
        obtain ⟨x, j, v, u, hl, hj, hv, hc, hh⟩ := h
        unfold openStep at hl hv hc
        split_ifs at hl hv hc with hpc
        · dsimp only at hl hv hc
          refine ⟨x, j, v, u, hl, hj, hv, ?_, hh⟩
          have hne : Security.Compression.Query.blake2s x ≠ .blake2s (pt i (sec i)) := by
            rintro e
            rw [← e] at hpc
            have := hinv.1 _ hl
            rw [hpc] at this
            cases this
          exact (QueryCache.cacheQuery_of_ne _ _ hne).symm.trans hc
        · exact ⟨x, j, v, u, hl, hj, hv, hc, hh⟩
      · simp only [hm, ↓reduceIte, support_pure, Set.mem_singleton_iff] at hz
        subst hz
        exact h

variable (pt sec hit) in
/-- **The hit in the ideal end.** From a table whose logged points are cached, the hit has
probability at most `ε` times the expected number of logged compression queries of the program
of the shape of the hidden inputs. -/
theorem prEvent_hitO_le
    (hε : ∀ v, Pr{let u ← ($ᵗ Vector UInt32 8 : ProbComp _)}[hit v u] ≤ ε)
    (hε' : ∀ u, Pr{let v ← ($ᵗ Vector UInt32 8 : ProbComp _)}[hit v u] ≤ ε)
    (shape : Security.Compression.Query → Bool) (hshape : ∀ i s, shape (.blake2s (pt i s)) = true)
    {α : Type} (oa : OracleComp (ooSpec I Sct) α) (s : OCache) (hs : s.Logged) :
    Pr{let z ← (simulateQ (idealO pt sec) oa).run ((s, ∅), fun _ => none, false)}[
        HitO pt hit z.2] ≤
      ε * ∑' z, Pr{let u ← (simulateQ (idealO pt sec) oa).run ((s, ∅), fun _ => none, false)}[
          u = z] * (z.2.1.1.log.countP fun e => !e.1 && shape e.2 : ℕ) := by
  have h := (credit_hitO (pt := pt) (sec := sec) hε hε').prEvent_le oa
    (((s, ∅), fun _ => none, false) : OState I) fun h => h.elim
      (fun ⟨_, _, _, _, _, _, hv, _⟩ => by cases hv) fun h => h ⟨hs, fun _ _ => rfl⟩
  refine (prEvent_mono _ _ _ fun z hz => .inl hz).trans (h.trans ?_)
  rw [← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun z => ?_
  rw [mul_left_comm]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr
    (List.countP_mono_left fun e _ he => ?_)) zero_le) zero_le
  unfold chalAt at he
  cases hi : ptIdx pt e.2 with
  | none => simp [hi] at he
  | some j =>
    simp only [hi, Bool.and_eq_true] at he
    obtain ⟨s', hs'⟩ := ptIdx_some hi
    rw [Bool.and_eq_true, hs', hshape]
    exact ⟨he.1, rfl⟩

variable (pt hit) in
/-- The hit in the ideal end, with the secrets of a uniform table. -/
theorem prEvent_hitO_le_avg [Fintype I] [SampleableType Sct] [SampleableType (I → Sct)]
    (hε : ∀ v, Pr{let u ← ($ᵗ Vector UInt32 8 : ProbComp _)}[hit v u] ≤ ε)
    (hε' : ∀ u, Pr{let v ← ($ᵗ Vector UInt32 8 : ProbComp _)}[hit v u] ≤ ε)
    (shape : Security.Compression.Query → Bool) (hshape : ∀ i s, shape (.blake2s (pt i s)) = true)
    {α : Type} (oa : OracleComp (ooSpec I Sct) α) (s : OCache) (hs : s.Logged) :
    Pr{let sec ← ($ᵗ (I → Sct) : ProbComp _); let z ← ((simulateQ (idealO pt sec) oa).run
        ((s, ∅), fun _ => none, false))}[HitO pt hit z.2] ≤
      ε * ∑' z, Pr{let u ← ($ᵗ (I → Sct) : ProbComp _) >>= fun sec =>
          (simulateQ (idealO pt sec) oa).run ((s, ∅), fun _ => none, false)}[u = z] *
        (z.2.1.1.log.countP fun e => !e.1 && shape e.2 : ℕ) := by
  rw [prEvent_bind_eq_tsum_prEvent, tsum_prEvent_bind_mul, ← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun sec => ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (prEvent_hitO_le pt sec hit hε hε' shape hshape oa s hs) zero_le

/-- A compression with the honest owner is outside the class. -/
def SafeOO (cls : Security.Compression.Query → Bool) : (ooSpec I Sct).Domain → Prop :=
  fun t => ∀ x, t = .inl (.inr (true, x)) → cls x = false

/-- In the ideal run of a program whose compressions with the honest owner are outside the
class, the logged points of the class are compression queries of the program. -/
theorem logOutside_idealO {cls : Security.Compression.Query → Bool} {α : Type}
    {oa : OracleComp (ooSpec I Sct) α} (h : AllQueriesSatisfy oa (SafeOO (Sct := Sct) cls))
    {st : OState I}
    (hs : LogOutside cls st.1.1) {z : α × OState I}
    (hz : z ∈ support ((simulateQ (idealO pt sec) oa).run st)) : LogOutside cls z.2.1.1 := by
  induction oa using OracleComp.inductionOn generalizing st with
  | pure a =>
    rw [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    rwa [hz]
  | query_bind t k ih =>
    rw [allQueriesSatisfy_query_bind_iff] at h
    rw [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at hz
    obtain ⟨y, hy, hz⟩ := hz
    refine ih y.1 (h.2 y.1) ?_ hz
    rcases t with t | i | i
    · rw [idealO_run_inl, support_map] at hy
      obtain ⟨w, hw, rfl⟩ := hy
      change LogOutside cls w.2
      rcases step_cases t st.1.1 hw with e | ⟨o, x, u, ht, -, e⟩
      · rw [e]
        exact hs
      · rw [e]
        intro e' he' hc
        rcases List.mem_cons.mp he' with rfl | he'
        · cases o with
          | false => rfl
          | true => exact absurd hc (by rw [h.1 x (by rw [ht])]; simp)
        · exact hs e' he' hc
    · rw [idealO_run_hid] at hy
      split_ifs at hy
      · rw [support_map] at hy
        obtain ⟨u, -, rfl⟩ := hy
        exact hs
      · rw [support_pure, Set.mem_singleton_iff] at hy
        rw [hy]
        exact hs
    · rw [idealO_run_open] at hy
      split_ifs at hy <;> rw [support_pure, Set.mem_singleton_iff] at hy <;> rw [hy]
      · unfold openStep
        split_ifs
        · exact hs
        · exact hs
      · exact hs
      · exact hs

omit [DecidableEq I] in
/-- Under `LogOutside`, the logged points of the class are those of the program. -/
theorem countP_of_logOutside {cls : Security.Compression.Query → Bool} {s : OCache}
    (h : LogOutside cls s) :
    (s.log.countP fun e => cls e.2) = s.log.countP fun e => !e.1 && cls e.2 := by
  refine List.countP_congr fun e he => ?_
  cases hc : cls e.2
  · simp
  · simp [h e he hc]

end Hit

end BonsaiProof.Compression
