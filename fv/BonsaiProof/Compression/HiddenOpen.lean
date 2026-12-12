import BonsaiProof.Compression.HiddenStep

/-!
# Hidden inputs of challenges that the program may open

The generic hop of the compression model for T-openPRE: a program asks for challenges, each the
digest of a hidden input at an index, and may open a challenge, which reveals its hidden input.
In the real game a challenge at the index `i` is the answer of the BLAKE2s compression at
`pt i (sec i)`, and an opening returns `sec i`. In the ideal game a challenge is a fresh uniform
answer, and an opening returns `sec i` and **programs** the table of the compression function at
`pt i (sec i)` with the answer of the challenge, so that after the opening the two games agree at
that point.

**Setting.** As `HiddenStep.lean`, with openings (`openSpec I Sct`) in place of the public
evaluations. A mark per index: `some false` for a challenged index that is not opened, `some true`
for an opened one. A challenge at a marked index is answered with `junkS`; an opening of an
unchallenged index with `none`.

- `realO pt sec`, `idealO pt sec`: the two handlers. The ideal one reads `sec` only at openings.
- `mergeO pt sec`: the state of the real handler for a state of the ideal one: the answers of the
  challenges at their points over the table.
- `BadO pt sec`: the ideal table holds the point of a challenged index that is not opened, or an
  opening found the point of its index in the table (a sticky flag).
- `InvO`, `preservesInv_invO`, `preservesInv_badO`: the invariants of the ideal run.
- `dominatedO`, `prEvent_realO_le`, `prEvent_idealO_le`: the ideal handler dominates the real one
  until `BadO`, in both directions.

The bound of `BadO` (with the secrets sampled at the openings and after the run) is the next
step of the hop; see the plan, section 26.4.
-/

open OracleSpec OracleComp ENNReal

namespace BonsaiProof.Compression

open BonsaiSpec BonsaiSpec.Scheme BonsaiSpec.Security BonsaiSpec.Security.Compression
  BonsaiProof.ROM

/-- The openings: the hidden input of a challenged index. -/
abbrev openSpec (I Sct : Type) : OracleSpec I := fun _ => Option Sct

/-- The compression oracles with an owner, the challenges and the openings. -/
abbrev ooSpec (I Sct : Type) := oSpec + (hidSpec I + openSpec I Sct)

/-- The marks of the indices: `some false` for a challenged index that is not opened, `some true`
for an opened one. -/
abbrev OMarks (I : Type) := I → Option Bool

/-- The state of the ideal handler: the table with its log and the answers of the challenges, the
marks, and the flag of an opening whose point was in the table. -/
abbrev OState (I : Type) := HidState I × OMarks I × Bool

section Open

variable {I Sct : Type} [DecidableEq I] (pt : I → Sct → Input UInt32) (sec : I → Sct)

/-- **The real handler**: a challenge at an unmarked index `i` is the compression at
`pt i (sec i)`, and an opening of a challenged index returns `sec i`. -/
noncomputable def realO : QueryImpl (ooSpec I Sct) (StateT (OCache × OMarks I) ProbComp) :=
  ⟨fun t => match t with
    | .inl t => StateT.mk fun st =>
        (fun z => (z.1, (z.2, st.2))) <$> (ownedRomImpl Bool compSpec t).run st.1
    | .inr (.inl i) => StateT.mk fun st =>
        if st.2 i = none then
          (fun z => (z.1, (z.2, Function.update st.2 i (some false)))) <$>
            peekS (pt i (sec i)) st.1
        else pure (junkS, st)
    | .inr (.inr i) => StateT.mk fun st =>
        if st.2 i = some false then pure (some (sec i), (st.1, Function.update st.2 i (some true)))
        else pure (if st.2 i = some true then some (sec i) else none, st)⟩

/-- The ideal opening of a challenged index: the flag if the table holds the point of the index,
and otherwise the table programmed there with the answer of the challenge. -/
noncomputable def openStep (i : I) (st : OState I) : OState I :=
  if st.1.1.cache (.blake2s (pt i (sec i))) = none then
    ((⟨st.1.1.cache.cacheQuery (.blake2s (pt i (sec i))) ((st.1.2 i).getD junkS), st.1.1.log⟩,
      st.1.2), Function.update st.2.1 i (some true), st.2.2)
  else (st.1, Function.update st.2.1 i (some true), true)

/-- **The ideal handler**: a challenge at an unmarked index is a fresh uniform answer; an opening
of a challenged index returns `sec i` and programs the table (`openStep`). -/
noncomputable def idealO : QueryImpl (ooSpec I Sct) (StateT (OState I) ProbComp) :=
  ⟨fun t => match t with
    | .inl t => StateT.mk fun st =>
        (fun z => (z.1, ((z.2, st.1.2), st.2))) <$> (ownedRomImpl Bool compSpec t).run st.1.1
    | .inr (.inl i) => StateT.mk fun st =>
        if st.2.1 i = none then
          (fun u : Vector UInt32 8 =>
            (u, ((st.1.1, st.1.2.cacheQuery i u), Function.update st.2.1 i (some false),
              st.2.2))) <$> ($ᵗ Vector UInt32 8 : ProbComp _)
        else pure (junkS, st)
    | .inr (.inr i) => StateT.mk fun st =>
        if st.2.1 i = some false then pure (some (sec i), openStep pt sec i st)
        else pure (if st.2.1 i = some true then some (sec i) else none, st)⟩

/-- The state of the real handler for a state of the ideal one. -/
noncomputable def mergeO (st : OState I) : OCache × OMarks I := (merge pt sec st.1, st.2.1)

/-- **The bad event**: an opening found the point of its index in the table, or the table holds
the point of a challenged index that is not opened. -/
def BadO (st : OState I) : Prop :=
  st.2.2 = true ∨ ∃ i, st.2.1 i = some false ∧ st.1.1.cache (.blake2s (pt i (sec i))) ≠ none

/-- The answers of the challenges are at the marked indices, and without the flag the table holds
the answer of an opened index at its point. -/
def InvO (st : OState I) : Prop :=
  (∀ i, st.1.2 i ≠ none ↔ st.2.1 i ≠ none) ∧
    ∀ i, st.2.1 i = some true → st.2.2 = true ∨
      st.1.1.cache (.blake2s (pt i (sec i))) = st.1.2 i

theorem realO_run_inl (t : oSpec.Domain) (st : OCache × OMarks I) :
    (realO (Sct := Sct) pt sec (.inl t)).run st =
      (fun z => (z.1, (z.2, st.2))) <$> (ownedRomImpl Bool compSpec t).run st.1 := rfl

theorem realO_run_hid (i : I) (st : OCache × OMarks I) :
    (realO pt sec (.inr (.inl i))).run st =
      if st.2 i = none then
        (fun z => (z.1, (z.2, Function.update st.2 i (some false)))) <$>
          peekS (pt i (sec i)) st.1
      else pure (junkS, st) := rfl

theorem realO_run_open (i : I) (st : OCache × OMarks I) :
    (realO pt sec (.inr (.inr i))).run st =
      if st.2 i = some false then pure (some (sec i), (st.1, Function.update st.2 i (some true)))
      else pure (if st.2 i = some true then some (sec i) else none, st) := rfl

theorem idealO_run_inl (t : oSpec.Domain) (st : OState I) :
    (idealO (Sct := Sct) pt sec (.inl t)).run st =
      (fun z => (z.1, ((z.2, st.1.2), st.2))) <$>
        (ownedRomImpl Bool compSpec t).run st.1.1 := rfl

theorem idealO_run_hid (i : I) (st : OState I) :
    (idealO (Sct := Sct) pt sec (.inr (.inl i))).run st =
      if st.2.1 i = none then
        (fun u : Vector UInt32 8 =>
          (u, ((st.1.1, st.1.2.cacheQuery i u), Function.update st.2.1 i (some false),
            st.2.2))) <$> ($ᵗ Vector UInt32 8 : ProbComp _)
      else pure (junkS, st) := rfl

theorem idealO_run_open (i : I) (st : OState I) :
    (idealO pt sec (.inr (.inr i))).run st =
      if st.2.1 i = some false then pure (some (sec i), openStep pt sec i st)
      else pure (if st.2.1 i = some true then some (sec i) else none, st) := rfl

omit [DecidableEq I] in
/-- The merged table at a point where the answer of a challenge, if any, is the table's. -/
theorem mergeCache_eq_of_agree (c : compSpec.QueryCache) (d : (hidSpec I).QueryCache)
    {x : Security.Compression.Query}
    (hx : ∀ i, x = .blake2s (pt i (sec i)) →
      d i = none ∨ d i = c (.blake2s (pt i (sec i)))) :
    mergeCache pt sec c d x = c x := by
  cases x with
  | blake2s y =>
    change (match hidIdx pt sec y with
      | some i' => (d i').orElse fun _ => c (.blake2s y)
      | none => c (.blake2s y) : Option (Vector UInt32 8)) = _
    cases hi : hidIdx pt sec y with
    | none => rfl
    | some i' =>
      have hy := hidIdx_some hi
      subst hy
      rcases hx i' rfl with h | h
      · simp only [h]
        rfl
      · simp only [h]
        cases c (.blake2s (pt i' (sec i'))) <;> rfl
  | blake2b y => rfl

omit [DecidableEq I] in
/-- Programming the table at the point of a challenged index with its answer leaves the merged
table. -/
theorem mergeCache_program (hinj : ∀ i i', pt i (sec i) = pt i' (sec i') → i = i')
    (c : compSpec.QueryCache) (d : (hidSpec I).QueryCache) (i : I) {v : Vector UInt32 8}
    (hv : d i = some v) :
    mergeCache pt sec (c.cacheQuery (.blake2s (pt i (sec i))) v) d = mergeCache pt sec c d := by
  ext y : 1
  by_cases hy : y = .blake2s (pt i (sec i))
  · subst hy
    rw [mergeCache_hid hinj, mergeCache_hid hinj, hv]
    rfl
  · have e : (c.cacheQuery (.blake2s (pt i (sec i))) v) y = c y := QueryCache.cacheQuery_of_ne _ _ hy
    cases y with
    | blake2s y =>
      change (match hidIdx pt sec y with
        | some i' => (d i').orElse fun _ =>
            (c.cacheQuery (.blake2s (pt i (sec i))) v) (.blake2s y)
        | none => (c.cacheQuery (.blake2s (pt i (sec i))) v) (.blake2s y) :
          Option (Vector UInt32 8)) =
        (match hidIdx pt sec y with
        | some i' => (d i').orElse fun _ => c (.blake2s y)
        | none => c (.blake2s y) : Option (Vector UInt32 8))
      simp only [e]
    | blake2b y => exact e

/-! ## Domination -/

/-- **The ideal handler dominates the real one until `BadO`.** The points of different indices
are different. -/
theorem dominatedO (hinj : ∀ i i' s s', pt i s = pt i' s' → i = i') :
    QueryImpl.DominatedUntilBad (idealO (I := I) pt sec) (realO pt sec) (mergeO pt sec)
      (InvO pt sec) (BadO pt sec) := by
  have hinj' : ∀ i i', pt i (sec i) = pt i' (sec i') → i = i' := fun i i' h => hinj _ _ _ _ h
  refine QueryImpl.DominatedUntilBad.of_evalDistEq_or_bad fun t st hinv hb => ?_
  have hflag : st.2.2 = false := by
    cases h : st.2.2
    · rfl
    · exact absurd (.inl h) hb
  have hmain : ∀ i, st.2.1 i = some false →
      st.1.1.cache (.blake2s (pt i (sec i))) = none := fun i hi => by
    by_contra h
    exact hb (.inr ⟨i, hi, h⟩)
  have hopen : ∀ i, st.2.1 i = some true →
      st.1.1.cache (.blake2s (pt i (sec i))) = st.1.2 i := fun i hi => by
    rcases hinv.2 i hi with h | h
    · rw [hflag] at h
      cases h
    · exact h
  have hd : ∀ i, st.2.1 i = none → st.1.2 i = none := fun i hi => by
    by_contra h
    exact (hinv.1 i).1 h hi
  rcases t with (n | ⟨o, x⟩) | i | i
  · left
    rw [idealO_run_inl, ownedRomImpl_run_inl, realO_run_inl, ownedRomImpl_run_inl]
    simp only [Functor.map_map, mergeO]
    exact EvalDistEq.rfl
  · rw [idealO_run_inl, realO_run_inl]
    simp only [mergeO]
    have hag : ∀ i, x = .blake2s (pt i (sec i)) → st.2.1 i ≠ some false →
        st.1.2 i = none ∨ st.1.2 i = st.1.1.cache (.blake2s (pt i (sec i))) := fun i _ hmk => by
      cases hm : st.2.1 i with
      | none => exact .inl (hd i hm)
      | some b =>
        cases b with
        | false => exact absurd hm hmk
        | true => exact .inr (hopen i hm).symm
    cases hx : st.1.1.cache x with
    | some u =>
      left
      have hnf : ∀ i, x = .blake2s (pt i (sec i)) → st.2.1 i ≠ some false := fun i hi hmk => by
        subst hi
        rw [hmain i hmk] at hx
        cases hx
      have hm : (merge pt sec st.1).cache x = some u := by
        rw [merge]
        change mergeCache pt sec st.1.1.cache st.1.2 x = _
        rw [mergeCache_eq_of_agree pt sec _ _ fun i hi => hag i hi (hnf i hi), hx]
      rw [ownedRomImpl_run_of_some o hx, ownedRomImpl_run_of_some o hm]
      simp only [map_pure]
      exact EvalDistEq.rfl
    | none =>
      by_cases hh : ∃ i, x = .blake2s (pt i (sec i)) ∧ st.2.1 i = some false
      · right
        intro z hz
        obtain ⟨i, rfl, hmk⟩ := hh
        rw [ownedRomImpl_run_of_none o hx, Functor.map_map, support_map] at hz
        obtain ⟨u, -, rfl⟩ := hz
        exact .inr ⟨i, hmk, by simp [OwnedCache.record]⟩
      · left
        have hn : ∀ i, x = .blake2s (pt i (sec i)) → st.1.2 i = none := fun i hi => by
          rcases hag i hi fun hmk => hh ⟨i, hi, hmk⟩ with h | h
          · exact h
          · have hx' : st.1.1.cache (.blake2s (pt i (sec i))) = none := hi ▸ hx
            rw [h]
            exact hx'
        have hm : (merge pt sec st.1).cache x = none := by
          rw [merge]
          change mergeCache pt sec st.1.1.cache st.1.2 x = _
          rw [mergeCache_eq_of_none _ _ hn, hx]
        rw [ownedRomImpl_run_of_none o hx, ownedRomImpl_run_of_none o hm]
        simp only [Functor.map_map, merge, OwnedCache.record,
          mergeCache_cacheQuery_of_none _ _ hn]
        exact EvalDistEq.rfl
  · rw [idealO_run_hid, realO_run_hid]
    simp only [mergeO]
    by_cases hmk : st.2.1 i = none
    · have hdi : st.1.2 i = none := hd i hmk
      simp only [hmk, ↓reduceIte]
      cases hc : st.1.1.cache (.blake2s (pt i (sec i))) with
      | some v =>
        right
        intro z hz
        rw [support_map] at hz
        obtain ⟨u, -, rfl⟩ := hz
        exact .inr ⟨i, by simp, by simp [hc]⟩
      | none =>
        left
        have hm : (merge pt sec st.1).cache (.blake2s (pt i (sec i))) = none := by
          rw [merge]
          change mergeCache pt sec st.1.1.cache st.1.2 _ = _
          rw [mergeCache_hid hinj', hdi]
          exact hc
        rw [peekS_of_none hm]
        simp only [Functor.map_map, merge, mergeCache_cacheQuery_hid hinj']
        exact EvalDistEq.rfl
    · left
      simp only [hmk, ↓reduceIte, map_pure]
      exact EvalDistEq.rfl
  · rw [idealO_run_open, realO_run_open]
    simp only [mergeO]
    by_cases hmk : st.2.1 i = some false
    · simp only [hmk, ↓reduceIte, map_pure]
      left
      have hc := hmain i hmk
      obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.mp ((hinv.1 i).2 (by rw [hmk]; simp))
      have hs : openStep pt sec i st = ((⟨st.1.1.cache.cacheQuery (.blake2s (pt i (sec i))) v,
          st.1.1.log⟩, st.1.2), Function.update st.2.1 i (some true), st.2.2) := by
        rw [openStep, ite_eq_left hc, hv]
        rfl
      rw [hs]
      have hme : merge pt sec (⟨st.1.1.cache.cacheQuery (.blake2s (pt i (sec i))) v,
          st.1.1.log⟩, st.1.2) = merge pt sec st.1 := by
        simp only [merge, mergeCache_program pt sec hinj' _ _ i hv]
      rw [hme]
    · left
      simp only [hmk, ↓reduceIte, map_pure]
      exact EvalDistEq.rfl

/-! ## The invariants of the ideal run -/

theorem preservesInv_invO (hinj : ∀ i i' s s', pt i s = pt i' s' → i = i') :
    QueryImpl.PreservesInv (idealO (I := I) pt sec) (InvO pt sec) := by
  intro t st hinv z hz
  rcases t with t | i | i
  · rw [idealO_run_inl, support_map] at hz
    obtain ⟨y, hy, rfl⟩ := hz
    refine ⟨hinv.1, fun i hi => ?_⟩
    rcases hinv.2 i hi with h | h
    · exact .inl h
    · right
      change y.2.cache (.blake2s (pt i (sec i))) = st.1.2 i
      rcases step_cases t st.1.1 hy with e | ⟨o, x, u, -, hx, e⟩
      · rw [e]
        exact h
      · rw [e]
        change (st.1.1.cache.cacheQuery x u) (.blake2s (pt i (sec i))) = _
        by_cases hxe : Security.Compression.Query.blake2s (pt i (sec i)) = x
        · subst hxe
          have hd : st.1.2 i ≠ none := (hinv.1 i).2 (by rw [hi]; simp)
          rw [hx] at h
          exact absurd h.symm hd
        · rw [QueryCache.cacheQuery_of_ne _ _ hxe]
          exact h
  · rw [idealO_run_hid] at hz
    by_cases hmk : st.2.1 i = none
    · simp only [hmk, ↓reduceIte, support_map] at hz
      obtain ⟨u, -, rfl⟩ := hz
      refine ⟨fun j => ?_, fun j hj => ?_⟩
      · by_cases e : j = i
        · subst e
          simp
        · change (st.1.2.cacheQuery i u) j ≠ none ↔ Function.update st.2.1 i (some false) j ≠ none
          rw [QueryCache.cacheQuery_of_ne _ _ e, Function.update_of_ne e]
          exact hinv.1 j
      · have e : j ≠ i := fun e => by subst e; simp at hj
        change Function.update st.2.1 i (some false) j = some true at hj
        rw [Function.update_of_ne e] at hj
        rcases hinv.2 j hj with h | h
        · exact .inl h
        · right
          change st.1.1.cache (.blake2s (pt j (sec j))) = (st.1.2.cacheQuery i u) j
          rw [QueryCache.cacheQuery_of_ne _ _ e]
          exact h
    · simp only [hmk, ↓reduceIte, support_pure, Set.mem_singleton_iff] at hz
      rw [hz]
      exact hinv
  · rw [idealO_run_open] at hz
    by_cases hmk : st.2.1 i = some false
    · simp only [hmk, ↓reduceIte, support_pure, Set.mem_singleton_iff] at hz
      rw [hz]
      have hmarks : ∀ j, Function.update st.2.1 i (some true) j ≠ none ↔ st.2.1 j ≠ none :=
        fun j => by
          by_cases e : j = i
          · subst e
            simp [hmk]
          · rw [Function.update_of_ne e]
      unfold openStep
      split
      · refine ⟨fun j => (hinv.1 j).trans (hmarks j).symm, fun j hj => ?_⟩
        by_cases e : j = i
        · subst e
          right
          change (st.1.1.cache.cacheQuery (.blake2s (pt j (sec j))) ((st.1.2 j).getD junkS))
            (.blake2s (pt j (sec j))) = st.1.2 j
          obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.mp ((hinv.1 j).2 (by rw [hmk]; simp))
          refine (QueryCache.cacheQuery_self _ _ _).trans ?_
          simp only [hv, Option.getD_some]
          rfl
        · change Function.update st.2.1 i (some true) j = some true at hj
          rw [Function.update_of_ne e] at hj
          rcases hinv.2 j hj with h | h
          · exact .inl h
          · right
            have hne : Security.Compression.Query.blake2s (pt j (sec j)) ≠
                .blake2s (pt i (sec i)) := fun h' =>
              e (hinj _ _ _ _ (Security.Compression.Query.blake2s.inj h'))
            change (st.1.1.cache.cacheQuery (.blake2s (pt i (sec i))) ((st.1.2 i).getD junkS))
              (.blake2s (pt j (sec j))) = st.1.2 j
            exact (QueryCache.cacheQuery_of_ne _ _ hne).trans h
      · exact ⟨fun j => (hinv.1 j).trans (hmarks j).symm, fun j _ => .inl rfl⟩
    · simp only [hmk, ↓reduceIte, support_pure, Set.mem_singleton_iff] at hz
      rw [hz]
      exact hinv

theorem preservesInv_badO :
    QueryImpl.PreservesInv (idealO (I := I) pt sec) (BadO pt sec) := by
  intro t st hb z hz
  rcases t with t | i | i
  · rw [idealO_run_inl, support_map] at hz
    obtain ⟨y, hy, rfl⟩ := hz
    rcases hb with h | ⟨i, hmk, hc⟩
    · exact .inl h
    · refine .inr ⟨i, hmk, ?_⟩
      change y.2.cache (.blake2s (pt i (sec i))) ≠ none
      rcases step_cases t st.1.1 hy with e | ⟨o, x, u, -, -, e⟩
      · rw [e]
        exact hc
      · rw [e]
        exact cacheQueryC_ne_none u hc
  · rw [idealO_run_hid] at hz
    by_cases hmk : st.2.1 i = none
    · simp only [hmk, ↓reduceIte, support_map] at hz
      obtain ⟨u, -, rfl⟩ := hz
      rcases hb with h | ⟨j, hmj, hc⟩
      · exact .inl h
      · have e : j ≠ i := fun e => by subst e; rw [hmk] at hmj; cases hmj
        refine .inr ⟨j, ?_, hc⟩
        change Function.update st.2.1 i (some false) j = some false
        rw [Function.update_of_ne e]
        exact hmj
    · simp only [hmk, ↓reduceIte, support_pure, Set.mem_singleton_iff] at hz
      rw [hz]
      exact hb
  · rw [idealO_run_open] at hz
    by_cases hmk : st.2.1 i = some false
    · simp only [hmk, ↓reduceIte, support_pure, Set.mem_singleton_iff] at hz
      rw [hz]
      unfold openStep
      split
      · rename_i hc0
        rcases hb with h | ⟨j, hmj, hc⟩
        · exact .inl h
        · have e : j ≠ i := fun e => by subst e; exact hc hc0
          refine .inr ⟨j, ?_, cacheQueryC_ne_none _ hc⟩
          change Function.update st.2.1 i (some true) j = some false
          rw [Function.update_of_ne e]
          exact hmj
      · exact .inl rfl
    · simp only [hmk, ↓reduceIte, support_pure, Set.mem_singleton_iff] at hz
      rw [hz]
      exact hb

omit [DecidableEq I] in
theorem invO_init (s : OCache) :
    InvO pt sec (((s, ∅), fun _ => none, false) : OState I) :=
  ⟨fun _ => by simp, fun _ h => by cases h⟩

omit [DecidableEq I] in
theorem mergeO_init (s : OCache) :
    mergeO pt sec (((s, ∅), fun _ => none, false) : OState I) = (s, fun _ => none) := by
  rw [mergeO, merge, mergeCache_empty]

/-- **Real against ideal.** An event of the output and the log with the real challenges and
openings is at most the event with the ideal ones, plus the probability of `BadO` in the ideal
run. -/
theorem prEvent_realO_le (hinj : ∀ i i' s s', pt i s = pt i' s' → i = i') {α : Type}
    (oa : OracleComp (ooSpec I Sct) α) (s : OCache)
    (P : α × List (Bool × Security.Compression.Query) → Prop) :
    Pr{let z ← (simulateQ (realO pt sec) oa).run (s, fun _ => none)}[P (z.1, z.2.1.log)] ≤
      Pr{let z ← (simulateQ (idealO (I := I) pt sec) oa).run ((s, ∅), fun _ => none, false)}[
        P (z.1, z.2.1.1.log)] +
      Pr{let z ← (simulateQ (idealO (I := I) pt sec) oa).run ((s, ∅), fun _ => none, false)}[
        BadO pt sec z.2] := by
  have h := (dominatedO pt sec hinj).prEvent_simulateQ_run_le_map_or_bad
    (preservesInv_invO pt sec hinj) (preservesInv_badO pt sec) oa ((s, ∅), fun _ => none, false)
    (invO_init pt sec s) (fun z => P (z.1, z.2.1.log))
  rw [mergeO_init] at h
  exact h.trans (prEvent_or_le _ _ _)

/-- **Ideal against real**, the reverse direction. -/
theorem prEvent_idealO_le (hinj : ∀ i i' s s', pt i s = pt i' s' → i = i') {α : Type}
    (oa : OracleComp (ooSpec I Sct) α) (s : OCache)
    (P : α × List (Bool × Security.Compression.Query) → Prop) :
    Pr{let z ← (simulateQ (idealO (I := I) pt sec) oa).run ((s, ∅), fun _ => none, false)}[
        P (z.1, z.2.1.1.log)] ≤
      Pr{let z ← (simulateQ (realO pt sec) oa).run (s, fun _ => none)}[P (z.1, z.2.1.log)] +
      Pr{let z ← (simulateQ (idealO (I := I) pt sec) oa).run ((s, ∅), fun _ => none, false)}[
        BadO pt sec z.2] := by
  have h := (dominatedO pt sec hinj).prEvent_simulateQ_run_map_and_not_bad_le
    (preservesInv_invO pt sec hinj) (preservesInv_badO pt sec) oa ((s, ∅), fun _ => none, false)
    (invO_init pt sec s) (fun z => P (z.1, z.2.1.log))
  rw [mergeO_init] at h
  refine (prEvent_mono _ _ (fun z => (P (z.1, z.2.1.1.log) ∧ ¬ BadO pt sec z.2) ∨
    BadO pt sec z.2) fun z hz => ?_).trans ((prEvent_or_le _ _ _).trans (add_le_add h le_rfl))
  by_cases hb : BadO pt sec z.2
  · exact .inr hb
  · exact .inl ⟨hz, hb⟩

end Open

end BonsaiProof.Compression
