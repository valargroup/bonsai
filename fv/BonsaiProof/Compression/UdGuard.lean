import BonsaiProof.Compression.HopUd

/-!
# SM-UD of F with the validity of its first stage as a guard

In the standard model, for a hash family `H` and a set `K` of addresses.

The experiment `smUd` checks at its end that the challenge tweaks are pairwise distinct and that
no collection query has one (`Valid`). Here the check is a guard inside the oracles, on the marks
of `BonsaiProof/Compression/HiddenStep.lean`: a challenge at a marked address of `K` and a
collection query of F at a challenged address of `K` are answered with `junkN`. A guard refuses
a query only when the first stage is no longer valid, so the experiment returns `true` with the
same probability.

- `gStage H K S ans out`: the guarded oracles, with the answer `ans` to a challenge at an
  unmarked address of `K` and `out` to a challenge outside `K`.
- `uStage H K S real`: the oracles of `smUd` with the marks beside them; `map_run_uStage`.
- `step_agree`, `prEvent_guard_eq`: the two agree until the first stage is not valid.
- `prTrue_smUd_eq_guard`: the experiment with the guarded oracles.
- `guardExp`, `prTrue_smUd_eq_guardExp`: for an adversary whose challenges are in `K`.
- `gReal_congr`, `gFresh_evalDistEq_table`: in the real world, the hidden inputs of the
  challenges are the values of a uniform table.
-/

open OracleSpec OracleComp ENNReal

namespace BonsaiProof.Compression

open BonsaiSpec BonsaiSpec.Scheme BonsaiSpec.Security BonsaiSpec.Security.Notions
  BonsaiProof.StandardModel

/-- The record of a first stage of SM-UD of F: the targets and the tweaks of the collection
queries. -/
abbrev UdRec := List (Address × Node) × List Tweak

/-- The oracles of a first stage of SM-UD of F. -/
abbrev udStage := unifSpec + ((Address →ₒ Node) + (Notions.Query →ₒ Node))

/-- The tweaks of the targets. -/
def tgTweaks (l : List (Address × Node)) : List Tweak := l.map fun t => (Role.F, t.1)

theorem valid_false_append {l c l' c' : List Tweak} (h : Valid l c = false) :
    Valid (l ++ l') (c ++ c') = false := by
  simp only [Valid, decide_eq_false_iff_not, not_and, not_forall] at h ⊢
  intro hnd
  obtain ⟨t, ht, hc⟩ := h (List.Nodup.of_append_left hnd)
  exact ⟨t, List.mem_append_left _ ht, fun hn => hc fun hm => hn (List.mem_append_left _ hm)⟩

theorem valid_false_of_dup {l c : List Tweak} {t : Tweak} (h : t ∈ l) :
    Valid (l ++ [t]) c = false := by
  simp only [Valid, decide_eq_false_iff_not, not_and]
  intro hnd
  exact absurd rfl ((List.nodup_append.mp hnd).2.2 t h t (List.mem_singleton_self t))

theorem valid_false_of_mem {l c : List Tweak} {t : Tweak} (h : t ∈ l) (hc : t ∈ c) :
    Valid l c = false := by
  simp only [Valid, decide_eq_false_iff_not, not_and, not_forall]
  exact fun _ => ⟨t, h, fun hn => hn hc⟩

section Guard

variable (H : Hashes Id) (K : Address → Prop) [DecidablePred K] (S : Node)

/-- An address as an address of `K`. -/
def kAddr (a : Address) : Option (KAddr K) := if h : K a then some ⟨a, h⟩ else none

/-- The address of a collection query of F at an address of `K`. -/
def kOf : Notions.Query → Option (KAddr K)
  | .F a _ => kAddr K a
  | _ => none

variable {K} in
theorem kAddr_some {a : Address} {A : KAddr K} (h : kAddr K a = some A) : A.1 = a := by
  unfold kAddr at h
  split_ifs at h
  rw [← Option.some.inj h]

variable {K} in
theorem kOf_some {q : Notions.Query} {A : KAddr K} (h : kOf K q = some A) :
    q.tweak = (Role.F, A.1) := by
  cases q with
  | F a x => rw [kAddr_some (a := a) h]; rfl
  | G a V c => cases h
  | H a L R => cases h
  | T a X => cases h

/-- The state of the guarded oracles: the record and the marks. -/
abbrev GuardState := UdRec × Marks (KAddr K)

/-- A guarded challenge. -/
def gChal (ans : KAddr K → ProbComp Node) (out : Address → ProbComp Node) (a : Address) :
    StateT (GuardState K) ProbComp Node :=
  StateT.mk fun s =>
    match kAddr K a with
    | some A =>
      if s.2 A = none then
        (fun y => (y, ((s.1.1 ++ [(a, y)], s.1.2), Function.update s.2 A (some true)))) <$> ans A
      else pure (junkN, ((s.1.1 ++ [(a, junkN)], s.1.2), s.2))
    | none => (fun y => (y, ((s.1.1 ++ [(a, y)], s.1.2), s.2))) <$> out a

/-- A guarded collection query. -/
def gColl (q : Notions.Query) : StateT (GuardState K) ProbComp Node :=
  StateT.mk fun s =>
    match kOf K q with
    | some A =>
      if s.2 A = some true then pure (junkN, ((s.1.1, s.1.2 ++ [q.tweak]), s.2))
      else pure (q.eval H S, ((s.1.1, s.1.2 ++ [q.tweak]), Function.update s.2 A (some false)))
    | none => pure (q.eval H S, ((s.1.1, s.1.2 ++ [q.tweak]), s.2))

/-- **The guarded oracles.** -/
def gStage (ans : KAddr K → ProbComp Node) (out : Address → ProbComp Node) :
    QueryImpl udStage (StateT (GuardState K) ProbComp) :=
  ⟨fun t => match t with
    | .inl n => StateT.mk fun s => (fun u => (u, s)) <$> (liftM (unifSpec.query n) : ProbComp _)
    | .inr (.inl a) => gChal K ans out a
    | .inr (.inr q) => gColl H K S q⟩

theorem gStage_chal (ans : KAddr K → ProbComp Node) (out : Address → ProbComp Node)
    (a : Address) : gStage H K S ans out (.inr (.inl a)) = gChal K ans out a := rfl

theorem gStage_coll (ans : KAddr K → ProbComp Node) (out : Address → ProbComp Node)
    (q : Notions.Query) : gStage H K S ans out (.inr (.inr q)) = gColl H K S q := rfl

/-- The marks after a challenge. -/
def markC (m : Marks (KAddr K)) (a : Address) : Marks (KAddr K) :=
  match kAddr K a with
  | some A => if m A = none then Function.update m A (some true) else m
  | none => m

/-- The marks after a collection query. -/
def markP (m : Marks (KAddr K)) (q : Notions.Query) : Marks (KAddr K) :=
  match kOf K q with
  | some A => if m A = some true then m else Function.update m A (some false)
  | none => m

/-- The answer of the challenge oracle of SM-UD. -/
def udAns (real : Bool) (a : Address) : ProbComp Node :=
  if real then (fun x => (H.F S a x).run) <$> ($ᵗ Node) else ($ᵗ Node)

/-- **The oracles of `smUd` with the marks beside them.** -/
def uStage (real : Bool) : QueryImpl udStage (StateT (GuardState K) ProbComp) :=
  ⟨fun t => match t with
    | .inl n => StateT.mk fun s => (fun u => (u, s)) <$> (liftM (unifSpec.query n) : ProbComp _)
    | .inr (.inl a) => StateT.mk fun s =>
        (fun y : Node => (y, ((s.1.1 ++ [(a, y)], s.1.2), markC K s.2 a))) <$>
          udAns H S real a
    | .inr (.inr q) => StateT.mk fun s =>
        pure (q.eval H S, ((s.1.1, s.1.2 ++ [q.tweak]), markP K s.2 q))⟩

/-- Without the marks, `uStage` is the oracles of `smUd`. -/
theorem map_run_uStage (real : Bool) {α : Type} (oa : OracleComp udStage α) (s : GuardState K) :
    Prod.map id Prod.fst <$> (simulateQ (uStage H K S real) oa).run s =
      (simulateQ (stageOracles (udChallenge (memberF H) S real) (collection H) S) oa).run
        s.1 := by
  refine OracleComp.map_run_simulateQ_eq_of_query_map_eq _ _ Prod.fst (fun t s => ?_) oa s
  rcases t with n | a | q
  · simp [uStage, stageOracles]
  · cases real <;> simp [uStage, udAns, stageOracles, udChallenge, record, memberF]
  · simp [uStage, stageOracles, collectionOracle, collection]

/-! ## Agreement until the first stage is not valid -/

variable {K}

/-- The first stage is not valid. -/
def UBad (s : GuardState K) : Prop := Valid (tgTweaks s.1.1) s.1.2 = false

/-- The marks are those of the record: a challenged address has a target, and an address of a
public evaluation has a collection query. -/
def MInv (s : GuardState K) : Prop :=
  ∀ A : KAddr K, (s.2 A = some true → ((Role.F, A.1) : Tweak) ∈ tgTweaks s.1.1) ∧
    (s.2 A = some false → ((Role.F, A.1) : Tweak) ∈ s.1.2)

/-- A step extends the record, keeps the marks that are set, and sets a mark only with an entry
of the record. -/
def StepOk (s z : GuardState K) : Prop :=
  (∃ l' c', z.1 = (s.1.1 ++ l', s.1.2 ++ c')) ∧
  (∀ A : KAddr K, s.2 A ≠ none → z.2 A ≠ none) ∧
  ∀ A : KAddr K, (z.2 A = some true → s.2 A = some true ∨ ((Role.F, A.1) : Tweak) ∈ tgTweaks z.1.1) ∧
    (z.2 A = some false → s.2 A = some false ∨ ((Role.F, A.1) : Tweak) ∈ z.1.2)

omit [DecidablePred K] in
theorem StepOk.rfl' (s : GuardState K) (l' : List (Address × Node)) (c' : List Tweak) :
    StepOk s ((s.1.1 ++ l', s.1.2 ++ c'), s.2) :=
  ⟨⟨l', c', rfl⟩, fun _ h => h, fun _ => ⟨fun h => .inl h, fun h => .inl h⟩⟩

omit [DecidablePred K] in
theorem StepOk.refl (s : GuardState K) : StepOk s s := by
  simpa using StepOk.rfl' s [] []

omit [DecidablePred K] in
theorem StepOk.target (s : GuardState K) (a : Address) (y : Node) :
    StepOk s ((s.1.1 ++ [(a, y)], s.1.2), s.2) := by
  simpa using StepOk.rfl' s [(a, y)] []

omit [DecidablePred K] in
theorem StepOk.coll (s : GuardState K) (t : Tweak) :
    StepOk s ((s.1.1, s.1.2 ++ [t]), s.2) := by
  simpa using StepOk.rfl' s [] [t]

omit [DecidablePred K] in
theorem StepOk.mInv {s z : GuardState K} (h : StepOk s z) (hs : MInv s) : MInv z := by
  obtain ⟨⟨l', c', e⟩, -, h3⟩ := h
  intro A
  refine ⟨fun hA => ?_, fun hA => ?_⟩
  · rcases (h3 A).1 hA with h | h
    · have := (hs A).1 h
      rw [e]
      simp only [tgTweaks, List.map_append, List.mem_append] at this ⊢
      exact .inl this
    · exact h
  · rcases (h3 A).2 hA with h | h
    · have := (hs A).2 h
      rw [e]
      exact List.mem_append_left _ this
    · exact h

omit [DecidablePred K] in
theorem StepOk.uBad {s z : GuardState K} (h : StepOk s z) (hs : UBad s) : UBad z := by
  obtain ⟨⟨l', c', e⟩, -, -⟩ := h
  unfold UBad at hs ⊢
  rw [e]
  simp only [tgTweaks, List.map_append]
  exact valid_false_append hs

theorem tgTweaks_append (l : List (Address × Node)) (a : Address) (y : Node) :
    tgTweaks (l ++ [(a, y)]) = tgTweaks l ++ [(Role.F, a)] := by
  simp [tgTweaks]

/-- A step of the guarded oracles. -/
theorem gStage_stepOk (ans : KAddr K → ProbComp Node) (out : Address → ProbComp Node)
    (t : udStage.Domain) (s : GuardState K) {z : udStage.Range t × GuardState K}
    (hz : z ∈ support ((gStage H K S ans out t).run s)) : StepOk s z.2 := by
  rcases t with n | a | q
  · simp only [gStage, StateT.run_mk, support_map, Set.mem_image] at hz
    obtain ⟨u, -, rfl⟩ := hz
    exact StepOk.refl s
  · change z ∈ support ((gChal K ans out a).run s) at hz
    unfold gChal at hz
    simp only [StateT.run_mk] at hz
    cases hk : kAddr K a with
    | none =>
      simp only [hk, support_map, Set.mem_image] at hz
      obtain ⟨y, -, rfl⟩ := hz
      exact StepOk.target s a y
    | some A =>
      simp only [hk] at hz
      split_ifs at hz with hm
      · simp only [support_map, Set.mem_image] at hz
        obtain ⟨y, -, rfl⟩ := hz
        refine ⟨⟨[(a, y)], [], by simp⟩, fun B hB => ?_, fun B => ⟨fun hB => ?_, fun hB => ?_⟩⟩
        · by_cases e : B = A
          · subst e
            simp
          · simpa [Function.update_of_ne e] using hB
        · by_cases e : B = A
          · subst e
            right
            rw [tgTweaks_append, kAddr_some hk]
            simp
          · left
            simpa [Function.update_of_ne e] using hB
        · by_cases e : B = A
          · subst e
            simp at hB
          · left
            simpa [Function.update_of_ne e] using hB
      · simp only [support_pure, Set.mem_singleton_iff] at hz
        subst hz
        exact StepOk.target s a junkN
  · change z ∈ support ((gColl H K S q).run s) at hz
    unfold gColl at hz
    simp only [StateT.run_mk] at hz
    cases hk : kOf K q with
    | none =>
      simp only [hk, support_pure, Set.mem_singleton_iff] at hz
      subst hz
      exact StepOk.coll s q.tweak
    | some A =>
      simp only [hk] at hz
      split_ifs at hz with hm
      · simp only [support_pure, Set.mem_singleton_iff] at hz
        subst hz
        exact StepOk.coll s q.tweak
      · simp only [support_pure, Set.mem_singleton_iff] at hz
        subst hz
        refine ⟨⟨[], [q.tweak], by simp⟩, fun B hB => ?_, fun B => ⟨fun hB => ?_, fun hB => ?_⟩⟩
        · by_cases e : B = A
          · subst e
            simp
          · simpa [Function.update_of_ne e] using hB
        · by_cases e : B = A
          · subst e
            simp at hB
          · left
            simpa [Function.update_of_ne e] using hB
        · by_cases e : B = A
          · subst e
            right
            rw [kOf_some hk]
            simp
          · left
            simpa [Function.update_of_ne e] using hB

/-- A step of the oracles of `smUd` with the marks. -/
theorem uStage_stepOk (real : Bool) (t : udStage.Domain) (s : GuardState K)
    {z : udStage.Range t × GuardState K} (hz : z ∈ support ((uStage H K S real t).run s)) :
    StepOk s z.2 := by
  rcases t with n | a | q
  · simp only [uStage, StateT.run_mk, support_map, Set.mem_image] at hz
    obtain ⟨u, -, rfl⟩ := hz
    exact StepOk.refl s
  · simp only [uStage, StateT.run_mk, support_map, Set.mem_image] at hz
    obtain ⟨y, -, rfl⟩ := hz
    unfold markC
    cases hk : kAddr K a with
    | none => exact StepOk.target s a y
    | some A =>
      simp only
      split_ifs with hm
      · refine ⟨⟨[(a, y)], [], by simp⟩, fun B hB => ?_, fun B => ⟨fun hB => ?_, fun hB => ?_⟩⟩
        · by_cases e : B = A
          · subst e
            simp
          · simpa [Function.update_of_ne e] using hB
        · by_cases e : B = A
          · subst e
            right
            rw [tgTweaks_append, kAddr_some hk]
            simp
          · left
            simpa [Function.update_of_ne e] using hB
        · by_cases e : B = A
          · subst e
            simp at hB
          · left
            simpa [Function.update_of_ne e] using hB
      · exact StepOk.target s a y
  · simp only [uStage, StateT.run_mk, support_pure, Set.mem_singleton_iff] at hz
    subst hz
    unfold markP
    cases hk : kOf K q with
    | none => exact StepOk.coll s q.tweak
    | some A =>
      simp only
      split_ifs with hm
      · exact StepOk.coll s q.tweak
      · refine ⟨⟨[], [q.tweak], by simp⟩, fun B hB => ?_, fun B => ⟨fun hB => ?_, fun hB => ?_⟩⟩
        · by_cases e : B = A
          · subst e
            simp
          · simpa [Function.update_of_ne e] using hB
        · by_cases e : B = A
          · subst e
            simp at hB
          · left
            simpa [Function.update_of_ne e] using hB
        · by_cases e : B = A
          · subst e
            right
            rw [kOf_some hk]
            simp
          · left
            simpa [Function.update_of_ne e] using hB

/-- **One step.** From a valid first stage with the marks of its record, the oracles of `smUd`
and the guarded oracles take the same step, or both end the validity. -/
theorem step_agree (real : Bool) (t : udStage.Domain) (s : GuardState K) (hinv : MInv s) :
    (uStage H K S real t).run s =
        (gStage H K S (fun A => udAns H S real A.1) (udAns H S real) t).run s ∨
      ((∀ z ∈ support ((uStage H K S real t).run s), UBad z.2) ∧
        ∀ z ∈ support ((gStage H K S (fun A => udAns H S real A.1) (udAns H S real) t).run s),
          UBad z.2) := by
  rcases t with n | a | q
  · exact .inl rfl
  · cases hk : kAddr K a with
    | none =>
      left
      change _ = (gChal K _ _ a).run s
      simp [uStage, gChal, markC, hk]
    | some A =>
      by_cases hm : s.2 A = none
      · left
        change _ = (gChal K _ _ a).run s
        simp [uStage, gChal, markC, hk, hm, kAddr_some hk]
      · right
        have hbad : ∀ y : Node, Valid (tgTweaks (s.1.1 ++ [(a, y)])) s.1.2 = false := fun y => by
          rw [tgTweaks_append, ← kAddr_some hk]
          cases hA : s.2 A with
          | none => exact absurd hA hm
          | some b =>
            cases b with
            | true => exact valid_false_of_dup ((hinv A).1 hA)
            | false =>
              exact valid_false_of_mem (List.mem_append_right _ (List.mem_singleton_self _))
                ((hinv A).2 hA)
        refine ⟨fun z hz => ?_, fun z hz => ?_⟩
        · simp only [uStage, StateT.run_mk, support_map, Set.mem_image] at hz
          obtain ⟨y, -, rfl⟩ := hz
          exact hbad y
        · change z ∈ support ((gChal K _ _ a).run s) at hz
          simp only [gChal, StateT.run_mk, hk, hm, ↓reduceIte, support_pure,
            Set.mem_singleton_iff] at hz
          subst hz
          exact hbad junkN
  · cases hk : kOf K q with
    | none =>
      left
      change _ = (gColl H K S q).run s
      simp [uStage, gColl, markP, hk]
    | some A =>
      by_cases hm : s.2 A = some true
      · right
        have hbad : Valid (tgTweaks s.1.1) (s.1.2 ++ [q.tweak]) = false := by
          rw [kOf_some hk]
          exact valid_false_of_mem ((hinv A).1 hm)
            (List.mem_append_right _ (List.mem_singleton_self _))
        refine ⟨fun z hz => ?_, fun z hz => ?_⟩
        · simp only [uStage, StateT.run_mk, support_pure, Set.mem_singleton_iff] at hz
          subst hz
          exact hbad
        · change z ∈ support ((gColl H K S q).run s) at hz
          simp only [gColl, StateT.run_mk, hk, hm, ↓reduceIte, support_pure,
            Set.mem_singleton_iff] at hz
          subst hz
          exact hbad
      · left
        change _ = (gColl H K S q).run s
        simp [uStage, gColl, markP, hk, hm]

theorem preservesInv_uStage_mInv (real : Bool) :
    QueryImpl.PreservesInv (uStage H K S real) (MInv (K := K)) :=
  fun t s hs _ hz => (uStage_stepOk H S real t s hz).mInv hs

theorem preservesInv_uStage_uBad (real : Bool) :
    QueryImpl.PreservesInv (uStage H K S real) (UBad (K := K)) :=
  fun t s hs _ hz => (uStage_stepOk H S real t s hz).uBad hs

theorem preservesInv_gStage_mInv (ans : KAddr K → ProbComp Node) (out : Address → ProbComp Node) :
    QueryImpl.PreservesInv (gStage H K S ans out) (MInv (K := K)) :=
  fun t s hs _ hz => (gStage_stepOk H S ans out t s hz).mInv hs

theorem preservesInv_gStage_uBad (ans : KAddr K → ProbComp Node) (out : Address → ProbComp Node) :
    QueryImpl.PreservesInv (gStage H K S ans out) (UBad (K := K)) :=
  fun t s hs _ hz => (gStage_stepOk H S ans out t s hz).uBad hs

/-- **Runs.** An event of a run with a valid first stage has the same probability with the
oracles of `smUd` and with the guarded oracles. -/
theorem prEvent_guard_eq (real : Bool) {α : Type} (oa : OracleComp udStage α) (s : GuardState K)
    (hs : MInv s) (P : α × GuardState K → Prop) :
    Pr{let z ← (simulateQ (uStage H K S real) oa).run s}[P z ∧ ¬ UBad z.2] =
      Pr{let z ← (simulateQ (gStage H K S (fun A => udAns H S real A.1)
        (udAns H S real)) oa).run s}[P z ∧ ¬ UBad z.2] := by
  have h₁ : QueryImpl.DominatedUntilBad (uStage H K S real)
      (gStage H K S (fun A => udAns H S real A.1) (udAns H S real)) id MInv UBad :=
    QueryImpl.DominatedUntilBad.of_evalDistEq_or_bad fun t s hi hb => by
      rcases step_agree H S real t s hi with e | ⟨h, -⟩
      · left
        change id <$> _ =ᵈ (gStage H K S (fun A => udAns H S real A.1) (udAns H S real) t).run s
        rw [id_map, e]
      · exact .inr h
  have h₂ : QueryImpl.DominatedUntilBad
      (gStage H K S (fun A => udAns H S real A.1) (udAns H S real)) (uStage H K S real) id
      MInv UBad :=
    QueryImpl.DominatedUntilBad.of_evalDistEq_or_bad fun t s hi hb => by
      rcases step_agree H S real t s hi with e | ⟨-, h⟩
      · left
        change id <$> _ =ᵈ (uStage H K S real t).run s
        rw [id_map, e]
      · exact .inr h
  refine le_antisymm ?_ ?_
  · have h := h₁.prEvent_simulateQ_run_map_and_not_bad_le (preservesInv_uStage_mInv H S real)
      (preservesInv_uStage_uBad H S real) oa s hs fun z => P z ∧ ¬ UBad z.2
    refine le_trans (prEvent_mono _ _ _ fun z hz => ?_) h
    exact ⟨hz, hz.2⟩
  · have h := h₂.prEvent_simulateQ_run_map_and_not_bad_le (preservesInv_gStage_mInv H S _ _)
      (preservesInv_gStage_uBad H S _ _) oa s hs fun z => P z ∧ ¬ UBad z.2
    refine le_trans (prEvent_mono _ _ _ fun z hz => ?_) h
    exact ⟨hz, hz.2⟩

/-- An event of a continuation after two runs that agree on a part of their outcomes, when the
event needs that part. -/
theorem prEvent_bind_eq_of_agree {α β : Type} (X₁ X₂ : ProbComp α) (G : α → Prop)
    (κ : α → ProbComp β) (p : β → Prop)
    (h : ∀ P : α → Prop, Pr{let z ← X₁}[P z ∧ G z] = Pr{let z ← X₂}[P z ∧ G z])
    (hE : ∀ z, ¬ G z → Pr{let b ← κ z}[p b] = 0) :
    Pr{let b ← X₁ >>= κ}[p b] = Pr{let b ← X₂ >>= κ}[p b] := by
  rw [prEvent_bind_eq_tsum, prEvent_bind_eq_tsum]
  refine tsum_congr fun z => ?_
  by_cases hz : G z
  · congr 1
    have e : ∀ X : ProbComp α, Pr{let u ← X}[u = z] = Pr{let u ← X}[u = z ∧ G u] := fun X =>
      prEvent_congr _ _ _ fun u => ⟨fun hu => ⟨hu, hu ▸ hz⟩, fun hu => hu.1⟩
    rw [e X₁, e X₂, h fun u => u = z]
  · rw [hE z hz, mul_zero, mul_zero]

/-! ## The experiment -/

omit [DecidablePred K] in
theorem mInv_init : MInv ((([], []), fun _ => none) : GuardState K) :=
  fun _ => ⟨fun h => (nomatch h), fun h => (nomatch h)⟩

/-- The experiment of SM-UD with the first-stage oracles `stage` on the record and the marks. -/
def guardRun (stage : Node → QueryImpl udStage (StateT (GuardState K) ProbComp))
    (adv : UdAdversary Node Notions.Query Address Node) : ProbComp Bool := do
  let S ← ($ᵗ Node : ProbComp Node)
  let z ← (simulateQ (stage S) adv.pick).run (([], []), fun _ => none)
  let bit ← adv.distinguish z.2.1.1 z.1 S
  pure (bit && Valid (tgTweaks z.2.1.1) z.2.1.2)

/-- `smUd` is the experiment with its oracles and the marks beside them. -/
theorem smUd_eq_guardRun (real : Bool) (adv : UdAdversary Node Notions.Query Address Node) :
    smUd (collection H) (memberF H) real adv = guardRun (fun S => uStage H K S real) adv := by
  unfold smUd guardRun
  refine bind_congr fun S => ?_
  rw [← map_run_uStage H K S real adv.pick (([], []), fun _ => none), bind_map_left]
  rfl

/-- **`smUd` with the guarded oracles.** -/
theorem prTrue_smUd_eq_guard (real : Bool) (adv : UdAdversary Node Notions.Query Address Node) :
    Pr{let b ← smUd (collection H) (memberF H) real adv}[b = true] =
      Pr{let b ← guardRun (fun S =>
        gStage H K S (fun A => udAns H S real A.1) (udAns H S real)) adv}[b = true] := by
  rw [smUd_eq_guardRun (K := K)]
  unfold guardRun
  rw [prEvent_bind_eq_tsum, prEvent_bind_eq_tsum]
  refine tsum_congr fun S => congrArg _ ?_
  refine prEvent_bind_eq_of_agree _ _ (fun z => ¬ UBad z.2) _ _
    (fun P => prEvent_guard_eq H S real adv.pick _ mInv_init P) fun z hz => ?_
  refine prEvent_eq_zero_of_forall_mem_support _ _ fun b hb hbt => hz ?_
  rw [support_bind] at hb
  simp only [Set.mem_iUnion, support_pure, Set.mem_singleton_iff] at hb
  obtain ⟨bit, -, rfl⟩ := hb
  intro hbad
  rw [show Valid (tgTweaks z.2.1.1) z.2.1.2 = false from hbad, Bool.and_false] at hbt
  cases hbt

/-- The challenges of a first stage are at addresses of `K`. -/
def InK (K : Address → Prop) : udStage.Domain → Prop := fun t => ∀ a, t = .inr (.inl a) → K a

/-- The guarded oracles of the world `real`, with the zero node for a challenge outside `K`. -/
def gWorld (real : Bool) : QueryImpl udStage (StateT (GuardState K) ProbComp) :=
  gStage H K S (fun A => udAns H S real A.1) fun _ => pure zeroNode

/-- **`smUd` with the guarded oracles, for a first stage whose challenges are in `K`.** -/
theorem prTrue_smUd_eq_guardExp (real : Bool) (adv : UdAdversary Node Notions.Query Address Node)
    (hK : AllQueriesSatisfy adv.pick (InK K)) :
    Pr{let b ← smUd (collection H) (memberF H) real adv}[b = true] =
      Pr{let b ← guardRun (fun S => gWorld H S real (K := K)) adv}[b = true] := by
  rw [prTrue_smUd_eq_guard (K := K)]
  have e : ∀ S, simulateQ (gStage H K S (fun A => udAns H S real A.1) (udAns H S real)) adv.pick =
      simulateQ (gWorld H S real (K := K)) adv.pick := fun S =>
    hK.simulateQ_eq_of_query_eq fun t ht => by
      rcases t with n | a | q
      · rfl
      · have hk : kAddr K a = some ⟨a, ht a rfl⟩ := by
          simp only [kAddr, ht a rfl, ↓reduceDIte]
        rw [gWorld, gStage_chal, gStage_chal]
        unfold gChal
        simp only [hk]
      · rfl
  unfold guardRun
  simp only [e]

/-! ## The hidden inputs as a table -/

/-- The guarded oracles of the real world with the hidden inputs of the table `T`. -/
def gReal (T : Address → Node) : QueryImpl udStage (StateT (GuardState K) ProbComp) :=
  gStage H K S (fun A => pure (H.F S A.1 (T A.1)).run) fun _ => pure zeroNode

/-- A step of the real world: a challenge at an unmarked address of `K`, or a step that does not
use a hidden input. -/
theorem gReal_step (t : udStage.Domain) (s : GuardState K) :
    (∃ (a : Address) (A : KAddr K) (_ : t = .inr (.inl a)), A.1 = a ∧ s.2 A = none ∧
      (∀ T, (gReal H S T (.inr (.inl a))).run s = pure ((H.F S a (T a)).run,
        ((s.1.1 ++ [(a, (H.F S a (T a)).run)], s.1.2), Function.update s.2 A (some true)))) ∧
      (gWorld H S true (.inr (.inl a))).run s =
        (fun x : Node => ((H.F S a x).run, ((s.1.1 ++ [(a, (H.F S a x).run)], s.1.2),
          Function.update s.2 A (some true)))) <$> ($ᵗ Node : ProbComp Node)) ∨
    ∀ T, (gReal H S T t).run s = (gWorld H S true (K := K) t).run s := by
  rcases t with n | a | q
  · exact .inr fun _ => rfl
  · cases hk : kAddr K a with
    | none =>
      right
      intro T
      rw [gReal, gWorld, gStage_chal, gStage_chal]
      simp [gChal, hk]
    | some A =>
      by_cases hm : s.2 A = none
      · left
        refine ⟨a, A, rfl, kAddr_some hk, hm, fun T => ?_, ?_⟩
        · rw [gReal, gStage_chal]
          simp [gChal, hk, hm, kAddr_some hk]
        · rw [gWorld, gStage_chal]
          simp [gChal, hk, hm, kAddr_some hk, udAns]
      · right
        intro T
        rw [gReal, gWorld, gStage_chal, gStage_chal]
        simp [gChal, hk, hm]
  · exact .inr fun _ => rfl

/-- **The run of the real world does not read the table at a marked address.** -/
theorem gReal_congr {α : Type} (oa : OracleComp udStage α) :
    ∀ (T T' : Address → Node) (s : GuardState K),
      (∀ A : KAddr K, s.2 A = none → T A.1 = T' A.1) →
      (simulateQ (gReal H S T) oa).run s = (simulateQ (gReal H S T') oa).run s := by
  induction oa using OracleComp.inductionOn with
  | pure a => intro T T' s _; rfl
  | query_bind t k ih =>
    intro T T' s h
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
    have e : (gReal H S T t).run s = (gReal H S T' t).run s := by
      rcases gReal_step H S t s with ⟨a, A, rfl, hA, hm, hT, -⟩ | hT
      · rw [hT T, hT T', ← hA, h A hm]
      · rw [hT T, hT T']
    rw [e]
    refine bind_congr_of_forall_mem_support _ fun z hz => ih z.1 T T' z.2 fun A hA => h A ?_
    by_contra hn
    exact (gStage_stepOk H S _ _ t s hz).2.1 A hn hA

/-- **The hidden inputs of the challenges are the values of a uniform table.** A run of the
guarded oracles of the real world, followed by any continuation, has the distribution of the run
with the hidden inputs of a uniform table. -/
theorem gFresh_evalDistEq_table {α β : Type} (cont : α × GuardState K → ProbComp β)
    (oa : OracleComp udStage α) :
    ∀ s : GuardState K, ((simulateQ (gWorld H S true) oa).run s >>= cont) =ᵈ
      (($ᵗ (Address → Node) : ProbComp _) >>= fun T =>
        (simulateQ (gReal H S T) oa).run s >>= cont) := by
  induction oa using OracleComp.inductionOn with
  | pure a =>
    intro s
    simp only [simulateQ_pure, StateT.run_pure, pure_bind]
    exact (OracleComp.EvalDistEq.bind_const _ _).symm
  | query_bind t k ih =>
    intro s
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, bind_assoc]
    refine (EvalDistEq.bind_right _ fun y : _ × GuardState K => ih y.1 y.2).trans ?_
    rcases gReal_step H S t s with ⟨a, A, rfl, hA, hm, hT, hW⟩ | hT
    · rw [hW, bind_map_left]
      simp only [hT, pure_bind]
      have h := update_evalDistEq (R := Node) a fun T : Address → Node =>
        (simulateQ (gReal H S T) (k (H.F S a (T a)).run)).run
          ((s.1.1 ++ [(a, (H.F S a (T a)).run)], s.1.2), Function.update s.2 A (some true)) >>=
            cont
      simp only [Function.update_self] at h
      refine (EvalDistEq.bind_right _ fun x => EvalDistEq.bind_right _ fun T => ?_).trans h
      rw [gReal_congr H S _ (Function.update T a x) T]
      intro B hB
      have hne : B ≠ A := fun e => by
        subst e
        simp at hB
      exact Function.update_of_ne (fun e => hne (Subtype.ext (e.trans hA.symm))) _ _
    · refine (OracleComp.EvalDistEq.bind_bind_swap _ _ _).trans ?_
      simp only [hT]
      exact EvalDistEq.rfl

end Guard

end BonsaiProof.Compression
