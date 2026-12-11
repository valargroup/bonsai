import BonsaiProof.ROM.ProbLemmas
import VCVio.OracleComp.SimSemantics.StateT.UntilBad

/-!
# Stopping a handler, and observations that are fixed from a stopping state on

Generic lemmas for the shared-budget finish with the query keyed by SK.prf on the shared budget,
independent of Bonsai.

**The stopped handler.** `stopAt so B` answers like `so` from a state without `B`, and from a
state with `B` it answers with a default value and leaves the state.

- `prEvent_and_not_le_stopAt`: an event of a run of `so` that ends in a state without `B` is at
  most the event in the run of `stopAt so B`.
- `map_run_stopAt_evalDistEq`: an observation of the state that `so` keeps fixed from a state with
  `B` on has the same law at the end of the two runs.
- `exists_run_of_stopAt`: the final state of a run of `stopAt so B` is below the final state of
  some run of `so`, for a preorder in which the steps of `so` ascend.

**Two handlers that agree until a stopping state.**
`map_run_simulateQ_evalDistEq_of_eq_or_stopped` extends VCVio's
`OracleComp.map_run_simulateQ_evalDistEq_of_eq_until_stopped` to handlers that may differ on the
step that reaches a stopping state, when that step gives the observation one value under both.

**Expectations.** `tsum_prEvent_mul_congr_of_evalDistEq` (equal laws give equal expectations),
`prEvent_bind_le_tsum_bind` (a bound of an event by an expectation, after a first stage),
`prEvent_bind_le_bind` (a bound between two events, after a first stage),
`tsum_prEvent_mul_le_tsum_of_support` and `tsum_prEvent_mul_congr_of_support` (monotonicity and
congruence on the reachable outputs) and `tsum_mul_tsum_mul_comm` (two weighted sums
exchanged).
-/

open OracleSpec OracleComp ENNReal

namespace BonsaiProof.ROM

/-! ## Expectations -/

section Expect

variable {α β γ : Type}

/-- Two functionals of two computations with the same law have the same expectation of every
weight. -/
theorem tsum_prEvent_mul_congr_of_evalDistEq {mx : ProbComp α} {my : ProbComp β} {f : α → γ}
    {g : β → γ} (h : f <$> mx =ᵈ g <$> my) (φ : γ → ℝ≥0∞) :
    ∑' x, Pr{let u ← mx}[u = x] * φ (f x) = ∑' y, Pr{let u ← my}[u = y] * φ (g y) := by
  rw [← tsum_prEvent_map_mul mx f φ, ← tsum_prEvent_map_mul my g φ]
  exact tsum_congr fun v => congrArg (· * φ v) (h.prEvent_eq fun u => u = v)

/-- A functional that is at most another on the reachable outputs has at most its expectation. -/
theorem tsum_prEvent_mul_le_tsum_of_support (mx : ProbComp α) {f g : α → ℝ≥0∞}
    (h : ∀ x ∈ support mx, f x ≤ g x) :
    ∑' x, Pr{let u ← mx}[u = x] * f x ≤ ∑' x, Pr{let u ← mx}[u = x] * g x := by
  refine tsum_le_tsum fun x => ?_
  by_cases hx : x ∈ support mx
  · exact mul_le_mul_right (h x hx) _
  · simp [prEvent_eq_zero_of_not_mem_support mx hx]

/-- Two functionals that agree on the reachable outputs have the same expectation. -/
theorem tsum_prEvent_mul_congr_of_support (mx : ProbComp α) {f g : α → ℝ≥0∞}
    (h : ∀ x ∈ support mx, f x = g x) :
    ∑' x, Pr{let u ← mx}[u = x] * f x = ∑' x, Pr{let u ← mx}[u = x] * g x :=
  le_antisymm (tsum_prEvent_mul_le_tsum_of_support mx fun x hx => (h x hx).le)
    (tsum_prEvent_mul_le_tsum_of_support mx fun x hx => (h x hx).ge)

/-- Two weighted sums are exchanged. -/
theorem tsum_mul_tsum_mul_comm (w : α → ℝ≥0∞) (v : β → ℝ≥0∞)
    (c : α → β → ℝ≥0∞) :
    ∑' a, w a * ∑' b, v b * c a b = ∑' b, v b * ∑' a, w a * c a b := by
  simp only [← ENNReal.tsum_mul_left]
  rw [tsum_comm]
  exact tsum_congr fun b => tsum_congr fun a => mul_left_comm _ _ _

/-- The probability of an event is the expectation of its indicator. -/
theorem prEvent_eq_tsum_indicator (mx : ProbComp α) (p : α → Prop) [DecidablePred p] :
    Pr{let u ← mx}[p u] = ∑' x, Pr{let u ← mx}[u = x] * (if p x then 1 else 0) := by
  rw [prEvent_eq_tsum_ite]
  exact tsum_congr fun x => by split_ifs <;> simp

/-- An event after a first stage, bounded by an expectation from every outcome of the stage, is
bounded by the expectation over both. -/
theorem prEvent_bind_le_tsum_bind (mx : ProbComp α) (f : α → ProbComp β) (E : β → Prop)
    (φ : β → ℝ≥0∞)
    (h : ∀ a ∈ support mx, Pr{let y ← f a}[E y] ≤ ∑' z, Pr{let y ← f a}[y = z] * φ z) :
    Pr{let y ← mx >>= f}[E y] ≤ ∑' z, Pr{let y ← mx >>= f}[y = z] * φ z := by
  rw [prEvent_bind_eq_tsum, tsum_prEvent_bind_mul]
  refine tsum_le_tsum fun a => ?_
  by_cases ha : a ∈ support mx
  · exact mul_le_mul_right (h a ha) _
  · simp [prEvent_eq_zero_of_not_mem_support mx ha]

/-- A bound between an event of one continuation and an event of another, from every outcome of
a first stage, holds after the stage. -/
theorem prEvent_bind_le_bind {δ : Type} (mx : ProbComp α) (f : α → ProbComp β)
    (g : α → ProbComp δ) (P : β → Prop) (Q : δ → Prop)
    (h : ∀ a ∈ support mx, Pr{let y ← f a}[P y] ≤ Pr{let y ← g a}[Q y]) :
    Pr{let y ← mx >>= f}[P y] ≤ Pr{let y ← mx >>= g}[Q y] := by
  rw [prEvent_bind_eq_tsum, prEvent_bind_eq_tsum]
  refine tsum_le_tsum fun a => ?_
  by_cases ha : a ∈ support mx
  · exact mul_le_mul_right (h a ha) _
  · simp [prEvent_eq_zero_of_not_mem_support mx ha]

end Expect

/-! ## Handlers that agree until a stopping state -/

section Stopped

variable {ι σ β : Type} {spec : OracleSpec ι}

/-- **Agreement until a stopping state, up to the stopping step.** Two handlers such that, from
every state that is not stopped, their steps coincide or both reach only stopped states with one
value of the observation, and that each keep a stopped state stopped and its observation fixed,
give every run the same law of the final observation. -/
theorem map_run_simulateQ_evalDistEq_of_eq_or_stopped
    (impl₁ impl₂ : QueryImpl spec (StateT σ ProbComp)) (stopped : σ → Prop) (obs : σ → β)
    (hagree : ∀ t s, ¬ stopped s → (impl₁ t).run s = (impl₂ t).run s ∨
      ∃ v, (∀ z ∈ support ((impl₁ t).run s), stopped z.2 ∧ obs z.2 = v) ∧
        ∀ z ∈ support ((impl₂ t).run s), stopped z.2 ∧ obs z.2 = v)
    (h₁ : ∀ t s, stopped s → ∀ z ∈ support ((impl₁ t).run s), stopped z.2 ∧ obs z.2 = obs s)
    (h₂ : ∀ t s, stopped s → ∀ z ∈ support ((impl₂ t).run s), stopped z.2 ∧ obs z.2 = obs s)
    {α : Type} (oa : OracleComp spec α) (s : σ) :
    (fun z => obs z.2) <$> (simulateQ impl₁ oa).run s =ᵈ
      (fun z => obs z.2) <$> (simulateQ impl₂ oa).run s := by
  induction oa using OracleComp.inductionOn generalizing s with
  | pure x => exact EvalDistEq.rfl
  | query_bind t k ih =>
    by_cases hs : stopped s
    · exact (map_run_simulateQ_evalDistEq_pure_of_stopped impl₁ stopped obs h₁ _ hs).trans
        (map_run_simulateQ_evalDistEq_pure_of_stopped impl₂ stopped obs h₂ _ hs).symm
    · rcases hagree t s hs with he | ⟨v, hv₁, hv₂⟩
      · simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query,
          OracleQuery.cont_query, id_map, StateT.run_bind, map_bind, he]
        exact EvalDistEq.bind_right _ fun p => ih p.1 p.2
      · have hconst : ∀ (impl : QueryImpl spec (StateT σ ProbComp)),
            (∀ t s, stopped s → ∀ z ∈ support ((impl t).run s),
              stopped z.2 ∧ obs z.2 = obs s) →
            (∀ z ∈ support ((impl t).run s), stopped z.2 ∧ obs z.2 = v) →
            (fun z => obs z.2) <$> (simulateQ impl (liftM (spec.query t) >>= k)).run s =ᵈ
              (pure v : ProbComp β) := by
          intro impl hfix hv
          simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query,
            OracleQuery.cont_query, id_map, StateT.run_bind, map_bind]
          refine (OracleComp.EvalDistEq.bind_congr_of_support _ fun p hp => ?_).trans
            (OracleComp.EvalDistEq.bind_const ((impl t).run s) (pure v))
          have := map_run_simulateQ_evalDistEq_pure_of_stopped impl stopped obs hfix (k p.1)
            (hv p hp).1
          rwa [(hv p hp).2] at this
        exact (hconst impl₁ h₁ hv₁).trans (hconst impl₂ h₂ hv₂).symm

end Stopped

/-! ## The stopped handler -/

section StopAt

variable {ι σ : Type} {spec : OracleSpec ι} [∀ t, Inhabited (spec.Range t)]

open Classical in
/-- **The handler `so` stopped at `B`**: from a state without `B` it answers like `so`, and from
a state with `B` it answers with a default value and leaves the state. -/
noncomputable def stopAt (so : QueryImpl spec (StateT σ ProbComp)) (B : σ → Prop) :
    QueryImpl spec (StateT σ ProbComp) :=
  ⟨fun t => StateT.mk fun s => if B s then pure (default, s) else (so t).run s⟩

variable (so : QueryImpl spec (StateT σ ProbComp)) (B : σ → Prop)

theorem stopAt_run_of_not {s : σ} (hs : ¬ B s) (t : spec.Domain) :
    (stopAt so B t).run s = (so t).run s := by
  simp [stopAt, hs]

theorem stopAt_run_of {s : σ} (hs : B s) (t : spec.Domain) :
    (stopAt so B t).run s = pure (default, s) := by
  simp [stopAt, hs]

/-- From a state with `B`, the stopped handler leaves the state over a whole run. -/
theorem state_eq_of_mem_support_run_stopAt {α : Type} (oa : OracleComp spec α) {s : σ}
    (hs : B s) : ∀ z ∈ support ((simulateQ (stopAt so B) oa).run s), z.2 = s := by
  have h := OracleComp.simulateQ_run_preserves_inv_of_query (stopAt so B) (fun s' => s' = s)
    (fun t s' hs' z hz => by
      subst hs'
      rw [stopAt_run_of so B hs, support_pure, Set.mem_singleton_iff] at hz
      rw [hz]) oa s rfl
  exact h

/-- **An event without `B` at the end.** If `so` keeps `B`, an event of a run of `so` that ends
in a state without `B` is at most the event in the run of the stopped handler. -/
theorem prEvent_and_not_le_stopAt (hB : QueryImpl.PreservesInv so B) {α : Type}
    (oa : OracleComp spec α) (s : σ) (P : α × σ → Prop) :
    Pr{let z ← (simulateQ so oa).run s}[P z ∧ ¬ B z.2] ≤
      Pr{let z ← (simulateQ (stopAt so B) oa).run s}[P z] :=
  (QueryImpl.AgreeUntilBad.of_run_eq fun t _ hs =>
    (stopAt_run_of_not so B hs t).symm).prEvent_simulateQ_run_and_not_bad_le hB oa s P

/-- **An observation that `so` keeps fixed from a state with `B` on** has the same law at the
end of a run of the stopped handler and of a run of `so`. -/
theorem map_run_stopAt_evalDistEq {β : Type} (obs : σ → β)
    (h : ∀ t s, B s → ∀ z ∈ support ((so t).run s), B z.2 ∧ obs z.2 = obs s) {α : Type}
    (oa : OracleComp spec α) (s : σ) :
    (fun z => obs z.2) <$> (simulateQ (stopAt so B) oa).run s =ᵈ
      (fun z => obs z.2) <$> (simulateQ so oa).run s :=
  map_run_simulateQ_evalDistEq_of_eq_until_stopped (stopAt so B) so B obs
    (fun t s hs => stopAt_run_of_not so B hs t)
    (fun t s hs z hz => by
      rw [stopAt_run_of so B hs, support_pure, Set.mem_singleton_iff] at hz
      rw [hz]
      exact ⟨hs, rfl⟩) h oa s

/-- **A stopped run is the beginning of a run.** For a preorder in which every step of `so`
ascends, the final state of a run of the stopped handler is below the final state of some run of
`so`. -/
theorem exists_run_of_stopAt (le : σ → σ → Prop) (hrefl : ∀ s, le s s)
    (htrans : ∀ a b c, le a b → le b c → le a c)
    (hstep : ∀ t s, ∀ z ∈ support ((so t).run s), le s z.2) {α : Type}
    (oa : OracleComp spec α) (s : σ) :
    ∀ z' ∈ support ((simulateQ (stopAt so B) oa).run s),
      ∃ z ∈ support ((simulateQ so oa).run s), le z'.2 z.2 := by
  induction oa using OracleComp.inductionOn generalizing s with
  | pure a =>
    intro z' hz'
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz' ⊢
    subst hz'
    exact ⟨(a, s), rfl, hrefl s⟩
  | query_bind t k ih =>
    intro z' hz'
    by_cases hs : B s
    · have hfr := state_eq_of_mem_support_run_stopAt so B _ hs z' hz'
      obtain ⟨z, hz⟩ := support_nonempty ((simulateQ so (liftM (spec.query t) >>= k)).run s)
      refine ⟨z, hz, ?_⟩
      rw [hfr]
      exact OracleComp.simulateQ_run_preserves_inv_of_query so (le s)
        (fun t s' hs' z hz => htrans _ _ _ hs' (hstep t s' z hz)) _ s (hrefl s) z hz
    · simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query,
        OracleQuery.cont_query, id_map, StateT.run_bind, stopAt_run_of_not so B hs,
        mem_support_bind_iff] at hz' ⊢
      obtain ⟨p, hp, hz'⟩ := hz'
      obtain ⟨z, hz, hle⟩ := ih p.1 p.2 z' hz'
      exact ⟨z, ⟨p, hp, hz⟩, hle⟩

end StopAt

end BonsaiProof.ROM
