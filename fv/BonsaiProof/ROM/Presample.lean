import VCVio.OracleComp.QueryTracking.RandomOracle.Simulation
import VCVio.OracleComp.EvalDist.Measure

/-!
# Sampling the random oracle in advance

In the random-oracle model, a computation that runs first and whose result is dropped does not
change the distribution of the output of what follows: the points it samples are sampled lazily
otherwise, with the same distribution.

The direct finish uses this to compute the honest structure before the adversary runs.

- `presample_point_evalDistEq`: sampling one uncached point in advance.
- `run'_bind_const_evalDistEq`: a whole computation in advance.
- `run'_bind_congr_evalDistEq`: congruence of the output distribution under a common prefix.

VCVio proves that two runs against `randomOracle` commute
(`randomOracle.evalDist_simulateQ_run_bind_simulateQ_run_swap`). That statement is for a
specification without the uniform-sampling summand of `romImpl`; the lemmas here are for
`romImpl`.
-/

open OracleSpec OracleComp

namespace BonsaiProof.ROM

variable {ι : Type} {spec : OracleSpec ι} [DecidableEq ι] [∀ t, SampleableType (spec.Range t)]

theorem run'_query_bind {α : Type} (q : (unifSpec + spec).Domain)
    (k : (unifSpec + spec).Range q → OracleComp (unifSpec + spec) α) (c : spec.QueryCache) :
    (simulateQ spec.romImpl (liftM ((unifSpec + spec).query q) >>= k)).run' c =
      (spec.romImpl q).run c >>= fun z => (simulateQ spec.romImpl (k z.1)).run' z.2 := by
  simp only [simulateQ_bind, simulateQ_spec_query, StateT.run'_eq, StateT.run_bind, map_bind]

/-- **Sampling one point in advance.** Sampling the answer at an uncached point before a run has
the output distribution of the run. -/
theorem presample_point_evalDistEq {α : Type} (ob : OracleComp (unifSpec + spec) α) (t : ι)
    (c : spec.QueryCache) (ht : c t = none) :
    (($ᵗ spec.Range t) >>= fun u => (simulateQ spec.romImpl ob).run' (c.cacheQuery t u)) =ᵈ
      (simulateQ spec.romImpl ob).run' c := by
  induction ob using OracleComp.inductionOn generalizing c with
  | pure a =>
    simp only [simulateQ_pure, StateT.run'_eq, StateT.run_pure, map_pure]
    exact OracleComp.EvalDistEq.bind_const _ _
  | query_bind q k ih =>
    simp only [run'_query_bind]
    rcases q with n | t'
    · simp only [roSim.run_apply_inl, bind_map_left]
      exact (OracleComp.EvalDistEq.bind_bind_swap _ _ _).trans
        (EvalDistEq.bind_right _ fun v => ih v c ht)
    · rw [romImpl_apply_inr]
      simp only [randomOracle.run_eq]
      by_cases htt : t' = t
      · subst htt
        simp [ht]
      · cases ht' : c t' with
        | some v =>
          simp only [QueryCache.cacheQuery_of_ne _ _ htt, ht', pure_bind]
          exact ih v c ht
        | none =>
          simp only [QueryCache.cacheQuery_of_ne _ _ htt, ht', bind_assoc, pure_bind]
          refine (OracleComp.EvalDistEq.bind_bind_swap _ _ _).trans
            (EvalDistEq.bind_right _ fun v => ?_)
          simp only [QueryCache.cacheQuery_comm _ (Ne.symm htt)]
          exact ih v _ ((QueryCache.cacheQuery_of_ne _ _ (Ne.symm htt)).trans ht)

/-- **Sampling in advance.** A computation that runs first and whose result is dropped does not
change the distribution of the output of the computation that follows. -/
theorem run'_bind_const_evalDistEq {α β : Type} (pre : OracleComp (unifSpec + spec) β)
    (ob : OracleComp (unifSpec + spec) α) (c : spec.QueryCache) :
    (simulateQ spec.romImpl (pre >>= fun _ => ob)).run' c =ᵈ
      (simulateQ spec.romImpl ob).run' c := by
  induction pre using OracleComp.inductionOn generalizing c with
  | pure b => simp only [pure_bind]; exact EvalDistEq.rfl
  | query_bind q k ih =>
    simp only [bind_assoc, run'_query_bind]
    rcases q with n | t
    · simp only [roSim.run_apply_inl, bind_map_left]
      exact (EvalDistEq.bind_right _ fun v => ih v c).trans
        (OracleComp.EvalDistEq.bind_const _ _)
    · rw [romImpl_apply_inr]
      simp only [randomOracle.run_eq]
      cases ht : c t with
      | some v =>
        simp only [pure_bind]
        exact ih v c
      | none =>
        simp only [bind_assoc, pure_bind]
        exact (EvalDistEq.bind_right _ fun u => ih u _).trans
          (presample_point_evalDistEq ob t c ht)

/-- Two continuations with the same output distribution from every cache give the same output
distribution after a common prefix. -/
theorem run'_bind_congr_evalDistEq {α β : Type} (oa : OracleComp (unifSpec + spec) β)
    {f g : β → OracleComp (unifSpec + spec) α}
    (h : ∀ b c, (simulateQ spec.romImpl (f b)).run' c =ᵈ (simulateQ spec.romImpl (g b)).run' c)
    (c : spec.QueryCache) :
    (simulateQ spec.romImpl (oa >>= f)).run' c =ᵈ (simulateQ spec.romImpl (oa >>= g)).run' c := by
  simp only [simulateQ_bind, StateT.run'_eq, StateT.run_bind, map_bind]
  exact EvalDistEq.bind_right _ fun z => by simpa only [StateT.run'_eq] using h z.1 z.2

end BonsaiProof.ROM
