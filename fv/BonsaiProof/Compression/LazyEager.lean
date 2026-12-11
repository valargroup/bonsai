import BonsaiProof.Compression.ProofGames
import BonsaiProof.ROM.ProbLemmas
import VCVio.OracleComp.SimSemantics.StateT.Measure
import VCVio.OracleComp.SimSemantics.StateT.UntilBad

/-!
# The lazy and the eager game

The two games between the compression experiment and the experiment of the simulated adversary
(`BonsaiProof/Compression/ProofGames.lean`), and the two exact steps between them.

- `run_progL_proj`: the lazy game `progL` with its list of entries forgotten is the experiment
  of the simulated adversary, `progI`.
- `intertwines_fill`: sampling the listed entries (`fill`) after a step of the lazy game is
  sampling them before the step of the eager game `progE`: queries to a lazily sampled table
  commute.
- `prEvent_progE_eq_progI`: an event of the output has one probability in the eager game and in
  the experiment of the simulated adversary.
- `prEvent_progE_or_le`: an event of the output, or a bad final table, in the eager game, is at
  most the event in the experiment of the simulated adversary plus the probability of a bad final
  table in the eager game.
-/

open OracleSpec OracleComp ENNReal

namespace BonsaiProof.Compression

open BonsaiSpec BonsaiSpec.Scheme BonsaiSpec.Concrete.Blake2 BonsaiSpec.Security
  BonsaiSpec.Security.Compression

/-- The state of the two games: the core of the simulator, the listed entries and the table. -/
abbrev GState := GCore × tapeSpec.QueryCache

/-- The state of the experiment of the simulated adversary that a state of the lazy game stands
for: the listed entries forgotten. -/
def projI (s : GState) : SimCore × tapeSpec.QueryCache := (s.1.1, s.2)

/-- A step of `sem` at a query to the hash oracles or the compression oracles. -/
theorem sem_inr_run {σ : Type}
    (h : QueryImpl (Oracle.hashSpec + compSpec) (StateT σ (OracleComp tapeSpec)))
    (t : (Oracle.hashSpec + compSpec).Domain) (s : σ × tapeSpec.QueryCache) :
    (sem h (.inr t)).run s = (simulateQ tapeSpec.randomOracle ((h t).run s.1)).run s.2 >>=
      fun r => pure (r.1.1, (r.1.2, r.2)) := rfl

/-- A step of `sem` at uniform sampling. -/
theorem sem_inl_run {σ : Type}
    (h : QueryImpl (Oracle.hashSpec + compSpec) (StateT σ (OracleComp tapeSpec)))
    (n : ℕ) (s : σ × tapeSpec.QueryCache) :
    (sem h (.inl n)).run s =
      (liftM (unifSpec.query n) : ProbComp (unifSpec.Range n)) >>= fun u => pure (u, s) := by
  simp [sem]

/-- One step of the lazy game, with the listed entries forgotten, is one step of the experiment
of the simulated adversary. -/
theorem sem_progL_proj (t : xSpec.Domain) (s : GState) :
    Prod.map id projI <$> (sem progL t).run s = (sem progI t).run (projI s) := by
  rcases t with n | (p | x)
  · rw [sem_inl_run, sem_inl_run]
    simp [projI]
  · rw [sem_inr_run, sem_inr_run]
    simp [progL, progI, projI]
  · rw [sem_inr_run, sem_inr_run]
    simp [progL, progI, projI]

/-- **The lazy game projects to the experiment of the simulated adversary.** -/
theorem run_progL_proj {α : Type} (oa : OracleComp xSpec α) (s : GState) :
    Prod.map id projI <$> (simulateQ (sem progL) oa).run s =
      (simulateQ (sem progI) oa).run (projI s) :=
  map_run_simulateQ_eq_of_query_map_eq _ _ projI sem_progL_proj oa s

/-- `fill` of a state: the listed entries queried from its table. -/
theorem fill_eq (s : GState) :
    fill s = (simulateQ tapeSpec.randomOracle (tapeSpec.queryAll s.1.2)).run s.2 >>=
      fun z => pure ((s.1.1, []), z.2) := rfl

/-- `fill` of a state without listed entries is the state. -/
theorem fill_nil (core : SimCore) (c : tapeSpec.QueryCache) :
    fill ((core, []), c) = pure ((core, []), c) := by
  simp [fill_eq]

/-- Querying the table at the entries of `l ++ l'` is querying it at `l`, then at `l'`. -/
theorem run_queryAll_append (l l' : List TapePt) (c : tapeSpec.QueryCache) :
    (simulateQ tapeSpec.randomOracle (tapeSpec.queryAll (l ++ l'))).run c =
      (simulateQ tapeSpec.randomOracle (tapeSpec.queryAll l)).run c >>= fun z =>
        (simulateQ tapeSpec.randomOracle (tapeSpec.queryAll l')).run z.2 := by
  rw [OracleSpec.queryAll_append, simulateQ_bind, StateT.run_bind]

/-- **Fill intertwines the lazy game with the eager game.** A step of the lazy game followed by
the sampling of the listed entries has the distribution of the sampling followed by the step of
the eager game. -/
theorem intertwines_fill : QueryImpl.Intertwines fill (sem progL) (sem progE) := by
  intro t s γ _ f
  obtain ⟨⟨core, l⟩, c⟩ := s
  rcases t with n | (p | x)
  · simp only [sem_inl_run, fill_eq, bind_assoc, pure_bind]
    exact OracleComp.evalDist_bind_bind_swap _ _ _
  · simp only [sem_inr_run, fill_eq, progL, progE, StateT.run_mk, simulateQ_bind,
      simulateQ_pure, StateT.run_bind, StateT.run_pure, bind_assoc, pure_bind,
      run_queryAll_append]
    have h := randomOracle.evalDist_simulateQ_run_bind_simulateQ_run_swap (tFin p)
      (tapeSpec.queryAll l >>= fun _ => tapeSpec.queryAll (pts p)) c
      (fun r _ c' => f r ((core, []), c'))
    simp only [simulateQ_bind, StateT.run_bind, bind_assoc] at h
    exact h
  · simp only [sem_inr_run, fill_eq, progL, progE, StateT.run_mk, simulateQ_bind,
      simulateQ_pure, StateT.run_bind, StateT.run_pure, bind_assoc, pure_bind]
    exact randomOracle.evalDist_simulateQ_run_bind_simulateQ_run_swap ((simStep x).run core)
      (tapeSpec.queryAll l) c (fun w _ c' => f w.1 ((w.2, []), c'))

/-- An event of the output has one probability in the eager game and, after the sampling of the
listed entries, in the lazy game. -/
theorem prEvent_progE_eq_progL {α : Type} (oa : OracleComp xSpec α) (core : SimCore)
    (c : tapeSpec.QueryCache) (P : α → Prop) :
    Pr{let z ← (simulateQ (sem progE) oa).run ((core, []), c)}[P z.1] =
      Pr{let z ← (simulateQ (sem progL) oa).run ((core, []), c)}[P z.1] := by
  classical
  have h := intertwines_fill.evalDist_simulateQ_run oa ((core, []), c) (γ := Bool)
    fun a _ => (pure (decide (P a)) : ProbComp Bool)
  rw [fill_nil, pure_bind] at h
  have h' : 𝒟[(simulateQ (sem progL) oa).run ((core, []), c) >>= fun z => fill z.2 >>= fun _ =>
      (pure (decide (P z.1)) : ProbComp Bool)] =
      𝒟[(simulateQ (sem progL) oa).run ((core, []), c) >>= fun z =>
        (pure (decide (P z.1)) : ProbComp Bool)] :=
    evalDist_bind_congr_of_support _ _ _ fun z _ => OracleComp.evalDist_bind_const _ _
  rw [h'] at h
  rw [prEvent_eq_evalDist_decide, prEvent_eq_evalDist_decide]
  exact congrFun (congrArg DFunLike.coe h.symm) {true}

/-- **An event of the output has one probability in the eager game and in the experiment of the
simulated adversary.** -/
theorem prEvent_progE_eq_progI {α : Type} (oa : OracleComp xSpec α) (core : SimCore)
    (c : tapeSpec.QueryCache) (P : α → Prop) :
    Pr{let z ← (simulateQ (sem progE) oa).run ((core, []), c)}[P z.1] =
      Pr{let z ← (simulateQ (sem progI) oa).run (core, c)}[P z.1] := by
  rw [prEvent_progE_eq_progL]
  have h := run_progL_proj oa ((core, []), c)
  rw [show projI ((core, []), c) = (core, c) from rfl] at h
  rw [← h, prEvent_map]
  rfl

/-- **The event or a bad table.** An event of the output, or a final table that satisfies `B`,
in the eager game, is at most the event in the experiment of the simulated adversary plus the
probability of the final table satisfying `B` in the eager game. -/
theorem prEvent_progE_or_le {α : Type} (oa : OracleComp xSpec α) (core : SimCore)
    (c : tapeSpec.QueryCache) (P : α → Prop) (B : tapeSpec.QueryCache → Prop) :
    Pr{let z ← (simulateQ (sem progE) oa).run ((core, []), c)}[P z.1 ∨ B z.2.2] ≤
      Pr{let z ← (simulateQ (sem progI) oa).run (core, c)}[P z.1] +
        Pr{let z ← (simulateQ (sem progE) oa).run ((core, []), c)}[B z.2.2] := by
  rw [← prEvent_progE_eq_progI]
  exact prEvent_or_le _ _ _

end BonsaiProof.Compression
