import BonsaiProof.Compression.Averaging
import BonsaiProof.Compression.StandardScheme
import BonsaiProof.Compression.SchemeGame

/-!
# Fixed compression tables with a lazy record of first access

The full table supplies answers. A separate record holds just the entries requested
by the actual program, with the owner of the first request. The complete-table theorem
of VCVio can therefore be applied without discarding the information used by coverage.
-/

open OracleSpec OracleComp ENNReal

namespace BonsaiProof.Compression.SchemeGame

open BonsaiProof.ROM BonsaiSpec.Scheme BonsaiSpec.Security.Compression

section Trace

variable {ι Ω α : Type} {spec : OracleSpec ι} [DecidableEq ι]

private def step (s : OwnedCache Ω spec) : (t : ℕ ⊕ (Ω × ι)) →
    (unifSpec + ownedSpec Ω spec).Range t → OwnedCache Ω spec
  | .inl _, _ => s
  | .inr (o, x), u => if (s.cache x).isSome then s else s.record o x u

/-- Keep an explicit first-access record inside the program. Forward every request,
including repeats, to the underlying oracle. -/
def traceImpl (Ω : Type) (spec : OracleSpec ι) :
    QueryImpl (unifSpec + ownedSpec Ω spec)
      (StateT (OwnedCache Ω spec) (OracleComp (unifSpec + spec))) :=
  ⟨fun t => StateT.mk fun s => (fun u => (u, step s t u)) <$> eraseImpl Ω spec t⟩

private theorem trace_run (s : OwnedCache Ω spec) (t : ℕ ⊕ (Ω × ι)) :
    (traceImpl Ω spec t).run s = (fun u => (u, step s t u)) <$> eraseImpl Ω spec t := rfl

variable [∀ t, SampleableType (spec.Range t)]

/-- The explicit record has exactly the same law as the lazy owned cache.
Only the underlying oracle's duplicate state is discarded. -/
theorem trace_lazy (p : OracleComp (unifSpec + ownedSpec Ω spec) α) (s : OwnedCache Ω spec) :
    (simulateQ spec.romImpl ((simulateQ (traceImpl Ω spec) p).run s)).run' s.cache =
      (simulateQ (ownedRomImpl Ω spec) p).run s := by
  induction p using OracleComp.inductionOn generalizing s with
  | pure a => simp [StateT.run'_eq]
  | query_bind t k ih =>
    rw [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, simulateQ_bind,
      simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
    rw [trace_run, simulateQ_map, StateT.run'_eq, StateT.run_bind, StateT.run_map,
      map_bind, bind_map_left]
    simp only [StateT.run'_eq] at ih
    rcases t with n | ⟨o, x⟩
    · rw [ownedRomImpl_run_inl]
      simp [eraseImpl, step, unifFwdImpl, ih]
    · cases h : s.cache x with
      | some u => simp [eraseImpl, step, h, ownedRomImpl_run_of_some o h, ih]
      | none =>
        simp [eraseImpl, step, h, ownedRomImpl_run_of_none o h]
        exact bind_congr fun u => ih u (s.record o x u)

/-- A second copy of the record for the real program during precomputation.
Forward every query with its original owner, so the outside experiment can
maintain its own cache. -/
def localTrace (Ω : Type) (spec : OracleSpec ι) :
    QueryImpl (unifSpec + ownedSpec Ω spec)
      (StateT (OwnedCache Ω spec) (OracleComp (unifSpec + ownedSpec Ω spec))) :=
  ⟨fun t => StateT.mk fun s =>
    (fun u => (u, step s t u)) <$> (liftM ((unifSpec + ownedSpec Ω spec).query t) :
      OracleComp (unifSpec + ownedSpec Ω spec) _)⟩

def withRecord (p : OracleComp (unifSpec + ownedSpec Ω spec) α) (s : OwnedCache Ω spec) :=
  (simulateQ (localTrace Ω spec) p).run s

omit [∀ t, SampleableType (spec.Range t)] in
theorem erase_withRecord (p : OracleComp (unifSpec + ownedSpec Ω spec) α)
    (s : OwnedCache Ω spec) :
    erase (withRecord p s) = (simulateQ (traceImpl Ω spec) p).run s := by
  induction p using OracleComp.inductionOn generalizing s with
  | pure a => simp [withRecord]
  | query_bind t k ih =>
    simp only [withRecord, simulateQ_bind, simulateQ_spec_query, StateT.run_bind, trace_run,
      localTrace, StateT.run_mk, erase_bind, bind_map_left] at ih ⊢
    simp only [erase, simulateQ_spec_query] at ih ⊢
    exact bind_congr fun u => ih u _

omit [∀ t, SampleableType (spec.Range t)] in
theorem record_budget (p : OracleComp (unifSpec + ownedSpec Ω spec) α)
    (s : OwnedCache Ω spec) (P : (unifSpec + ownedSpec Ω spec).Domain → Prop) [DecidablePred P] (q : ℕ) :
    IsQueryBoundP (withRecord p s) P q ↔ IsQueryBoundP p P q := by
  induction p using OracleComp.inductionOn generalizing s q with
  | pure a => simp [withRecord]
  | query_bind t k ih =>
    unfold withRecord at ih ⊢
    unfold localTrace at ih
    simp [localTrace, isQueryBoundP_query_bind_iff, ih]

end Trace

def recordedAt {α : Type} (g : Table) (p : OracleComp Spec α) :=
  simulateQ (tableImpl g) ((simulateQ (traceImpl Bool compSpec) p).run OwnedCache.empty)

/-- The table is sampled before the game. The visible cache starts empty. -/
def atTable (g : Table) (P : ByteScheme) (mode : Mode) (A : Adversary) : ProbComp (Bool × Cache) :=
  recordedAt g (program P mode A)

theorem owned_eq_tables {α : Type} (p : OracleComp Spec α) :
    (simulateQ (ownedRomImpl Bool compSpec) p).run OwnedCache.empty =ᵈ (do
      let g ← $ᵗ Table
      recordedAt g p : ProbComp (α × Cache)) := by
  rw [← trace_lazy]
  let : MeasurableSpace (α × Cache) := ⊤
  refine (EvalDistEq.of_evalDist_eq
    (evalDist_simulateQ_romImpl_run'_eq_completeTable (spec := compSpec) _ ∅)).trans ?_
  refine EvalDistEq.bind_right _ fun g => ?_
  rw [completeTable_empty]
  exact EvalDistEq.rfl

/-- The joint distribution of the win bit and the entire first-access record is
preserved. This applies to both the typed standard scheme and Lite. -/
theorem run_eq_tables (P : ByteScheme) (mode : Mode) (A : Adversary) :
    run P mode A =ᵈ (do
      let g ← $ᵗ Table
      atTable g P mode A : ProbComp (Bool × Cache)) :=
  owned_eq_tables (program P mode A)

/-- Events may depend on the entire cache, including the order of the recorded owners. -/
theorem event_eq_average (P : ByteScheme) (mode : Mode) (A : Adversary)
    (E : Bool × Cache → Prop) :
    Pr{let z ← run P mode A}[E z] = avg fun g => Pr{let z ← atTable g P mode A}[E z] :=
  ((run_eq_tables P mode A).prEvent_eq E).trans (prEvent_table_bind _ E)

/-- Forgetting the record gives exactly the original program with owner labels erased.
This equality holds before choosing a table. -/
theorem trace_erase {ι Ω α : Type} {spec : OracleSpec ι} [DecidableEq ι]
    (p : OracleComp (unifSpec + ownedSpec Ω spec) α) (s : OwnedCache Ω spec) :
    Prod.fst <$> (simulateQ (traceImpl Ω spec) p).run s = erase p := by
  induction p using OracleComp.inductionOn generalizing s with
  | pure a => simp
  | query_bind t k ih =>
    rw [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, trace_run, map_bind,
      bind_map_left, erase_bind]
    simp only [ih, erase, simulateQ_spec_query]

/-- At each fixed table we can switch between the real record and the original
experiment for events that only inspect the output. -/
theorem atTable_fst (g : Table) (P : ByteScheme) (mode : Mode) (A : Adversary) :
    Prod.fst <$> atTable g P mode A = simulateQ (tableImpl g) (P.experiment mode A) := by
  rw [atTable, recordedAt, ← simulateQ_map, trace_erase]
  simp only [program, erase_bind, erase_tagged, erase_record, erase_pure, ByteScheme.experiment]

/-- Regression check against the existing typed standard proof at every table. -/
theorem standard_at (g : Table) (mode : Mode) (A : Adversary) :
    Prod.fst <$> atTable g standard mode A =
      simulateQ (unifFwdAnswerImpl (BonsaiSpec.Security.Statements.tableOf (hashesAt g)))
        (BonsaiSpec.Security.Games.experiment mode (fixAdv g A)) := by
  rw [atTable_fst, standard_experiment, experiment_at]

section Precompute

variable {κ α β : Type} (key : OracleComp gameSpec κ) (plant : κ → OracleComp gameSpec α)
  (real : κ → OracleComp Spec β)

/-- Generate the key once. Save the real key-generation record before
computing any auxiliary targets. -/
def prepare : OracleComp gameSpec ((κ × Cache) × α) := do
  let k ← (simulateQ (traceImpl Bool compSpec) (tagged true key)).run OwnedCache.empty
  let a ← plant k.1
  pure (k, a)

/-- Resume the real record after key generation. The outer cache sees
key generation, the targets and all queries of the real program. -/
def precompute : OracleComp Spec (((κ × Cache) × α) × β × Cache) := do
  let a ← tagged true (prepare key plant)
  let z ← withRecord (real a.1.1) a.1.2
  pure (a, z)

/-- Even if planting samples coins, it cannot change the real result or
the real record at a fixed table. Both programs use the very same key. -/
theorem precompute_real (g : Table) :
    (fun z => z.1.2) <$> recordedAt g (precompute key plant real) =ᵈ
      recordedAt g (tagged true key >>= real) := by
  have eq : Prod.snd <$> (Prod.fst <$> recordedAt g (precompute key plant real)) =ᵈ
      recordedAt g (tagged true key >>= real) := by
    rw [recordedAt, ← simulateQ_map, trace_erase, recordedAt]
    simp only [precompute, erase_bind, erase_tagged, erase_withRecord, erase_pure, prepare,
      simulateQ_bind, StateT.run_bind, simulateQ_pure, map_bind, map_pure, bind_assoc,
      pure_bind, bind_pure]
    exact EvalDistEq.bind_right _ fun _ => EvalDistEq.bind_const _ _
  simpa only [Functor.map_map, Function.comp_def] using eq

/-- Transfer a table-dependent event into a bound on a staged program.
The implication may use both records. The bounding event must only use
information available in the staged execution. -/
theorem precompute_le (E : Table → β × Cache → Prop) (F : ((κ × Cache) × α) × Cache → Prop)
    (h : ∀ g z, z ∈ support (recordedAt g (precompute key plant real)) →
      E g z.1.2 → F (z.1.1, z.2)) :
    (avg fun g => Pr{let z ← recordedAt g (tagged true key >>= real)}[E g z]) ≤
      Pr{let z ← (simulateQ (ownedRomImpl Bool compSpec)
        (Prod.fst <$> precompute key plant real)).run OwnedCache.empty}[F z] := by
  rw [(owned_eq_tables _).prEvent_eq, prEvent_table_bind]
  refine avg_mono fun g => ?_
  rw [← (precompute_real key plant real g).prEvent_eq, prEvent_map]
  unfold recordedAt
  rw [simulateQ_map, StateT.run_map, simulateQ_map, prEvent_map]
  exact prEvent_mono_of_support _ _ _ (h g)

end Precompute

end BonsaiProof.Compression.SchemeGame
