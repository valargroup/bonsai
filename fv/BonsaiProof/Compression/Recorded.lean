import BonsaiProof.Compression.KeyedHop

/-!
# The recorded compression queries of a program

A class count is an expectation over the log of the lazily sampled compression function, which
a program does not see. To compare the class counts of two experiments that are related only
through their outputs, the program records its own compression queries and returns them: the
logged points of a class among the compression queries of the program are at most the recorded
queries of the class.

- `recImpl`, `recd`: the program with the list of its compression queries, newest first.
- `fst_run_recImpl`: without the list it is the program.
- `allQ_run_recImpl`, `isQueryBoundP_run_recImpl`: it makes the queries of the program.
- `length_le_of_mem_support_runO_rec`: the list has at most as many entries as the program makes
  compression queries.
- `count_le_of_mem_support_runO_rec`: **the logged compression queries of the program in a class
  are at most the recorded queries of the class.**
-/

open OracleSpec OracleComp ENNReal

namespace BonsaiProof.Compression

open BonsaiSpec BonsaiSpec.Scheme BonsaiSpec.Security BonsaiSpec.Security.Compression
  BonsaiProof.ROM

/-- The recorded queries after a query. -/
def recStep (t : xSpec.Domain) (L : List Security.Compression.Query) :
    List Security.Compression.Query :=
  match t with
  | .inr (.inr x) => x :: L
  | _ => L

/-- The handler that passes every query on and records the compression queries. -/
def recImpl : QueryImpl xSpec (StateT (List Security.Compression.Query) (OracleComp xSpec)) :=
  ⟨fun t => StateT.mk fun L => (fun u => (u, recStep t L)) <$> liftM (xSpec.query t)⟩

/-- **A program with the list of its compression queries.** -/
def recd {α : Type} (Y : OracleComp xSpec α) :
    OracleComp xSpec (α × List Security.Compression.Query) :=
  (simulateQ recImpl Y).run []

theorem run_recImpl (t : xSpec.Domain) (L : List Security.Compression.Query) :
    (recImpl t).run L = (fun u => (u, recStep t L)) <$> liftM (xSpec.query t) := rfl

/-- Without the list, the recorded program is the program. -/
theorem fst_run_recImpl {α : Type} (Y : OracleComp xSpec α)
    (L : List Security.Compression.Query) : Prod.fst <$> (simulateQ recImpl Y).run L = Y := by
  induction Y using OracleComp.inductionOn generalizing L with
  | pure a => simp
  | query_bind t k ih =>
    rw [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, run_recImpl, bind_map_left,
      map_bind]
    exact bind_congr fun u => ih u _

theorem fst_recd {α : Type} (Y : OracleComp xSpec α) : Prod.fst <$> recd Y = Y :=
  fst_run_recImpl Y []

/-- The recorded program makes the queries of the program. -/
theorem allQ_run_recImpl {α : Type} {Y : OracleComp xSpec α} {P : xSpec.Domain → Prop}
    (h : AllQueriesSatisfy Y P) (L : List Security.Compression.Query) :
    AllQueriesSatisfy ((simulateQ recImpl Y).run L) P :=
  h.simulateQ_run (fun _ ht _ => (allQueriesSatisfy_map_iff _ _ _).2
    ((allQueriesSatisfy_query_iff _ _).2 ht)) L

/-- The recorded program makes the compression queries of the program. -/
theorem isQueryBoundP_run_recImpl {α : Type} {Y : OracleComp xSpec α} {q : ℕ}
    (h : IsQueryBoundP Y (isDirect · = true) q) (L : List Security.Compression.Query) :
    IsQueryBoundP ((simulateQ recImpl Y).run L) (isDirect · = true) q := by
  have h' := h.simulateQ_run_of_step_le (impl := recImpl) (q := (isDirect · = true)) (cost := 1)
    (fun _ _ _ => (isQueryBoundP_map_iff _ _ _).2
      ((isQueryBoundP_query_iff _ _ _).2 fun _ => Nat.one_pos))
    (fun _ ht _ => (isQueryBoundP_map_iff _ _ _).2
      ((isQueryBoundP_query_iff _ _ _).2 fun h => absurd h ht)) L
  rwa [mul_one] at h'

/-- The number of logged compression queries of the program in a class. -/
def clsCount (cls : Security.Compression.Query → Bool) (s : OCache) : ℕ :=
  (pF s).log.countP fun e => cls e.2

/-- The log after one query: a compression query of the program at a fresh point is logged, and
nothing else. -/
theorem clsCount_query (cls : Security.Compression.Query → Bool) (t : xSpec.Domain) (s : OCache)
    {y : xSpec.Range t × OCache} (hy : y ∈ support (runO (liftM (xSpec.query t)) s)) :
    clsCount cls y.2 ≤ clsCount cls s + (recStep t []).countP cls := by
  rw [runO_query] at hy
  rcases t with n | p | x
  · change y ∈ support ((simulateQ (ownedRomImpl Bool compSpec)
      (liftM (oSpec.query (.inl n)))).run s) at hy
    rw [simulateQ_spec_query] at hy
    rcases step_cases _ s hy with h | ⟨o, x, u, ht, -, -⟩
    · rw [h]
      exact Nat.le_add_right _ _
    · cases ht
  · have h := pF_tagged_of_mem_support _ s y hy
    unfold clsCount
    rw [h]
    exact Nat.le_add_right _ _
  · change y ∈ support ((simulateQ (ownedRomImpl Bool compSpec)
      (liftM (oSpec.query (.inr (false, x))))).run s) at hy
    rw [simulateQ_spec_query] at hy
    rcases step_cases _ s hy with h | ⟨o, x', u, ht, -, h⟩
    · rw [h]
      exact Nat.le_add_right _ _
    · cases ht
      rw [h]
      have e : clsCount cls (s.record false x u) = clsCount cls s + [x].countP cls := by
        simp [clsCount, pF, OwnedCache.record, List.countP_cons]
      rw [e]
      exact le_rfl

theorem countP_recStep (cls : Security.Compression.Query → Bool) (t : xSpec.Domain)
    (L : List Security.Compression.Query) :
    (recStep t L).countP cls = L.countP cls + (recStep t []).countP cls := by
  rcases t with n | p | x
  · rfl
  · rfl
  · simp [recStep, List.countP_cons]

theorem length_recStep (t : xSpec.Domain) (L : List Security.Compression.Query) :
    (recStep t L).length = L.length + if isDirect t = true then 1 else 0 := by
  rcases t with n | p | x <;> simp [recStep, isDirect]

/-- **The logged compression queries of the program in a class are at most the recorded queries
of the class**, from every state and every recorded list. -/
theorem count_le_of_mem_support_runO_rec (cls : Security.Compression.Query → Bool) {α : Type}
    (Y : OracleComp xSpec α) (L : List Security.Compression.Query) (s : OCache)
    {z : (α × List Security.Compression.Query) × OCache}
    (hz : z ∈ support (runO ((simulateQ recImpl Y).run L) s)) :
    clsCount cls z.2 + L.countP cls ≤ clsCount cls s + z.1.2.countP cls := by
  induction Y using OracleComp.inductionOn generalizing L s with
  | pure a =>
    simp only [simulateQ_pure, StateT.run_pure, runO, support_pure,
      Set.mem_singleton_iff] at hz
    rw [hz]
  | query_bind t k ih =>
    rw [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, run_recImpl, bind_map_left,
      runO_bind, mem_support_bind_iff] at hz
    obtain ⟨y, hy, hz⟩ := hz
    have h1 := ih y.1 _ _ hz
    have h2 := clsCount_query cls t s hy
    rw [countP_recStep] at h1
    omega

/-- The recorded list has at most as many entries as the program makes compression queries. -/
theorem length_le_of_mem_support_runO_rec {α : Type} {Y : OracleComp xSpec α} {q : ℕ}
    (hq : IsQueryBoundP Y (isDirect · = true) q) (L : List Security.Compression.Query)
    (s : OCache) {z : (α × List Security.Compression.Query) × OCache}
    (hz : z ∈ support (runO ((simulateQ recImpl Y).run L) s)) :
    z.1.2.length ≤ L.length + q := by
  induction Y using OracleComp.inductionOn generalizing L s q with
  | pure a =>
    simp only [simulateQ_pure, StateT.run_pure, runO, support_pure,
      Set.mem_singleton_iff] at hz
    rw [hz]
    exact Nat.le_add_right _ _
  | query_bind t k ih =>
    rw [isQueryBoundP_query_bind_iff] at hq
    rw [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, run_recImpl, bind_map_left,
      runO_bind, mem_support_bind_iff] at hz
    obtain ⟨y, -, hz⟩ := hz
    have h1 := ih y.1 (hq.2 y.1) _ _ hz
    rw [length_recStep] at h1
    cases ht : isDirect t
    · simp only [ht, Bool.false_eq_true, ↓reduceIte] at h1
      omega
    · have hpos := hq.1.resolve_left (not_not.2 ht)
      simp only [ht, ↓reduceIte] at h1
      omega

end BonsaiProof.Compression
