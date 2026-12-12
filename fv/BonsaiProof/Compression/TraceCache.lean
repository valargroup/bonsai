import BonsaiProof.Compression.StageTwo

/-!
# The trace of the logged verification and the table

The second stage of a reduction verifies the forgery with the logging hash family over
compression queries, and reads the forgery through the trace. With a lazily sampled compression
function, an entry of the trace is an evaluation whose compressions are in the table at the end
of the run. For F and H the evaluation is the compression of the seed block and one final
compression.

- `cached_of_compX`: a compression query of the program leaves its answer in the table.
- `FCached`, `HCached`, `fCached_of_F`, `hCached_of_H`: the two compressions of a call of F or H
  in the table.
- `entries_of_logging`: the entries of the logged run of a function of the specification over
  compression queries satisfy every monotone predicate of the table that an evaluation
  establishes.
- `HoldsF`, `HoldsH`, `holdsF_stage2`, `holdsH_stage2`: the entries of the trace of a second
  stage at a point of F or H.
-/

open OracleSpec OracleComp ENNReal

namespace BonsaiProof.Compression

open BonsaiSpec BonsaiSpec.Scheme BonsaiSpec.Concrete.Blake2 BonsaiSpec.Security
  BonsaiSpec.Security.Compression BonsaiProof.Scheme BonsaiProof.StandardModel BonsaiProof.ROM

/-- **A compression query of the program leaves its answer in the table.** -/
theorem cached_of_compX (x : Security.Compression.Query) (s : OCache)
    {z : compSpec.Range x × OCache} (hz : z ∈ support (runO (compX x) s)) :
    z.2.cache x = some z.1 ∧ s.cache ≤ z.2.cache := by
  have hle := (le_of_mem_support_run _ hz).2
  refine ⟨?_, hle⟩
  change z ∈ support (runO (liftM (xSpec.query (.inr (.inr x)))) s) at hz
  rw [runO_query] at hz
  change z ∈ support ((simulateQ (ownedRomImpl Bool compSpec)
    (liftM (oSpec.query (.inr (false, x))))).run s) at hz
  rw [simulateQ_spec_query] at hz
  cases hx : s.cache x with
  | some u =>
    rw [ownedRomImpl_run_of_some false hx, support_pure, Set.mem_singleton_iff] at hz
    rw [hz]
    exact hx
  | none =>
    rw [ownedRomImpl_run_of_none false hx, support_map] at hz
    obtain ⟨u, -, rfl⟩ := hz
    exact QueryCache.cacheQuery_self _ _ _

/-- The table holds the two compressions of F at `(S, A, X)`, and `y` is its value. -/
def FCached (s : OCache) (S : Node) (A : Address) (X y : Node) : Prop :=
  ∃ cv u : Vector UInt32 8, s.cache (.blake2s (seedQuery S)) = some cv ∧
    s.cache (.blake2s ⟨cv, block (A.encode ++ X.toArray) 0, counter 106, true⟩) = some u ∧
    y = first20s u

/-- The table holds the two compressions of H at `(S, A, L, R)`, and `y` is its value. -/
def HCached (s : OCache) (S : Node) (A : Address) (L R y : Node) : Prop :=
  ∃ cv u : Vector UInt32 8, s.cache (.blake2s (seedQuery S)) = some cv ∧
    s.cache (.blake2s ⟨cv, block (A.encode ++ L.toArray ++ R.toArray) 0, counter 126, true⟩) =
      some u ∧ y = first20s u

theorem FCached.mono {s s' : OCache} {S : Node} {A : Address} {X y : Node}
    (h : FCached s S A X y) (hle : s.cache ≤ s'.cache) : FCached s' S A X y := by
  obtain ⟨cv, u, h1, h2, h3⟩ := h
  exact ⟨cv, u, hle h1, hle h2, h3⟩

theorem HCached.mono {s s' : OCache} {S : Node} {A : Address} {L R y : Node}
    (h : HCached s S A L R y) (hle : s.cache ≤ s'.cache) : HCached s' S A L R y := by
  obtain ⟨cv, u, h1, h2, h3⟩ := h
  exact ⟨cv, u, hle h1, hle h2, h3⟩

/-- **An evaluation of F over compression queries leaves its two compressions in the table.** -/
theorem fCached_of_F (S : Node) (A : Address) (X : Node) (s : OCache) {z : Node × OCache}
    (hz : z ∈ support (runO (hashesC.F S A X) s)) : FCached z.2 S A X z.1 := by
  rw [hashesC, F_compression] at hz
  change z ∈ support (runO (compX (.blake2s (seedQuery S)) >>= fun h =>
    compX (.blake2s ⟨h, block (A.encode ++ X.toArray) 0, counter 106, true⟩) >>= fun y =>
      pure (first20s y)) s) at hz
  simp only [runO_bind, mem_support_bind_iff] at hz
  obtain ⟨y₁, hy₁, y₂, hy₂, hz⟩ := hz
  rw [runO_pure, support_pure, Set.mem_singleton_iff] at hz
  obtain ⟨h1, -⟩ := cached_of_compX _ s hy₁
  obtain ⟨h2, hle⟩ := cached_of_compX _ y₁.2 hy₂
  rw [hz]
  exact ⟨y₁.1, y₂.1, hle h1, h2, rfl⟩

/-- **An evaluation of H over compression queries leaves its two compressions in the table.** -/
theorem hCached_of_H (S : Node) (A : Address) (L R : Node) (s : OCache) {z : Node × OCache}
    (hz : z ∈ support (runO (hashesC.H S A L R) s)) : HCached z.2 S A L R z.1 := by
  rw [hashesC, H_compression] at hz
  change z ∈ support (runO (compX (.blake2s (seedQuery S)) >>= fun h =>
    compX (.blake2s ⟨h, block (A.encode ++ L.toArray ++ R.toArray) 0, counter 126, true⟩) >>=
      fun y => pure (first20s y)) s) at hz
  simp only [runO_bind, mem_support_bind_iff] at hz
  obtain ⟨y₁, hy₁, y₂, hy₂, hz⟩ := hz
  rw [runO_pure, support_pure, Set.mem_singleton_iff] at hz
  obtain ⟨h1, -⟩ := cached_of_compX _ s hy₁
  obtain ⟨h2, hle⟩ := cached_of_compX _ y₁.2 hy₂
  rw [hz]
  exact ⟨y₁.1, y₂.1, hle h1, h2, rfl⟩

/-! ## The entries of a logged run -/

section Logged

variable {P : OCache → Scheme.Query → Prop}

/-- The entries of the logged run of a program over the hash oracles, with the hash family over
compression queries. -/
theorem entries_of_simulateQ_logging
    (hmono : ∀ s s' q, P s q → s.cache ≤ s'.cache → P s' q)
    (hq : ∀ p s, ∀ z ∈ support (runO (hashesC.query p) s), P z.2 ⟨p, z.1⟩)
    {α : Type} (Y : OracleComp Oracle.hashSpec α) (log : Array Scheme.Query) (s : OCache)
    (hlog : ∀ q ∈ log, P s q) {z : (α × Array Scheme.Query) × OCache}
    (hz : z ∈ support (runO ((simulateQ (⟨fun p => hashesC.logging.query p⟩ :
      QueryImpl Oracle.hashSpec (StateT (Array Scheme.Query) (OracleComp xSpec))) Y).run log) s)) :
    ∀ q ∈ z.1.2, P z.2 q := by
  induction Y using OracleComp.inductionOn generalizing log s with
  | pure a =>
    rw [simulateQ_pure, StateT.run_pure, runO_pure, support_pure, Set.mem_singleton_iff] at hz
    rw [hz]
    exact hlog
  | query_bind t k ih =>
    rw [simulateQ_bind, simulateQ_spec_query, StateT.run_bind] at hz
    change z ∈ support (runO ((hashesC.logging.query t).run log >>= _) s) at hz
    rw [logging_run, bind_assoc, runO_bind, mem_support_bind_iff] at hz
    obtain ⟨y, hy, hz⟩ := hz
    rw [pure_bind] at hz
    refine ih y.1 _ y.2 (fun q hq' => ?_) hz
    rcases Array.mem_push.mp hq' with h | rfl
    · exact hmono _ _ _ (hlog q h) (le_of_mem_support_run _ hy).2
    · exact hq t s y hy

/-- **The entries of the logged run of a function of the specification**, with the hash family
over compression queries. -/
theorem entries_of_logging
    (hmono : ∀ s s' q, P s q → s.cache ≤ s'.cache → P s' q)
    (hq : ∀ p s, ∀ z ∈ support (runO (hashesC.query p) s), P z.2 ⟨p, z.1⟩)
    {α : Type} {g : (m : Type → Type) → [Monad m] → Hashes m → m α} (hg : Natural g)
    (s : OCache) {z : (α × Array Scheme.Query) × OCache}
    (hz : z ∈ support (runO ((g (StateT (Array Scheme.Query) (OracleComp xSpec))
      hashesC.logging).run #[]) s)) :
    ∀ q ∈ z.1.2, P z.2 q := by
  have e := hg.simulateQ_oracle_hash (n := StateT (Array Scheme.Query) (OracleComp xSpec))
    ⟨fun p => hashesC.logging.query p⟩
  have e' : Hashes.ofImpl (⟨fun p => hashesC.logging.query p⟩ :
      QueryImpl Oracle.hashSpec (StateT (Array Scheme.Query) (OracleComp xSpec))) =
      hashesC.logging := rfl
  rw [e'] at e
  rw [← e] at hz
  exact entries_of_simulateQ_logging hmono hq _ #[] s (fun q hq' => by simp at hq') hz

/-- **The entries of the trace of a second stage.** -/
theorem entries_stage2
    (hmono : ∀ s s' q, P s q → s.cache ≤ s'.cache → P s' q)
    (hq : ∀ p s, ∀ z ∈ support (runO (hashesC.query p) s), P z.2 ⟨p, z.1⟩)
    (rootP : OracleComp xSpec Node)
    (sgnP : Node → Bytes → StateT prfSpec.QueryCache (OracleComp xSpec) (Option Bytes))
    (mode : Mode) (A : Security.Compression.Adversary) (S : Node) (s : OCache)
    {z : Stage2Out × OCache} (hz : z ∈ support (runO (stage2 rootP sgnP mode A S) s)) :
    ∀ q ∈ z.1.2.2.2, P z.2 q := by
  unfold stage2 at hz
  simp only [runO_bind, mem_support_bind_iff] at hz
  obtain ⟨y₁, -, y₂, -, y₃, hy₃, hz⟩ := hz
  rw [runO_pure, support_pure, Set.mem_singleton_iff] at hz
  rw [hz]
  exact entries_of_logging hmono hq
    (g := fun _ _ H => verifyMsg H (PublicKey.encode ⟨S, y₁.1⟩) y₂.1.1.1.1 y₂.1.1.1.2)
    ⟨fun F H => map_verifyMsg F H _ _ _⟩ y₂.2 hy₃

end Logged

/-- An entry of a trace at a point of F is an evaluation whose compressions are in the table. -/
def HoldsF (s : OCache) (q : Scheme.Query) : Prop :=
  ∀ (S : Node) (A : Address) (X y : Node), q = ⟨(Call.F S A X).point, y⟩ → FCached s S A X y

/-- An entry of a trace at a point of H is an evaluation whose compressions are in the table. -/
def HoldsH (s : OCache) (q : Scheme.Query) : Prop :=
  ∀ (S : Node) (A : Address) (L R y : Node), q = ⟨(Call.H S A L R).point, y⟩ →
    HCached s S A L R y

theorem holdsF_query (p : Point) (s : OCache) (z : p.Out × OCache)
    (hz : z ∈ support (runO (hashesC.query p) s)) : HoldsF z.2 ⟨p, z.1⟩ := by
  intro S A X y hq
  obtain ⟨u, s'⟩ := z
  injection hq with hp hy
  subst hp
  obtain rfl := eq_of_heq hy
  exact fCached_of_F S A X s hz

theorem holdsH_query (p : Point) (s : OCache) (z : p.Out × OCache)
    (hz : z ∈ support (runO (hashesC.query p) s)) : HoldsH z.2 ⟨p, z.1⟩ := by
  intro S A L R y hq
  obtain ⟨u, s'⟩ := z
  injection hq with hp hy
  subst hp
  obtain rfl := eq_of_heq hy
  exact hCached_of_H S A L R s hz

/-- **The entries of the trace of a second stage at a point of F** are evaluations whose
compressions are in the table at the end of the run. -/
theorem holdsF_stage2 (rootP : OracleComp xSpec Node)
    (sgnP : Node → Bytes → StateT prfSpec.QueryCache (OracleComp xSpec) (Option Bytes))
    (mode : Mode) (A : Security.Compression.Adversary) (S : Node) (s : OCache)
    {z : Stage2Out × OCache} (hz : z ∈ support (runO (stage2 rootP sgnP mode A S) s)) :
    ∀ q ∈ z.1.2.2.2, HoldsF z.2 q :=
  entries_stage2 (fun _ _ _ h hle S A X y hq => (h S A X y hq).mono hle) holdsF_query
    rootP sgnP mode A S s hz

/-- **The entries of the trace of a second stage at a point of H.** -/
theorem holdsH_stage2 (rootP : OracleComp xSpec Node)
    (sgnP : Node → Bytes → StateT prfSpec.QueryCache (OracleComp xSpec) (Option Bytes))
    (mode : Mode) (A : Security.Compression.Adversary) (S : Node) (s : OCache)
    {z : Stage2Out × OCache} (hz : z ∈ support (runO (stage2 rootP sgnP mode A S) s)) :
    ∀ q ∈ z.1.2.2.2, HoldsH z.2 q :=
  entries_stage2 (fun _ _ _ h hle S A L R y hq => (h S A L R y hq).mono hle) holdsH_query
    rootP sgnP mode A S s hz

end BonsaiProof.Compression
