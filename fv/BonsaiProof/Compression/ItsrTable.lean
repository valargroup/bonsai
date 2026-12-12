import BonsaiProof.Compression.ItsrChain
import BonsaiProof.Compression.HopSeed
import BonsaiProof.Compression.HonestShape

/-!
# A composed hash read from the table

With a lazily sampled compression function, an honest hash leaves its compressions in the table,
and its value is the composed hash evaluated by lookups in the table at the end. This file has
the lookup evaluation of a program over compressions, and its relation to the run.

- `lookImpl`, `look`: a program over the compression oracles evaluated by lookups in a table;
  `none` if a compression is missing.
- `look_mono`: a larger table gives the same value.
- `run_tagged_of_look`: a program whose lookup evaluation has a value runs to that value and
  leaves the state.
- `look_of_mem_support_run`: after a run, the lookup evaluation in the final table is the
  result.
- `bTab`, `look_hashWith`: the lookup evaluation of an unkeyed hash of BLAKE2b is `hashWith` in
  the monad `Option` over the table of the compressions of BLAKE2b.
- `HonO`, `run_induction_honest`: a property of the state that a fresh sample of an honest hash
  keeps holds after every program without compression queries of its own.
-/

open OracleSpec OracleComp ENNReal

namespace BonsaiProof.Compression

open BonsaiSpec BonsaiSpec.Scheme BonsaiSpec.Concrete.Blake2 BonsaiSpec.Security
  BonsaiSpec.Security.Compression BonsaiProof.ROM

/-! ## Lookup evaluation -/

/-- The compression oracles answered by lookups in a table; uniform sampling has no answer. -/
def lookImpl (c : compSpec.QueryCache) : QueryImpl Security.Compression.gameSpec Option :=
  ⟨fun t => match t with
    | .inl _ => none
    | .inr x => c x⟩

/-- **A program over the compression oracles evaluated by lookups** in the table `c`. -/
def look {α : Type} (c : compSpec.QueryCache)
    (Y : OracleComp Security.Compression.gameSpec α) : Option α :=
  simulateQ (lookImpl c) Y

@[simp] theorem look_pure {α : Type} (c : compSpec.QueryCache) (a : α) :
    look c (pure a : OracleComp Security.Compression.gameSpec α) = some a := by
  simp [look]

theorem look_query_bind {α : Type} (c : compSpec.QueryCache)
    (t : Security.Compression.gameSpec.Domain)
    (k : Security.Compression.gameSpec.Range t → OracleComp Security.Compression.gameSpec α) :
    look c (liftM (Security.Compression.gameSpec.query t) >>= k) =
      (lookImpl c t).bind fun u => look c (k u) := by
  simp only [look, simulateQ_bind, simulateQ_spec_query]
  rfl

/-- A larger table gives the same value. -/
theorem look_mono {α : Type} {c c' : compSpec.QueryCache} (hle : c ≤ c')
    (Y : OracleComp Security.Compression.gameSpec α) {a : α} (h : look c Y = some a) :
    look c' Y = some a := by
  induction Y using OracleComp.inductionOn with
  | pure b => simpa using h
  | query_bind t k ih =>
    rw [look_query_bind] at h ⊢
    obtain ⟨u, hu, hk⟩ := Option.bind_eq_some_iff.mp h
    refine Option.bind_eq_some_iff.mpr ⟨u, ?_, ih u hk⟩
    rcases t with n | x
    · cases hu
    · exact hle hu

/-- **A program whose lookup evaluation has a value** runs to that value and leaves the state,
whoever owns its compressions. -/
theorem run_tagged_of_look {α : Type} (o : Bool)
    (Y : OracleComp Security.Compression.gameSpec α) (s : OCache) {a : α}
    (h : look s.cache Y = some a) :
    (simulateQ (ownedRomImpl Bool compSpec) (tagged o Y)).run s = pure (a, s) := by
  induction Y using OracleComp.inductionOn with
  | pure b =>
    obtain rfl : b = a := by simpa using h
    simp [tagged]
  | query_bind t k ih =>
    rw [look_query_bind] at h
    obtain ⟨u, hu, hk⟩ := Option.bind_eq_some_iff.mp h
    rcases t with n | x
    · cases hu
    · have hu' : s.cache x = some u := hu
      rw [tagged, simulateQ_bind, simulateQ_spec_query, simulateQ_bind, StateT.run_bind]
      change (simulateQ (ownedRomImpl Bool compSpec)
        (liftM (oSpec.query (.inr (o, x))))).run s >>= _ = _
      rw [simulateQ_spec_query, ownedRomImpl_run_of_some o hu', pure_bind]
      exact ih u hk

/-- A program over the compression oracles makes no uniform sample. -/
def NoUnifC : Security.Compression.gameSpec.Domain → Prop := fun t => ∃ x, t = .inr x

/-- **After a run, the lookup evaluation in the final table is the result**, for a program that
makes no uniform sample. -/
theorem look_of_mem_support_run {α : Type} (o : Bool)
    {Y : OracleComp Security.Compression.gameSpec α} (hY : AllQueriesSatisfy Y NoUnifC)
    (s : OCache) {z : α × OCache}
    (hz : z ∈ support ((simulateQ (ownedRomImpl Bool compSpec) (tagged o Y)).run s)) :
    look z.2.cache Y = some z.1 := by
  induction Y using OracleComp.inductionOn generalizing s with
  | pure b =>
    simp only [tagged, simulateQ_pure, StateT.run_pure, support_pure,
      Set.mem_singleton_iff] at hz
    rw [hz]
    simp
  | query_bind t k ih =>
    rw [allQueriesSatisfy_query_bind_iff] at hY
    obtain ⟨x, rfl⟩ := hY.1
    rw [tagged, simulateQ_bind, simulateQ_spec_query, simulateQ_bind, StateT.run_bind,
      mem_support_bind_iff] at hz
    obtain ⟨y, hy, hz⟩ := hz
    change y ∈ support ((simulateQ (ownedRomImpl Bool compSpec)
      (liftM (oSpec.query (.inr (o, x))))).run s) at hy
    rw [simulateQ_spec_query] at hy
    have hyc : y.2.cache x = some y.1 := by
      cases hx : s.cache x with
      | some u =>
        rw [ownedRomImpl_run_of_some o hx, support_pure, Set.mem_singleton_iff] at hy
        rw [hy]
        exact hx
      | none =>
        rw [ownedRomImpl_run_of_none o hx, support_map] at hy
        obtain ⟨u, -, rfl⟩ := hy
        exact QueryCache.cacheQuery_self _ _ _
    have hle := (le_of_mem_support_run _ hz).2
    rw [look_query_bind]
    exact Option.bind_eq_some_iff.mpr ⟨y.1, hle hyc, ih y.1 (hY.2 y.1) y.2 hz⟩

/-! ## Unkeyed hashes of BLAKE2b -/

/-- The table of the compressions of BLAKE2b. -/
def bTab (c : compSpec.QueryCache) : Input UInt64 → Option CvB := fun x => c (.blake2b x)

/-- The lookup evaluation as a monad morphism. -/
def lookHom (c : compSpec.QueryCache) :
    OracleComp Security.Compression.gameSpec →ᵐ Option := simulateQ' (lookImpl c)

/-- **The lookup evaluation of a hash of BLAKE2b** is `hashWith` over the table. -/
theorem look_hashWith (c : compSpec.QueryCache) (nn : ℕ) (key person msg : Array UInt8) :
    look c (hashWith compressB nn key person msg :
      OracleComp Security.Compression.gameSpec _) = hashWith (bTab c) nn key person msg := by
  have h := hashWith_map (lookHom c) (compressB (m := OracleComp Security.Compression.gameSpec))
    nn key person msg
  have e : (fun x => lookHom c (compressB x : OracleComp Security.Compression.gameSpec _)) =
      bTab c := funext fun x => by
    change simulateQ (lookImpl c) (liftM (Security.Compression.gameSpec.query (.inr (.blake2b x))))
      = _
    rw [simulateQ_spec_query]
    rfl
  rw [e] at h
  exact h

/-- A hash of BLAKE2b makes no uniform sample. -/
theorem noUnif_hashWith (nn : ℕ) (key person msg : Array UInt8) :
    AllQueriesSatisfy (hashWith compressB nn key person msg :
      OracleComp Security.Compression.gameSpec _) NoUnifC :=
  allQueriesSatisfy_bind (compressBlocksWith_all _ NoUnifC
    (fun _ => (allQueriesSatisfy_query_iff _ _).2 ⟨_, rfl⟩) _ _ _ _)
    fun _ => allQueriesSatisfy_pure _ _

/-! ## Programs without compression queries of their own -/

/-- A query that is no compression with the owner of the program. -/
def HonO : oSpec.Domain → Prop := fun t => ∀ x, t ≠ .inr (false, x)

/-- **Induction over the fresh samples of honest hashes.** A property of the state that a fresh
sample with the honest owner keeps holds after every run of a program whose compressions all
have the honest owner. -/
theorem run_induction_honest {α : Type} {oa : OracleComp oSpec α}
    (hall : AllQueriesSatisfy oa HonO) (P : OCache → Prop)
    (hP : ∀ s x u, P s → s.cache x = none → P (s.record true x u)) {s : OCache} (hs : P s)
    {z : α × OCache} (hz : z ∈ support ((simulateQ (ownedRomImpl Bool compSpec) oa).run s)) :
    P z.2 := by
  induction oa using OracleComp.inductionOn generalizing s with
  | pure a =>
    rw [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    rwa [hz]
  | query_bind t k ih =>
    rw [allQueriesSatisfy_query_bind_iff] at hall
    rw [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at hz
    obtain ⟨y, hy, hz⟩ := hz
    refine ih y.1 (hall.2 y.1) ?_ hz
    rcases step_cases t s hy with e | ⟨o, x, u, rfl, hx, e⟩
    · rwa [e]
    · rw [e]
      cases o with
      | true => exact hP s x u hs hx
      | false => exact absurd rfl (hall.1 x)

/-- The compressions of an honest hash have the honest owner. -/
theorem honO_tagged {α : Type} (Y : OracleComp Security.Compression.gameSpec α) :
    AllQueriesSatisfy (tagged (Ω := Bool) true Y) HonO := by
  induction Y using OracleComp.inductionOn with
  | pure a => simp [tagged]
  | query_bind t k ih =>
    rw [tagged, simulateQ_bind, simulateQ_spec_query]
    refine allQueriesSatisfy_bind ?_ ih
    rcases t with n | x
    · exact (allQueriesSatisfy_query_iff _ _).2 fun x h => by cases h
    · exact (allQueriesSatisfy_query_iff _ _).2 fun x h => by cases h

/-- **A property that a fresh sample of an honest hash keeps** holds after an honest hash. -/
theorem honQ_induction (p : Point) (P : OCache → Prop)
    (hP : ∀ s x u, P s → s.cache x = none → P (s.record true x u)) {s : OCache} (hs : P s)
    {z : p.Out × OCache} (hz : z ∈ support (runO (honQ p) s)) : P z.2 := by
  rw [honQ, runO_query] at hz
  exact run_induction_honest (honO_tagged _) P hP hs hz

end BonsaiProof.Compression
