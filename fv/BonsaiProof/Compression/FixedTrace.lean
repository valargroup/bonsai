import BonsaiProof.Compression.Transcript
import BonsaiSpec.Scheme.Counter
import BonsaiProof.Compression.ItsrTable

/-!
# Reading a first-access record at a fixed table

A program that asks for a point leaves the point in the cache. Its
value is the one given by the fixed table, and the log records its
first owner, which can differ from the latest caller.
-/

open OracleSpec OracleComp

namespace BonsaiProof.Compression.SchemeGame.FixedTrace

open BonsaiSpec.Security.Compression ROM

variable (g : Table) {α β : Type}

abbrev run (p : OracleComp Spec α) (s : Cache) :=
  simulateQ (tableImpl g) ((simulateQ (traceImpl Bool compSpec) p).run s)

theorem bind {a : OracleComp Spec α} {f : α → OracleComp Spec β} {s : Cache} {z : β × Cache} :
    z ∈ support (run g (a >>= f) s) ↔
      ∃ y ∈ support (run g a s), z ∈ support (run g (f y.1) y.2) := by
  rw [run, simulateQ_bind, StateT.run_bind, simulateQ_bind, mem_support_bind_iff]

theorem project {a : OracleComp Spec α} {s : Cache} {z : α × Cache}
    (hz : z ∈ support (run g a s)) :
    z.1 ∈ support (simulateQ (tableImpl g) (erase a)) := by
  rw [← trace_erase a s, simulateQ_map, support_map]
  exact ⟨z, hz, rfl⟩

def Seen (s : Cache) (x : BonsaiSpec.Security.Compression.Query) :=
  s.cache x = some (g x) ∧ ∃ o, (o, x) ∈ s.log

def Good (s : Cache) := ∀ x, s.cache x ≠ none → Seen g s x

theorem empty : Good g OwnedCache.empty := by
  intro x h
  exact (h rfl).elim

def advance (s : Cache) (o : Bool) (x : BonsaiSpec.Security.Compression.Query) :=
  if (s.cache x).isSome then s else s.record o x (g x)

theorem query (o : Bool) (x : BonsaiSpec.Security.Compression.Query) (s : Cache) :
    run g (liftM (Spec.query (.inr (o, x))) : OracleComp Spec _) s =
      pure (g x, advance g s o x) := by
  rw [run, simulateQ_spec_query]
  change simulateQ (tableImpl g) ((fun u => (u, if (s.cache x).isSome then s else
    s.record o x u)) <$> (liftM (gameSpec.query (.inr x)) : OracleComp gameSpec _)) = _
  rw [simulateQ_map, simulateQ_spec_query]
  change (fun u => (u, if (s.cache x).isSome then s else s.record o x u)) <$>
    (pure (g x) : ProbComp _) = _
  rw [map_pure]
  rfl

theorem step {s : Cache} (hs : Good g s) (o : Bool) (x : BonsaiSpec.Security.Compression.Query) :
    Good g (advance g s o x) ∧ Seen g (advance g s o x) x ∧
      ∀ y, Seen g s y → Seen g (advance g s o x) y := by
  unfold advance
  split
  · rename_i h
    exact ⟨hs, hs _ (Option.isSome_iff_ne_none.mp h), fun _ h => h⟩
  rename_i h
  have hn : s.cache x = none := by simpa using h
  have he : Seen g (s.record o x (g x)) x :=
    ⟨by simp [OwnedCache.record], o, List.mem_cons_self⟩
  have hm : ∀ y, Seen g s y → Seen g (s.record o x (g x)) y := by
    rintro y ⟨hy, b, hb⟩
    exact ⟨(show s.cache ≤ (s.record o x (g x)).cache from QueryCache.le_cacheQuery _ hn) hy, b, List.mem_cons_of_mem _ hb⟩
  refine ⟨?_, he, hm⟩
  intro y hy
  rcases (QueryCache.isSome_cacheQuery_apply_iff _ _).mp
    (Option.isSome_iff_ne_none.mpr hy) with rfl | h
  · exact he
  · exact hm _ (hs _ (Option.isSome_iff_ne_none.mp h))

theorem preserves {a : OracleComp Spec α} {s : Cache} (hs : Good g s) {z : α × Cache}
    (hz : z ∈ support (run g a s)) :
    Good g z.2 ∧ ∀ x, Seen g s x → Seen g z.2 x := by
  induction a using OracleComp.inductionOn generalizing s with
  | pure v =>
    simp [run] at hz
    rw [hz]
    exact ⟨hs, fun _ h => h⟩
  | query_bind t f ih =>
    obtain ⟨y, hy, hz⟩ := (bind g).mp hz
    rcases t with n | ⟨o, x⟩
    · have he : y.2 = s := by
        rw [run, simulateQ_spec_query] at hy
        change y ∈ support (simulateQ (tableImpl g) ((fun u => (u, s)) <$>
          (liftM (gameSpec.query (.inl n)) : OracleComp gameSpec _))) at hy
        rw [simulateQ_map, support_map] at hy
        obtain ⟨_, -, rfl⟩ := hy
        rfl
      rw [he] at hz
      exact ih y.1 hs hz
    · rw [query, support_pure, Set.mem_singleton_iff] at hy
      subst y
      obtain ⟨hs', -, hm⟩ := step g hs o x
      obtain ⟨hz', ht⟩ := ih _ hs' hz
      exact ⟨hz', fun y h => ht y (hm y h)⟩

abbrev atOwner (o : Bool) (a : OracleComp gameSpec α) (s : Cache) :=
  run g (tagged o a) s

variable {o : Bool} {s : Cache}

theorem seq {a : OracleComp gameSpec α} {f : α → OracleComp gameSpec β} {z : β × Cache} :
    z ∈ support (atOwner g o (a >>= f) s) ↔
      ∃ y ∈ support (atOwner g o a s), z ∈ support (atOwner g o (f y.1) y.2) := by
  unfold atOwner tagged
  rw [simulateQ_bind]
  exact bind g

theorem value {a : OracleComp gameSpec α} {z : α × Cache}
    (hz : z ∈ support (atOwner g o a s)) (v : α)
    (he : simulateQ (tableImpl g) a = pure v) : z.1 = v := by
  have h := project g hz
  rw [erase_tagged, he, support_pure, Set.mem_singleton_iff] at h
  exact h

open BonsaiSpec.Scheme

/-- The winning trial is a subcomputation of the search, even if a
subsequent search fails. The fixed-table condition is local to one trial. -/
theorem selected {a : UInt32 → OracleComp gameSpec (Option α)}
    {b : UInt32 → Id (Option α)} (he : ∀ i, simulateQ (tableImpl g) (a i) = pure (b i).run)
    {v : α} {i j : UInt32} {n : ℕ} (hb : (searchFrom b n j).run = some (i, v))
    (hs : Good g s) {z : Option (UInt32 × α) × Cache}
    (hz : z ∈ support (atOwner g o (searchFrom a n j) s)) :
    ∃ t u, Good g t ∧ (some v, u) ∈ support (atOwner g o (a i) t) ∧
      ∀ x, Seen g u x → Seen g z.2 x := by
  induction n generalizing j s with
  | zero => simp [searchFrom] at hb
  | succ n ih =>
    rw [searchFrom, seq] at hz
    obtain ⟨⟨r,t⟩, ht, hz⟩ := hz
    have e : r = (b j).run := value g ht _ (he j)
    obtain ⟨ht', -⟩ := preserves g hs ht
    simp only [searchFrom, Id.run_bind, ← e] at hb
    cases r with
    | none => exact ih hb ht' hz
    | some w =>
      cases hb
      exact ⟨s, t, hs, ht, (preserves g ht' hz).2⟩

theorem extends_cache {a : OracleComp Spec α} {z : α × Cache}
    (hs : Good g s) (hz : z ∈ support (run g a s)) : s.cache ≤ z.2.cache := by
  intro x v hv
  have h := hs x (Option.ne_none_iff_isSome.mpr (by simp [hv]))
  exact ((preserves g hs hz).2 x h).1.trans (h.1.symm.trans hv)

/-- Replay a deterministic computation in the final cache. A fixed-table
run returns the answers it actually read, including hits from earlier runs. -/
theorem replay {a : OracleComp gameSpec α} (ha : AllQueriesSatisfy a NoUnifC)
    {z : α × Cache} (hs : Good g s) (hz : z ∈ support (atOwner g o a s)) :
    look z.2.cache a = some z.1 := by
  induction a using OracleComp.inductionOn generalizing s with
  | pure v =>
    simp [atOwner, run, tagged] at hz
    rw [hz, look_pure]
  | query_bind t f ih =>
    rw [allQueriesSatisfy_query_bind_iff] at ha
    obtain ⟨x, rfl⟩ := ha.1
    obtain ⟨y, hy, hz⟩ := (seq g).mp hz
    change y ∈ support (run g (liftM (Spec.query (.inr (o, x)))) s) at hy
    rw [query, support_pure, Set.mem_singleton_iff] at hy
    subst y
    obtain ⟨hg, he, -⟩ := step g hs o x
    rw [look_query_bind]
    exact Option.bind_eq_some_iff.mpr ⟨g x, extends_cache g hg hz he.1, ih _ (ha.2 _) hg hz⟩

/-- A fixed continuation is also possible under lazy sampling when the
prefix cache agrees with the table. This lets local cache invariants
proved for the lazy experiment be reused inside a fixed transcript. -/
theorem lazy_support {a : OracleComp Spec α} {z : α × Cache}
    (hs : Good g s) (hz : z ∈ support (run g a s)) :
    z ∈ support ((simulateQ (ownedRomImpl Bool compSpec) a).run s) := by
  induction a using OracleComp.inductionOn generalizing s with
  | pure v => simpa [run] using hz
  | query_bind t f ih =>
    obtain ⟨y, hy, hz⟩ := (bind g).mp hz
    rw [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff]
    refine ⟨y, ?_, ih _ (preserves g hs hy).1 hz⟩
    rcases t with i | ⟨o,x⟩
    · rw [run, simulateQ_spec_query] at hy
      change y ∈ support (simulateQ (tableImpl g) ((fun r => (r, s)) <$>
        (liftM (gameSpec.query (.inl i)) : OracleComp gameSpec _))) at hy
      rw [simulateQ_map, simulateQ_spec_query] at hy
      rw [ownedRomImpl_run_inl]
      exact hy
    · rw [query, support_pure, Set.mem_singleton_iff] at hy
      subst y
      cases hx : s.cache x with
      | none =>
        rw [ownedRomImpl_run_of_none o hx, support_map]
        exact ⟨g x, mem_support_uniformSample _, by simp [advance, hx]⟩
      | some v =>
        have he := (hs x (by simp [hx])).1
        rw [ownedRomImpl_run_of_some o he, support_pure, Set.mem_singleton_iff]
        simp [advance, hx]

end BonsaiProof.Compression.SchemeGame.FixedTrace
