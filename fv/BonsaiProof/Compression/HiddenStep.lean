import BonsaiProof.Compression.HiddenInput

/-!
# Lookups of the compression function without a log entry

Lemmas for the hops of the compression model with hidden inputs
(`BonsaiProof/Compression/HiddenInput.lean`): the answer to a refused query, a lookup of the
lazily sampled compression function that adds nothing to the log, and the merged table at a
point that is not the point of an answered challenge.

- `junkS`: the answer to a refused query.
- `peekS`, `peekS_of_some`, `peekS_of_none`, `peekS_cases`: the lazily sampled compression
  function at a point of BLAKE2s, without a log entry. A lookup leaves the state, or adds one
  point to the table and nothing to the log.
- `cacheQueryC_ne_none`, `ne_none_of_cacheQueryC`: a new answer in the table keeps the cached
  points, and adds only its own.
- `hidIdx_some`, `mergeCache_eq_of_none`, `mergeCache_cacheQuery_of_none`: the merged table at a
  point that is not the point of an answered challenge, and a fresh answer there.
-/

open OracleSpec OracleComp ENNReal

namespace BonsaiProof.Compression

open BonsaiSpec BonsaiSpec.Scheme BonsaiSpec.Security BonsaiSpec.Security.Compression
  BonsaiProof.ROM

/-- The answer to a refused query. -/
def junkS : Vector UInt32 8 := Vector.replicate 8 0

/-- The lazily sampled compression function at a point of BLAKE2s, without a log entry. -/
noncomputable def peekS (y : Input UInt32) (s : OCache) : ProbComp (Vector UInt32 8 × OCache) :=
  (fun z => (z.1, (⟨z.2, s.log⟩ : OCache))) <$>
    (compSpec.randomOracle (.blake2s y)).run s.cache

theorem peekS_of_some {y : Input UInt32} {s : OCache} {u : Vector UInt32 8}
    (h : s.cache (.blake2s y) = some u) : peekS y s = pure (u, s) := by
  rw [peekS, OracleSpec.randomOracle, QueryImpl.withCaching_run_some _ h]
  rfl

theorem peekS_of_none {y : Input UInt32} {s : OCache} (h : s.cache (.blake2s y) = none) :
    peekS y s = (fun u : Vector UInt32 8 =>
      (u, (⟨s.cache.cacheQuery (.blake2s y) u, s.log⟩ : OCache))) <$>
        ($ᵗ Vector UInt32 8 : ProbComp _) := by
  rw [peekS, OracleSpec.randomOracle, QueryImpl.withCaching_run_none _ h]
  exact Functor.map_map _ _ _

/-- A lookup leaves the state, or adds one point to the table and nothing to the log. -/
theorem peekS_cases {y : Input UInt32} {s : OCache} {z : Vector UInt32 8 × OCache}
    (hz : z ∈ support (peekS y s)) :
    z.2 = s ∨ (s.cache (.blake2s y) = none ∧ ∃ u : Vector UInt32 8,
      z.2 = ⟨s.cache.cacheQuery (.blake2s y) u, s.log⟩) := by
  cases hc : s.cache (.blake2s y) with
  | some v =>
    rw [peekS_of_some hc, support_pure, Set.mem_singleton_iff] at hz
    exact .inl (by rw [hz])
  | none =>
    rw [peekS_of_none hc, support_map] at hz
    obtain ⟨u, -, rfl⟩ := hz
    exact .inr ⟨rfl, u, rfl⟩

theorem cacheQueryC_ne_none {c : compSpec.QueryCache} {x x' : Security.Compression.Query}
    (u : compSpec.Range x) (h : c x' ≠ none) : (c.cacheQuery x u) x' ≠ none := by
  by_cases e : x' = x
  · subst e
    rw [QueryCache.cacheQuery_self]
    exact Option.some_ne_none _
  · rwa [QueryCache.cacheQuery_of_ne _ _ e]

theorem ne_none_of_cacheQueryC {c : compSpec.QueryCache} {x x' : Security.Compression.Query}
    {u : compSpec.Range x} (h : (c.cacheQuery x u) x' ≠ none) (e : x' ≠ x) : c x' ≠ none := by
  rwa [QueryCache.cacheQuery_of_ne _ _ e] at h

section Step

variable {I Sct : Type} [DecidableEq I] (pt : I → Sct → Input UInt32) (sec : I → Sct)

variable {pt sec}

omit [DecidableEq I] in
theorem hidIdx_some {y : Input UInt32} {i : I} (h : hidIdx pt sec y = some i) :
    pt i (sec i) = y := by
  unfold hidIdx at h
  split_ifs at h with hex
  have := Classical.choose_spec hex
  rwa [Option.some.inj h] at this

omit [DecidableEq I] in
/-- The merged table at a point that is not the point of an answered challenge. -/
theorem mergeCache_eq_of_none (c : compSpec.QueryCache) (d : (hidSpec I).QueryCache)
    {x : Security.Compression.Query} (hx : ∀ i, x = .blake2s (pt i (sec i)) → d i = none) :
    mergeCache pt sec c d x = c x := by
  cases x with
  | blake2s y =>
    change (match hidIdx pt sec y with
      | some i' => (d i').orElse fun _ => c (.blake2s y)
      | none => c (.blake2s y) : Option (Vector UInt32 8)) = _
    cases hi : hidIdx pt sec y with
    | none => rfl
    | some i' =>
      have h := hx i' (by rw [hidIdx_some hi])
      simp only [h]
      rfl
  | blake2b y => rfl

omit [DecidableEq I] in
/-- A fresh answer of the compression function, outside the points of the answered
challenges. -/
theorem mergeCache_cacheQuery_of_none (c : compSpec.QueryCache) (d : (hidSpec I).QueryCache)
    {x : Security.Compression.Query} (hx : ∀ i, x = .blake2s (pt i (sec i)) → d i = none)
    (u : x.Out) :
    mergeCache pt sec (c.cacheQuery x u) d = (mergeCache pt sec c d).cacheQuery x u := by
  ext y : 1
  by_cases hy : y = x
  · subst hy
    rw [mergeCache_eq_of_none _ _ hx, QueryCache.cacheQuery_self, QueryCache.cacheQuery_self]
  · rw [QueryCache.cacheQuery_of_ne _ _ hy]
    cases y with
    | blake2s y =>
      change (match hidIdx pt sec y with
        | some i' => (d i').orElse fun _ => (c.cacheQuery x u) (.blake2s y)
        | none => (c.cacheQuery x u) (.blake2s y) : Option (Vector UInt32 8)) =
        (match hidIdx pt sec y with
        | some i' => (d i').orElse fun _ => c (.blake2s y)
        | none => c (.blake2s y) : Option (Vector UInt32 8))
      rw [QueryCache.cacheQuery_of_ne _ _ hy]
    | blake2b y => exact QueryCache.cacheQuery_of_ne _ _ hy

end Step

end BonsaiProof.Compression
