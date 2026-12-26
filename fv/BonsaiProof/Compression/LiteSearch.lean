import BonsaiProof.Compression.ItsrHonD
import BonsaiProof.Compression.TKeeps
import BonsaiProof.Compression.LiteTrial

/-!
# Counting trials and selections in a signing search

The two counters pay for different things. Every trial can consume one
fresh digest point. Only the first accepted trial can add a kept tag.
These bounds hold pathwise, even for a repeated point or an exhausted
search, and require no distributional assumptions about the secret PRF.
-/

open OracleSpec OracleComp

namespace BonsaiProof.Compression

open BonsaiSpec.Scheme BonsaiSpec.Security.Compression BonsaiSpec.Concrete.Blake2 ROM

section Search

variable {α β : Type}

theorem runT_bind (a : OracleComp gameSpec α) (b : α → OracleComp gameSpec β)
    (s : OCache) :
    runT (a >>= b) s = runT a s >>= fun z => runT (b z.1) z.2 := by
  simp only [runT, tagged, simulateQ_bind, StateT.run_bind]

private theorem run_pure (a : α) (s : OCache) :
    runT (pure a) s = pure (a, s) := by simp [runT, tagged]

/-- A local invariant for any honest counter search with two cost measures.
A rejection must leave the second measure unchanged or smaller. -/
theorem search_counts (calls kept : OCache → ℕ)
    (attempt : UInt32 → OracleComp gameSpec (Option α))
    (step : ∀ c s, s.Logged → ∀ z ∈ support (runT (attempt c) s),
      z.2.Logged ∧ calls z.2 ≤ calls s + 1 ∧
      kept z.2 ≤ kept s + if z.1.isSome then 1 else 0)
    (fuel : ℕ) (c : UInt32) (s : OCache) (hs : s.Logged)
    (z : Option (UInt32 × α) × OCache)
    (hz : z ∈ support (runT (searchFrom attempt fuel c) s)) :
    z.2.Logged ∧ calls z.2 ≤ calls s + fuel ∧
      kept z.2 ≤ kept s + if z.1.isSome then 1 else 0 := by
  induction fuel generalizing c s with
  | zero =>
    rw [searchFrom, run_pure, support_pure, Set.mem_singleton_iff] at hz
    rw [hz]
    exact ⟨hs, le_rfl, le_rfl⟩
  | succ n ih =>
    rw [searchFrom, runT_bind, mem_support_bind_iff] at hz
    obtain ⟨⟨r, t⟩, ht, hz⟩ := hz
    obtain ⟨hl, hc, hk⟩ := step c s hs _ ht
    cases r with
    | none =>
      obtain ⟨hl', hc', hk'⟩ := ih (c + 1) t hl hz
      exact ⟨hl', hc'.trans (by change calls t ≤ calls s + 1 at hc; omega),
        hk'.trans (Nat.add_le_add_right hk _)⟩
    | some v =>
      change z ∈ support (runT (pure (some (c, v))) t) at hz
      rw [run_pure, support_pure, Set.mem_singleton_iff] at hz
      rw [hz]
      exact ⟨hl, hc.trans (by omega), hk⟩

end Search

namespace Lite

open BonsaiSpec.Lite BonsaiSpec.Security.Lite SchemeGame

/-- Non-digest hashes in an honest trial change neither counter. -/
private theorem outside {α : Type} (mode : Mode) (a : OracleComp gameSpec α)
    (h : AllQueriesSatisfy a (fun q => ∀ x, q = .inr x → digestFinal 100 x = false))
    {s : Cache} (hs : s.Logged) {z : α × Cache} (hz : z ∈ support (runT a s)) :
    z.2.Logged ∧ digestLog z.2 = digestLog s ∧ history mode z.2 = history mode s := by
  have ha : AllQueriesSatisfy (tagged true a)
      (fun q => ∀ o x, q = .inr (o, x) → finalD x = false) := by
    refine h.simulateQ fun t ht => ?_
    rcases t with n | x
    · exact (allQueriesSatisfy_query_iff _ _).2 fun _ _ he => by cases he
    · refine (allQueriesSatisfy_query_iff _ _).2 fun _ _ he => ?_
      cases he
      cases x <;> exact ht _ rfl
  refine run_induction_of_all ha (fun t => t.Logged ∧ digestLog t = digestLog s ∧
    history mode t = history mode s) ?_ ⟨hs, rfl, rfl⟩ hz
  intro t o x u ht hx hq
  have he := hq o x rfl
  refine ⟨logged_record ht.1 u, ?_, ?_⟩
  · rw [← ht.2.1]
    simp [digestLog, OwnedCache.record, he]
  · rw [← ht.2.2, history, keptTags_record ht.1 hx]
    simp [he, history]

private theorem outer_counts (mode : Mode) (R S : Node18) (I : Digest512)
    {s : Cache} (hs : s.Logged) {z : CvB × Cache}
    (hz : z ∈ support (runT (compressB (outer R S I)) s)) :
    z.2.Logged ∧ (digestLog z.2).length ≤ (digestLog s).length + 1 ∧
      (history mode z.2).length ≤ (history mode s).length +
        if profile.accepts mode (digest 64 z.1) then 1 else 0 := by
  erw [runT, tagged_compressB', simulateQ_spec_query] at hz
  cases hx : s.cache (.blake2b (outer R S I)) with
  | some u =>
    erw [ownedRomImpl_run_of_some true hx, support_pure, Set.mem_singleton_iff] at hz
    rw [hz]
    exact ⟨hs, Nat.le_add_right _ _, Nat.le_add_right _ _⟩
  | none =>
    erw [ownedRomImpl_run_of_none true hx, support_map] at hz
    obtain ⟨u, -, rfl⟩ := hz
    refine ⟨logged_record hs u, ?_, ?_⟩
    · simp [digestLog, OwnedCache.record, outer_class]
    · dsimp only
      rw [history, keptTags_record hs hx, outer_class]
      have he : answerTag (.blake2b (outer R S I)) u = tag (digest 64 u) := rfl
      rw [he, keep_tag]
      cases profile.accepts mode (digest 64 u) <;> simp [history]

/-- The keyed randomizer and the inner message hash never enter the
100-byte class. Only the outer call can add to the kept history. -/
theorem trial_counts (k : profile.Key) {msg : Bytes} (hm : msg.size < 2 ^ 64)
    (c : UInt32) {s : Cache} (hs : s.Logged) {z : Option (profile.Value × Digest512) × Cache}
    (hz : z ∈ support (runT (profile.randomizer hashes k msg c) s)) :
    z.2.Logged ∧ (digestLog z.2).length ≤ (digestLog s).length + 1 ∧
      (history k.mode z.2).length ≤ (history k.mode s).length +
        if z.1.isSome then 1 else 0 := by
  rw [Profile.randomizer, runT_bind, mem_support_bind_iff] at hz
  obtain ⟨⟨R, t⟩, ht, hz⟩ := hz
  have h := outside k.mode _ ?safe hs ht
  case safe =>
    unfold Profile.long
    refine allQueriesSatisfy_bind ?_ fun _ => allQueriesSatisfy_pure _ _
    exact hashWith_outside_digest (by decide) (by decide) _ _ _
      (by simp [profile, Profile.lite]; omega) (by simp [profile, Profile.lite])
  obtain ⟨hl, hd, hk⟩ := h
  dsimp only at hz hd hk hl
  erw [digest_compression, bind_assoc, runT_bind, mem_support_bind_iff] at hz
  obtain ⟨⟨I, t'⟩, hi, hz⟩ := hz
  have h := outside k.mode _ ?safe hl hi
  case safe =>
    exact hashWith_outside_digest (by decide) (by decide) _ _ _
      (by simp [Profile.Key.public, profile, Profile.lite]; omega) (fun _ _ => ivI_ne_ivD)
  obtain ⟨hl', hd', hk'⟩ := h
  dsimp only at hz hd' hk' hl'
  rw [bind_map_left, runT_bind, mem_support_bind_iff] at hz
  obtain ⟨⟨u, t''⟩, hu, hz⟩ := hz
  rw [run_pure, support_pure, Set.mem_singleton_iff] at hz
  obtain ⟨hl'', hd'', hk''⟩ := outer_counts k.mode R k.S I hl' hu
  dsimp only at hd'' hk''
  rw [hd', hd] at hd''
  rw [hk', hk] at hk''
  rw [hz]
  refine ⟨hl'', hd'', ?_⟩
  cases he : profile.accepts k.mode (digest 64 u) <;> simpa [he] using hk''

/-- Every requested search has a budget of one kept tag, even if the
subsequent WOTS search fails. Exhaustion of this search adds none. -/
theorem signing_search_counts (k : profile.Key) {msg : Bytes} (hm : msg.size < 2 ^ 64)
    {s : Cache} (hs : s.Logged) {z : Option (UInt32 × profile.Value × Digest512) × Cache}
    (hz : z ∈ support (runT (smallestCounter (profile.randomizer hashes k msg)) s)) :
    z.2.Logged ∧ (digestLog z.2).length ≤ (digestLog s).length + 2 ^ 32 ∧
      (history k.mode z.2).length ≤ (history k.mode s).length +
        if z.1.isSome then 1 else 0 :=
  search_counts (fun t => (digestLog t).length) (fun t => (history k.mode t).length)
    _ (fun c _ h _ => trial_counts k hm c h) (2 ^ 32) 0 s hs z hz

/-- A local accounting invariant at signing boundaries. The actual query
and signing counts can be smaller than their advertised limits. -/
structure SearchBudget (mode : Mode) (q n : ℕ) (s : Cache) : Prop where
  logged : s.Logged
  trials : (digestLog s).length ≤ q + n * 2 ^ 32
  selections : (history mode s).length ≤ n

namespace SearchBudget

variable {mode : Mode} {q n : ℕ} {s : Cache}

theorem empty : SearchBudget mode 0 0 OwnedCache.empty :=
  ⟨logged_empty, by simp [digestLog, OwnedCache.empty], by
    simp [history, keptTags, histTags, OwnedCache.empty]⟩

/-- Raise either allowance without changing the record. This also pays for
repeated calls and rejected requests which made no new entry. -/
theorem weaken (h : SearchBudget mode q n s) {q' n' : ℕ} (hq : q ≤ q') (hn : n ≤ n') :
    SearchBudget mode q' n' s :=
  ⟨h.logged, h.trials.trans (Nat.add_le_add hq (Nat.mul_le_mul_right _ hn)),
    h.selections.trans hn⟩

/-- A fresh paid query can consume a digest point but cannot add a kept tag. -/
theorem paid (h : SearchBudget mode q n s) {x : CQ} (hx : s.cache x = none)
    (u : compSpec.Range x) : SearchBudget mode (q + 1) n (s.record false x u) := by
  refine ⟨logged_record h.logged u, ?_, ?_⟩
  · have := h.trials
    cases he : finalD x <;> simp [digestLog, OwnedCache.record, he] at * <;> omega
  · rw [history, keptTags_record h.logged hx]
    simpa [history] using h.selections

/-- Honest computations outside the digest class spend neither budget. -/
theorem other {α : Type} (h : SearchBudget mode q n s) {a : OracleComp gameSpec α}
    (ha : AllQueriesSatisfy a (fun t => ∀ x, t = .inr x → digestFinal 100 x = false))
    {z : α × Cache} (hz : z ∈ support (runT a s)) : SearchBudget mode q n z.2 := by
  obtain ⟨hl, hd, hk⟩ := outside mode a ha h.logged hz
  exact ⟨hl, hd ▸ h.trials, hk ▸ h.selections⟩

/-- One signing request spends at most one selection and the full counter
range, without any assumption about successful signing. -/
theorem search (k : profile.Key) (h : SearchBudget k.mode q n s)
    {msg : Bytes} (hm : msg.size < 2 ^ 64)
    {z : Option (UInt32 × profile.Value × Digest512) × Cache}
    (hz : z ∈ support (runT (smallestCounter (profile.randomizer hashes k msg)) s)) :
    SearchBudget k.mode q (n + 1) z.2 := by
  obtain ⟨hl, hd, hk⟩ := signing_search_counts k hm h.logged hz
  refine ⟨hl, hd.trans ?_, hk.trans ?_⟩
  · rw [Nat.add_mul, one_mul, ← add_assoc]
    exact Nat.add_le_add_right h.trials _
  · exact Nat.add_le_add h.selections (by split <;> decide)

/-- The half-space condition for the independent trial estimate holds
through the standard budgets and well beyond. -/
theorem space (h : SearchBudget mode q n s) (hn : n ≤ 2 ^ 84)
    (hq : q + 2 ^ 116 ≤ 2 ^ 143) : (digestLog s).length ≤ 2 ^ 143 :=
  h.trials.trans (by omega)

end SearchBudget

end Lite
end BonsaiProof.Compression
