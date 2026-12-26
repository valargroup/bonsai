import BonsaiProof.Compression.LiteOpen

/-!
# Opening losses for both Lite secret families

An endpoint committed by the oracle can be challenged and then opened
adaptively. The oracle answers at an unreleased start using the real
compression table. On the ideal side it defers the start. Only ordinary
calls of the endpoint class can increase the loss. The bound counts
queries in the program and requires no expectation estimate from a
joint distribution.

A challenge can fill the real cache before a subsequent guess. Use the
full query log for extraction, including those repeats. On the ideal side
every ordinary query leaves its point in the cache. Only the number of
distinct points in the shorter first-access log enters the cost.
-/

open OracleSpec OracleComp ENNReal

namespace BonsaiProof.Compression

open BonsaiSpec.Security.Compression ROM

namespace Opening

variable {I Sct : Type} [DecidableEq I] (pt : I → Sct → Input UInt32)
  (sec : I → Sct) (shape : BonsaiSpec.Security.Compression.Query → Bool)

/-- Direct calls, excluding challenge and opening operations. -/
def charged : oSpec.Domain ⊕ (I ⊕ I) → Bool
  | .inl (.inr (_, x)) => shape x
  | _ => false

theorem step {st : OState I} (hl : st.1.1.Logged) (t : (ooSpec I Sct).Domain)
    {z : (ooSpec I Sct).Range t × OState I} (hz : z ∈ support ((idealO pt sec t).run st)) :
    z.2.1.1.Logged ∧
    (z.2.1.1.log.countP fun e => shape e.2) ≤ (st.1.1.log.countP fun e => shape e.2) +
      if charged shape t then 1 else 0 := by
  rcases t with t | i | i
  · rw [idealO_run_inl, support_map] at hz
    obtain ⟨y, hy, rfl⟩ := hz
    dsimp only
    rcases step_cases t st.1.1 hy with e | ⟨o, x, u, rfl, _, e⟩
    · rw [e]
      exact ⟨hl, Nat.le_add_right _ _⟩
    · rw [e]
      exact ⟨logged_record hl u, by simp [OwnedCache.record, List.countP_cons, charged]; exact le_rfl⟩
  · rw [idealO_run_hid] at hz
    split at hz
    · rw [support_map] at hz
      obtain ⟨_, -, rfl⟩ := hz
      exact ⟨hl, le_rfl⟩
    · rw [support_pure, Set.mem_singleton_iff] at hz
      subst z
      exact ⟨hl, le_rfl⟩
  · rw [idealO_run_open] at hz
    split at hz <;> rw [support_pure, Set.mem_singleton_iff] at hz <;> subst z
    · unfold openStep
      split
      · refine ⟨?_, le_rfl⟩
        intro e he
        exact (QueryCache.isSome_cacheQuery_apply_iff _ _).mpr (.inr (hl e he))
      · exact ⟨hl, le_rfl⟩
    · exact ⟨hl, le_rfl⟩

theorem record {α : Type} (a : OracleComp (ooSpec I Sct) α) {q : ℕ}
    (hq : IsQueryBoundP a (charged shape · = true) q)
    {st : OState I} (hl : st.1.1.Logged) {z : α × OState I}
    (hz : z ∈ support ((simulateQ (idealO pt sec) a).run st)) :
    z.2.1.1.Logged ∧ (z.2.1.1.log.countP fun e => shape e.2) ≤
      (st.1.1.log.countP fun e => shape e.2) + q := by
  induction a using OracleComp.inductionOn generalizing st q with
  | pure x =>
    rw [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    rw [hz]
    exact ⟨hl, Nat.le_add_right _ _⟩
  | query_bind t f ih =>
    rw [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at hz
    rw [isQueryBoundP_query_bind_iff] at hq
    obtain ⟨y, hy, hz⟩ := hz
    obtain ⟨hl', hcount⟩ := step pt sec shape hl t hy
    obtain ⟨hz', htail⟩ := ih y.1 (hq.2 y.1) hl' hz
    refine ⟨hz', htail.trans ?_⟩
    split_ifs at * <;> simp_all only [not_true_eq_false, false_or] <;> omega

theorem retained (x : BonsaiSpec.Security.Compression.Query) (o : Bool)
    {st : OState I} (t : (ooSpec I Sct).Domain)
    {z : (ooSpec I Sct).Range t × OState I} (hz : z ∈ support ((idealO pt sec t).run st))
    (h : t = .inl (.inr (o, x)) ∨ st.1.1.cache x ≠ none) :
    z.2.1.1.cache x ≠ none := by
  rcases t with (n | ⟨b, y⟩) | i | i
  · rw [idealO_run_inl, ownedRomImpl_run_inl, support_map] at hz
    obtain ⟨y, hy, rfl⟩ := hz
    rw [support_map] at hy
    obtain ⟨_, -, rfl⟩ := hy
    exact h.resolve_left (by simp)
  · rw [idealO_run_inl, support_map] at hz
    obtain ⟨u, hu, rfl⟩ := hz
    cases he : st.1.1.cache y with
    | some v =>
      rw [ownedRomImpl_run_of_some b he, support_pure, Set.mem_singleton_iff] at hu
      rw [hu]
      rcases h with h | h
      · cases h
        exact Option.ne_none_iff_isSome.mpr (by simp [he])
      · exact h
    | none =>
      rw [ownedRomImpl_run_of_none b he, support_map] at hu
      obtain ⟨v, -, rfl⟩ := hu
      apply Option.isSome_iff_ne_none.mp
      apply (QueryCache.isSome_cacheQuery_apply_iff _ _).mpr
      rcases h with h | h
      · cases h
        exact .inl rfl
      · exact .inr (Option.isSome_iff_ne_none.mpr h)
  · have hc := h.resolve_left (by simp)
    rw [idealO_run_hid] at hz
    split at hz
    · rw [support_map] at hz
      obtain ⟨_, -, rfl⟩ := hz
      exact hc
    · rw [support_pure, Set.mem_singleton_iff] at hz
      rw [hz]
      exact hc
  · have hc := h.resolve_left (by simp)
    rw [idealO_run_open] at hz
    split at hz <;> rw [support_pure, Set.mem_singleton_iff] at hz <;> subst z
    · unfold openStep
      split
      · exact Option.isSome_iff_ne_none.mp ((QueryCache.isSome_cacheQuery_apply_iff _ _).mpr
          (.inr (Option.isSome_iff_ne_none.mpr hc)))
      · exact hc
    · exact hc

theorem calls {α : Type} (a : OracleComp (ooSpec I Sct) α) (x : BonsaiSpec.Security.Compression.Query)
    (o : Bool) {st : OState I} {z : (α × QueryLog (ooSpec I Sct)) × OState I}
    (hz : z ∈ support ((simulateQ (idealO pt sec) a.withQueryLog).run st))
    (h : Sum.inl (Sum.inr (o, x)) ∈ z.1.2.map Sigma.fst ∨ st.1.1.cache x ≠ none) :
    z.2.1.1.cache x ≠ none := by
  induction a using OracleComp.inductionOn generalizing st z with
  | pure v =>
    rw [withQueryLog_pure, simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    subst z
    exact h.resolve_left (by simp)
  | query_bind t f ih =>
    simp only [withQueryLog_bind, withQueryLog_query, simulateQ_bind, simulateQ_pure,
      simulateQ_map, simulateQ_spec_query, StateT.run_bind, StateT.run_pure, StateT.run_map,
      mem_support_bind_iff, support_map, Set.mem_image] at hz
    obtain ⟨y, hy, u, hu, rfl⟩ := hz
    obtain ⟨v, hv, hy⟩ := hy
    rw [support_pure, Set.mem_singleton_iff] at hy
    subst y
    apply ih v.1 hu
    simp only [Prod.map, List.singleton_append, List.map_cons, List.mem_cons] at h
    exact or_iff_not_imp_left.mpr fun hn => retained pt sec x o t hv
      (h.imp_left fun e => (e.resolve_right hn).symm)

end Opening

namespace Lite

noncomputable local instance : SampleableType (Endpoint → Node18) :=
  SampleableType.piOfFintype (fun _ : Endpoint => Node18)

/-- A hidden FORS or WOTS start is supplied to an ordinary compression
at its own address before that start is ever opened. -/
def Unopened (cv : Vector UInt32 8) (sec : Endpoint → Node18)
    (log : QueryLog (ooSpec Endpoint Node18)) (marks : OMarks Endpoint) :=
  ∃ i o, marks i = some false ∧
    Sum.inl (Sum.inr (o, .blake2s (endpointInput cv i (sec i)))) ∈ log.map Sigma.fst

theorem hidden_bound (cv : Vector UInt32 8) {α : Type}
    (a : OracleComp (ooSpec Endpoint Node18) α) {q : ℕ}
    (hq : IsQueryBoundP a (Opening.charged (endpointShape cv) · = true) q) :
    Pr{let sec ← ($ᵗ (Endpoint → Node18) : ProbComp _)
       let z ← (simulateQ (realO (endpointInput cv) sec) a.withQueryLog).run (OwnedCache.empty, fun _ => none)}[
         Unopened cv sec z.1.2 z.2.2] ≤ 1 / 2 ^ 144 * q := by
  classical
  refine le_trans (prEvent_realO_le_badM (pt := endpointInput cv)
    (fun _ _ _ _ h => (endpoint_inj h).1) (endpoint_guess cv) (endpointShape cv)
    (fun i r => decide_eq_true ⟨i, r, rfl⟩) a.withQueryLog OwnedCache.empty covered_empty
    (fun sec z => Unopened cv sec z.1.2 z.2.2) ?_) ?_
  · rintro sec z hz ⟨i, o, hm, hlog⟩
    exact .inr ⟨i, hm, Opening.calls _ sec a _ o hz (.inl hlog)⟩
  · refine mul_le_mul_right (tsum_prEvent_mul_le_of_forall_mem_support _ ?_) _
    intro z hz
    rw [mem_support_bind_iff] at hz
    obtain ⟨sec, -, hz⟩ := hz
    have hb := (isQueryBoundP_withQueryLog_iff a _ q).mpr hq
    exact Nat.cast_le.mpr (by
      simpa [initD, OwnedCache.empty] using (Opening.record _ sec _ a.withQueryLog hb logged_empty hz).2)

end Lite
end BonsaiProof.Compression
