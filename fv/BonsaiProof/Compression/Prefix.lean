import BonsaiProof.Compression.StageTwo

/-!
# Transferring a count one tail at a time

To test whether the record contains more than `j` entries of a class, stop immediately
before the next one. The stopped program works for every handler. The reverse hop on
this test charges only the first `j` entries, even when later queries depend on them.
-/

open OracleSpec OracleComp ENNReal

namespace BonsaiProof.Compression

open BonsaiSpec BonsaiSpec.Scheme BonsaiSpec.Security BonsaiSpec.Security.Compression
  BonsaiProof.ROM

section Prefix

variable {ι α β : Type} {spec : OracleSpec ι}

/-- A test with at most `j` charges. Every handler sees the same probability of success as
in the full experiment. Its state cost grows by at most `j` if each step respects `cost`. -/
def HasPrefix (cost : ι → ℕ) (p : OracleComp spec α) (E : α → Prop) (j : ℕ) : Prop :=
  ∃ r : OracleComp spec Prop,
    (∀ P, AllQueriesSatisfy p P → AllQueriesSatisfy r P) ∧
    (∀ {σ : Type} (H : QueryImpl spec (StateT σ ProbComp)) (s : σ),
      Pr{let z ← (simulateQ H r).run s}[z.1] =
        Pr{let z ← (simulateQ H p).run s}[E z.1]) ∧
    ∀ {σ : Type} (H : QueryImpl spec (StateT σ ProbComp)) (f : σ → ℕ),
      (∀ t s z, z ∈ support ((H t).run s) → f z.2 ≤ f s + cost t) →
      ∀ s z, z ∈ support ((simulateQ H r).run s) → f z.2 ≤ f s + j

variable {cost : ι → ℕ} {j : ℕ}

theorem HasPrefix.ret (a : α) (E : α → Prop) :
    HasPrefix cost (pure a : OracleComp spec α) E j := by
  refine ⟨pure (E a), fun P _ => allQueriesSatisfy_pure _ _, ?_, ?_⟩
  · intro σ H s
    simp
  · intro σ H f h s z hz
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    subst z
    exact Nat.le_add_right _ _

theorem HasPrefix.step {t : ι} {k : spec.Range t → OracleComp spec α} {E : α → Prop}
    (h : cost t ≤ j) (hk : ∀ a, HasPrefix cost (k a) E (j - cost t)) :
    HasPrefix cost (liftM (spec.query t) >>= k) E j := by
  choose r hr hpr hcost using hk
  refine ⟨liftM (spec.query t) >>= r, ?_, ?_, ?_⟩
  · intro P hp
    rw [allQueriesSatisfy_query_bind_iff] at hp ⊢
    exact ⟨hp.1, fun a => hr a P (hp.2 a)⟩
  · intro σ H s
    simp only [simulateQ_bind, StateT.run_bind, prEvent_bind_eq_tsum]
    exact tsum_congr fun z => congrArg _ (hpr z.1 H z.2)
  · intro σ H f hstep s z hz
    rw [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at hz
    obtain ⟨y, hy, hz⟩ := hz
    have := hstep t s y hy
    have := hcost y.1 H f hstep y.2 z hz
    omega

theorem HasPrefix.free {p : OracleComp spec α} {k : α → OracleComp spec β}
    {E : β → Prop} (h : AllQueriesSatisfy p (fun t => cost t = 0))
    (hk : ∀ a, HasPrefix cost (k a) E j) :
    HasPrefix cost (p >>= k) E j := by
  induction p using OracleComp.inductionOn with
  | pure a => simpa using hk a
  | query_bind t l ih =>
    rw [allQueriesSatisfy_query_bind_iff] at h
    rw [bind_assoc]
    apply HasPrefix.step (by rw [h.1]; omega)
    rw [h.1, Nat.sub_zero]
    exact fun a => ih a (h.2 a)

theorem prefix_record (step : ι → RecL → RecL) (cls : Security.Compression.Query → Bool)
    (hstep : ∀ t L, (step t L).countP cls = L.countP cls + cost t)
    (recorder : QueryImpl spec (StateT RecL (OracleComp spec)))
    (hr : ∀ t L, (recorder t).run L = (fun u => (u, step t L)) <$> liftM (spec.query t))
    (p : OracleComp spec α) (L : RecL) (k : α × RecL → β)
    (E : β → Prop) (n : ℕ) (hk : ∀ z, E (k z) ↔ n < z.2.countP cls) :
    HasPrefix cost ((simulateQ recorder p).run L >>= fun z => pure (k z)) E (n - L.countP cls) := by
  have hm : ∀ {σ : Type} (H : QueryImpl spec (StateT σ ProbComp))
      (x : OracleComp spec α) (l : RecL) (s : σ),
      ∀ z ∈ support ((simulateQ H ((simulateQ recorder x).run l)).run s),
        l.countP cls ≤ z.1.2.countP cls := by
    intro σ H x
    induction x using OracleComp.inductionOn with
    | pure a =>
      intro l s z hz
      simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
      rw [hz]
    | query_bind t k ih =>
      intro l s z hz
      rw [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, hr, bind_map_left,
        simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hz
      obtain ⟨y, -, hy⟩ := hz
      exact le_trans (by rw [hstep]; exact Nat.le_add_right _ _) (ih y.1 _ _ z hy)
  induction p using OracleComp.inductionOn generalizing L with
  | pure a =>
    rw [simulateQ_pure, StateT.run_pure, pure_bind]
    exact HasPrefix.ret _ _
  | query_bind t l ih =>
    rw [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, hr, bind_map_left, bind_assoc]
    by_cases h : L.countP cls + cost t ≤ n
    · apply HasPrefix.step (by omega)
      intro a
      simpa only [hstep, Nat.sub_add_eq] using ih a (step t L)
    · have hb : n < (step t L).countP cls := by rw [hstep]; omega

      refine ⟨pure True, fun P _ => allQueriesSatisfy_pure _ _, ?_, ?_⟩
      · intro σ H s
        refine (prEvent_eq_one_of_forall_mem_support _ _ ?_).trans
          (prEvent_eq_one_of_forall_mem_support _ _ ?_).symm
        · intro z hz
          simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
          rw [hz]
          trivial
        · intro z hz
          simp only [simulateQ_bind, StateT.run_bind, mem_support_bind_iff,
            simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
          obtain ⟨a, -, b, hb', rfl⟩ := hz
          exact (hk b.1).2 (hb.trans_le (hm H (l a.1) _ _ _ hb'))
      · intro σ H f h s z hz
        simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
        subst z
        exact Nat.le_add_right _ _

end Prefix

theorem tail_bind {α β γ : Type} (mx : ProbComp α) (f : α → ProbComp β) (g : α → ProbComp γ)
    (p : β → Prop) (r : γ → Prop) {C : ℝ≥0∞}
    (h : ∀ a ∈ support mx, Pr{let y ← f a}[p y] ≤ Pr{let y ← g a}[r y] + C) :
    Pr{let x ← mx >>= f}[p x] ≤ Pr{let x ← mx >>= g}[r x] + C := by
  have e := tsum_prEvent_mul_of_const_on_support mx (f := fun _ => C) (fun _ _ => rfl)
  rw [prEvent_bind_eq_tsum, prEvent_bind_eq_tsum, ← e, ← tsum_add]
  refine tsum_le_tsum fun a => ?_
  rw [← mul_add]
  by_cases ha : a ∈ support mx
  · exact mul_le_mul_right (h a ha) _
  · simp [prEvent_eq_zero_of_not_mem_support _ ha]

/-- Charge a possible change of the `j`-th tail at most `δ + j ε`. The two copies of this
bound in the release add up to at most `q² ε` plus the fixed errors before scaling the counts. -/
theorem count_le_of_prefix {α β : Type} (mx : ProbComp α) (my : ProbComp β)
    (f : α → ℕ) (g : β → ℕ) (q : ℕ) (hf : ∀ x ∈ support mx, f x ≤ q) (ε δ : ℝ≥0∞)
    (h : ∀ j, Pr{let x ← mx}[j < f x] ≤ Pr{let y ← my}[j < g y] + δ + ε * j) :
    ∑' x, Pr{let y ← mx}[y = x] * (f x : ℝ≥0∞) ≤
      ∑' y, Pr{let z ← my}[z = y] * (g y : ℝ≥0∞) +
      q * δ + ε * ((∑ j ∈ Finset.range q, j : ℕ) : ℝ≥0∞) := by
  have hmin := tsum_mul_eq_sum_tail my (fun y => min (g y) q) q (fun _ _ => min_le_right _ _)
  rw [tsum_mul_eq_sum_tail mx f q hf, Nat.cast_sum, Finset.mul_sum]
  refine le_trans (Finset.sum_le_sum (s := Finset.range q) (fun j _ => h j)) ?_
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul]
  refine add_le_add (add_le_add ?_ le_rfl) le_rfl
  refine le_trans ?_ (tsum_prEvent_mul_le_tsum_of_support my
    (f := fun y => ((min (g y) q : ℕ) : ℝ≥0∞)) (g := fun y => (g y : ℝ≥0∞)) fun y _ =>
      by exact_mod_cast min_le_left (g y) q)
  rw [hmin]
  refine Finset.sum_le_sum fun j hj => prEvent_mono _ _ _ fun y hy => ?_
  exact lt_min hy (Finset.mem_range.mp hj)

end BonsaiProof.Compression
