import BonsaiProof.Compression.FixedTrace
import BonsaiProof.ROM.Stopped

/-!
# Charging a public target by resampling a single compression answer

The simulated program may depend on the whole table. For one fixed
point, it suffices that on a match, replacing its answer does not change
the probability of visiting that point. This is a local condition. In
particular the query choices after the first visit may change arbitrarily.
-/

open OracleSpec OracleComp ENNReal

namespace BonsaiProof.Compression.Resample

open SchemeGame BonsaiSpec.Security.Compression ROM

abbrev Cell := BonsaiSpec.Security.Compression.Query

variable {α : Type}

theorem resample (x : Cell) (X : Table → ProbComp α) (P : Table → α → Prop) :
    (avg fun g => Pr{let z ← X g}[P g z]) =
      avg fun g => ∑' u, Pr{let v ← ($ᵗ x.Out : ProbComp _)}[v = u] *
        Pr{let z ← X (Function.update g x u)}[P (Function.update g x u) z] := by
  let : ∀ y : Cell, MeasurableSpace y.Out := fun _ => ⊤
  let Y := fun g => (fun z => P g z) <$> X g
  have h := evalDist_bind_bind_update_dependent (R := fun y : Cell => y.Out) x
    ($ᵗ x.Out : ProbComp _) ($ᵗ Table) SampleableType.evalDist_uniformSample
    SampleableType.evalDist_uniformSample Y
  have he := (EvalDistEq.of_evalDist_eq h).prEvent_eq (fun b => b = True)
  simp only [prEvent_bind_eq_tsum, Y, prEvent_map, eq_iff_iff, iff_true] at he
  unfold avg
  rw [← he]
  simp only [← ENNReal.tsum_mul_left]
  rw [tsum_comm]
  exact tsum_congr fun g => tsum_congr fun u => mul_left_comm _ _ _

variable (X : Table → ProbComp α) (read : Cell → α → Prop)
  (bad : Cell → Table → Prop) (ε : ℝ≥0∞)

theorem one (x : Cell)
    (hchange : ∀ g, bad x g → ∀ u,
      Pr{let z ← X g}[read x z] ≤ Pr{let z ← X (Function.update g x u)}[read x z])
    (hcell : ∀ g, Pr{let u ← ($ᵗ x.Out : ProbComp _)}[bad x (Function.update g x u)] ≤ ε) :
    (avg fun g => Pr{let z ← X g}[read x z ∧ bad x g]) ≤
      (avg fun g => Pr{let z ← X g}[read x z]) * ε := by
  classical
  rw [resample x]
  unfold avg
  rw [← ENNReal.tsum_mul_right]
  refine tsum_le_tsum fun g => ?_
  rw [mul_assoc]
  refine mul_le_mul_right ?_ _
  refine le_trans ?_ (mul_le_mul_right (hcell g) _)
  rw [prEvent_eq_tsum_ite ($ᵗ x.Out : ProbComp _), ← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun u => ?_
  split
  · rename_i hb
    have h := hchange _ hb (g x)
    rw [Function.update_idem, Function.update_eq_self] at h
    rw [mul_comm]
    exact mul_le_mul_left ((prEvent_mono _ _ _ (fun _ h => h.1)).trans h) _
  · rename_i hb
    simp [hb]


theorem sum_avg (f : Cell → Table → ℝ≥0∞) :
    (avg fun g => ∑ x, f x g) = ∑ x, avg (f x) := by
  unfold avg
  have he (v : Cell → ℝ≥0∞) : (∑ x, v x) = ∑' x, v x := (tsum_fintype _).symm
  simp only [he, ← ENNReal.tsum_mul_left]
  rw [tsum_comm]

theorem charge (q : ℕ)
    (hchange : ∀ x g, bad x g → ∀ u,
      Pr{let z ← X g}[read x z] ≤ Pr{let z ← X (Function.update g x u)}[read x z])
    (hcell : ∀ x g, Pr{let u ← ($ᵗ x.Out : ProbComp _)}[bad x (Function.update g x u)] ≤ ε)
    (hlen : ∀ g, (∑ x, Pr{let z ← X g}[read x z]) ≤ q) :
    (avg fun g => Pr{let z ← X g}[∃ x, read x z ∧ bad x g]) ≤ q * ε := by
  refine (avg_mono fun g => prEvent_exists_le _ (fun x z => read x z ∧ bad x g)).trans ?_
  rw [sum_avg (fun x g => Pr{let z ← X g}[read x z ∧ bad x g])]
  refine (Finset.sum_le_sum fun x _ => one X read bad ε x (hchange x) (hcell x)).trans ?_
  rw [← Finset.sum_mul, ← sum_avg (fun x g => Pr{let z ← X g}[read x z])]
  refine mul_le_mul_left ((avg_mono hlen).trans_eq ?_) _
  rw [avg, ENNReal.tsum_mul_right, tsum_prEvent_eq_one, one_mul]


open SchemeGame.FixedTrace

def visited (x : Cell) (z : α × Cache) : Prop := z.2.cache x ≠ none

theorem coin (g : Table) (s : Cache) (n : ℕ) :
    FixedTrace.run g (liftM (Spec.query (.inl n)) : OracleComp Spec _) s =
      (fun r => (r, s)) <$> (liftM (unifSpec.query n) : ProbComp _) := by
  rw [FixedTrace.run, simulateQ_spec_query]
  change simulateQ (tableImpl g) ((fun u => (u, s)) <$>
    (liftM (gameSpec.query (.inl n)) : OracleComp gameSpec _)) = _
  rw [simulateQ_map, simulateQ_spec_query]
  rfl

theorem stays (g : Table) (x : Cell) (s : Cache) (h : s.cache x ≠ none)
    (a : OracleComp Spec α) {z : α × Cache} (hz : z ∈ support (FixedTrace.run g a s)) :
    visited x z := by
  induction a using OracleComp.inductionOn generalizing s with
  | pure a =>
    simp [FixedTrace.run] at hz
    rw [hz]
    exact h
  | query_bind t f ih =>
    obtain ⟨w, hw, hz⟩ := (FixedTrace.bind g).mp hz
    refine ih w.1 _ ?_ hz
    rcases t with n | ⟨o, y⟩
    · rw [coin, support_map] at hw
      obtain ⟨_, -, rfl⟩ := hw
      exact h
    · rw [query, support_pure, Set.mem_singleton_iff] at hw
      subst w
      simp only [advance]
      split
      · exact h
      exact Option.isSome_iff_ne_none.mp
        ((QueryCache.isSome_cacheQuery_apply_iff _ _).mpr (.inr (Option.isSome_iff_ne_none.mpr h)))

theorem seen_at (g : Table) (x : Cell) (o : Bool) (s : Cache) :
    (advance g s o x).cache x ≠ none := by
  unfold advance
  split
  · exact Option.isSome_iff_ne_none.mp ‹_›
  simp [OwnedCache.record]

theorem reach (g : Table) (x : Cell) (u : x.Out) (a : OracleComp Spec α) (s : Cache) :
    Pr{let z ← FixedTrace.run g a s}[visited x z] =
      Pr{let z ← FixedTrace.run (Function.update g x u) a s}[visited x z] := by
  induction a using OracleComp.inductionOn generalizing s with
  | pure a => simp [FixedTrace.run]
  | query_bind t f ih =>
    have hb (G : Table) :
        FixedTrace.run G ((liftM (Spec.query t)) >>= f) s =
          FixedTrace.run G (liftM (Spec.query t)) s >>= fun z => FixedTrace.run G (f z.1) z.2 := by
      rw [FixedTrace.run, simulateQ_bind, StateT.run_bind, simulateQ_bind]
    rw [hb, hb]
    rcases t with n | ⟨o, y⟩
    · rw [coin, coin, bind_map_left, bind_map_left]
      rw [prEvent_bind_eq_tsum, prEvent_bind_eq_tsum]
      exact tsum_congr fun v => congrArg (_ * ·) (ih v s)
    · rw [FixedTrace.query, FixedTrace.query, pure_bind, pure_bind]
      by_cases h : y = x
      · subst y
        exact (prEvent_eq_one_of_forall_mem_support _ _ (fun _ hz =>
          stays _ x _ (seen_at _ x o s) _ hz)).trans
          (prEvent_eq_one_of_forall_mem_support _ _ (fun _ hz =>
            stays _ x _ (seen_at _ x o s) _ hz)).symm
      simp only [advance, Function.update_of_ne h]
      exact ih _ _


def paid : gameSpec.Domain → Prop
  | .inl _ => False
  | .inr _ => True

instance : DecidablePred paid := by intro t; cases t <;> simp [paid] <;> infer_instance

theorem length (g : Table) (s : Cache) {q : ℕ} (a : OracleComp gameSpec α)
    (ha : IsQueryBoundP a paid q) {z : α × Cache}
    (hz : z ∈ support (atOwner g false a s)) :
    z.2.log.length ≤ s.log.length + q := by
  induction a using OracleComp.inductionOn generalizing q s with
  | pure v =>
    simp [atOwner, tagged, FixedTrace.run] at hz
    rw [hz]
    exact Nat.le_add_right _ _
  | query_bind t f ih =>
    obtain ⟨w, hw, hz⟩ := (seq g).mp hz
    rw [isQueryBoundP_query_bind_iff] at ha
    refine (ih _ _ (ha.2 w.1) hz).trans ?_
    rcases t with n | x
    · change w ∈ support (FixedTrace.run g (liftM (Spec.query (.inl n))) s) at hw
      rw [coin, support_map] at hw
      obtain ⟨_, -, rfl⟩ := hw
      simp [paid]
    · change w ∈ support (FixedTrace.run g (liftM (Spec.query (.inr (false, x)))) s) at hw
      rw [FixedTrace.query, support_pure, Set.mem_singleton_iff] at hw
      subst w
      simp only [paid, not_true_eq_false, false_or, ↓reduceIte, advance] at ha ⊢
      split <;> (try simp only [OwnedCache.record, List.length_cons]) <;> omega

theorem sum_le (g : Table) (μ : ProbComp (α × Cache)) {q : ℕ}
    (h : ∀ z ∈ support μ, Good g z.2 ∧ z.2.log.length ≤ q) :
    (∑ x, Pr{let z ← μ}[visited x z]) ≤ q := by
  classical
  have he (v : Cell → ℝ≥0∞) : (∑ x, v x) = ∑' x, v x := (tsum_fintype _).symm
  rw [he]
  change (∑' x, Pr{let z ← μ}[visited x z]) ≤ _
  simp only [fun x => prEvent_eq_tsum_ite μ (visited x)]
  rw [tsum_comm]
  refine le_trans ?_ (le_of_eq (show (∑' z, Pr{let w ← μ}[w = z] * q) = (q : ℝ≥0∞) by
    rw [ENNReal.tsum_mul_right, tsum_prEvent_eq_one, one_mul]))
  refine tsum_le_tsum fun z => ?_
  by_cases hz : z ∈ support μ
  · obtain ⟨hg, hl⟩ := h z hz
    have hs (xs : Finset Cell) : (xs.filter fun x => visited x z) ⊆ (z.2.log.map Prod.snd).toFinset := by
      intro x hx
      rw [Finset.mem_filter] at hx
      obtain ⟨o, ho⟩ := (hg x hx.2).2
      exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨(o,x), ho, rfl⟩)
    have hq := (Finset.card_le_card (hs Finset.univ)).trans (List.toFinset_card_le _)
    rw [List.length_map] at hq
    rw [tsum_fintype, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    exact mul_le_mul_right (by exact_mod_cast hq.trans hl) _
  · change _ ≤ Pr{let w ← μ}[w = z] * q
    have he := prEvent_eq_zero_of_not_mem_support μ hz
    simp [he]


theorem read_count (g : Table) (a : OracleComp gameSpec α) {q : ℕ}
    (ha : IsQueryBoundP a paid q) :
    (∑ x, Pr{let z ← atOwner g false a OwnedCache.empty}[visited x z]) ≤ q := by
  refine sum_le g _ fun z hz => ⟨(preserves g (empty g) hz).1, ?_⟩
  simpa [OwnedCache.empty] using length g _ a ha hz

/-- Changing a matching answer may change the program's result and
all its later queries. Only the public program itself must be unchanged
before its explicit calls to the table are evaluated. -/
theorem paid_le (a : Table → OracleComp gameSpec α) {q : ℕ}
    (ha : ∀ g, IsQueryBoundP (a g) paid q)
    (hchange : ∀ x g, bad x g → ∀ u, a g = a (Function.update g x u))
    (hcell : ∀ x g, Pr{let u ← ($ᵗ x.Out : ProbComp _)}[bad x (Function.update g x u)] ≤ ε) :
    (avg fun g => Pr{let z ← atOwner g false (a g) OwnedCache.empty}[
      ∃ x, visited x z ∧ bad x g]) ≤ q * ε := by
  refine charge _ visited bad ε q ?_ hcell (fun g => read_count g _ (ha g))
  intro x g h u
  rw [← hchange x g h u]
  exact (reach g x u _ _).le

end BonsaiProof.Compression.Resample
