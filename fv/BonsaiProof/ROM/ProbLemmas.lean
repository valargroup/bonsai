import VCVio.OracleComp.QueryTracking.RandomOracle.ExpectedPotential
import VCVio.OracleComp.QueryTracking.RandomOracle.Simulation
import VCVio.OracleComp.QueryTracking.QueryBound.Simulation

/-!
# Generic lemmas about probabilistic computations

Lemmas about `ProbComp` that the modules of `ROM/` share. None mentions an oracle handler, a cache
or Bonsai. They complement VCVio's lemmas about `Pr{…}[…]` (`prEvent_bind_le_of_forall_le`,
`prEvent_or_le`, `tsum_prEvent_bind_mul`).

- Union bounds: `prEvent_exists_mem_list_le` over the elements of a list.
- Events after a draw: `prEvent_bind_le_mul` (a continuation bounded on an event of the draw),
  `prEvent_bind_le_prefix` (an event that implies an event of the draw), and the forms for an event
  of the draw and the continuation together: `prEvent_bind_le_of_forall_le'`,
  `prEvent_bind_le_add_of_forall_le'` and `prEvent_bind_le_const_add`.
- Expectations: `tsum_prEvent_mul_le_of_forall_mem_support` (a bound on the reachable outputs),
  `tsum_prEvent_le_bind` (a functional that grows over a continuation), `tsum_mul_list_sum` (a
  weighted sum of sums over a list) and `credit_bind` (one phase of a potential argument, composed
  with the next).
-/

open OracleSpec OracleComp ENNReal

namespace BonsaiProof.ROM

/-- Union bound over the elements of a list. -/
theorem prEvent_exists_mem_list_le {α β : Type} (mx : ProbComp α) (l : List β)
    (p : β → α → Prop) {ε : ℝ≥0∞} (h : ∀ b ∈ l, Pr{let x ← mx}[p b x] ≤ ε) :
    Pr{let x ← mx}[∃ b ∈ l, p b x] ≤ l.length * ε := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ih := ih fun b hb => h b (List.mem_cons_of_mem a hb)
    calc Pr{let x ← mx}[∃ b ∈ a :: l, p b x]
        ≤ Pr{let x ← mx}[p a x ∨ ∃ b ∈ l, p b x] :=
          prEvent_mono_of_support mx _ _ fun x _ hx => by simpa using hx
      _ ≤ Pr{let x ← mx}[p a x] + Pr{let x ← mx}[∃ b ∈ l, p b x] := prEvent_or_le mx _ _
      _ ≤ ε + l.length * ε := add_le_add (h a List.mem_cons_self) ih
      _ = (a :: l).length * ε := by
        rw [List.length_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm]

/-- A functional that is at most `c` on the reachable outputs has weighted sum at most `c`. -/
theorem tsum_prEvent_mul_le_of_forall_mem_support {α : Type} (mx : ProbComp α) {f : α → ℝ≥0∞}
    {c : ℝ≥0∞} (h : ∀ x ∈ support mx, f x ≤ c) : ∑' x, Pr{let y ← mx}[y = x] * f x ≤ c := by
  refine (tsum_le_tsum fun x => ?_).trans
    (tsum_prEvent_mul_of_const_on_support mx (f := fun _ => c) fun _ _ => rfl).le
  by_cases hx : x ∈ support mx
  · exact mul_le_mul_right (h x hx) _
  · simp [prEvent_eq_zero_of_not_mem_support mx hx]

/-- A continuation that is bounded by `K` on the outcomes with `P`, and impossible on the others,
is bounded by the probability of `P` times `K`. -/
theorem prEvent_bind_le_mul {α β : Type} (mx : ProbComp α) (f : α → ProbComp β) (E : β → Prop)
    (P : α → Prop) {K : ℝ≥0∞} (hP : ∀ a, P a → Pr{let y ← f a}[E y] ≤ K)
    (hn : ∀ a, ¬ P a → Pr{let y ← f a}[E y] = 0) :
    Pr{let y ← mx >>= f}[E y] ≤ Pr{let a ← mx}[P a] * K := by
  classical
  rw [prEvent_bind_eq_tsum, prEvent_eq_tsum_ite, ← ENNReal.tsum_mul_right]
  refine tsum_le_tsum fun a => ?_
  by_cases h : P a
  · simp only [h, ↓reduceIte]
    exact mul_le_mul_right (hP a h) _
  · simp [hn a h]

/-- An event after a bind that implies an event of the prefix. -/
theorem prEvent_bind_le_prefix {α β : Type} (mx : ProbComp α) (f : α → ProbComp β) (E : β → Prop)
    (P : α → Prop) (h : ∀ a ∈ support mx, ∀ b ∈ support (f a), E b → P a) :
    Pr{let y ← mx >>= f}[E y] ≤ Pr{let a ← mx}[P a] := by
  classical
  rw [prEvent_bind_eq_tsum, prEvent_eq_tsum_ite]
  refine tsum_le_tsum fun a => ?_
  by_cases ha : a ∈ support mx
  · by_cases hP : P a
    · simp only [hP, ↓reduceIte]
      exact mul_le_of_le_one_right' (prEvent_le_one _)
    · rw [prEvent_eq_zero_of_forall_mem_support _ _ fun b hb hE => hP (h a ha b hb hE)]
      simp
  · simp [prEvent_eq_zero_of_not_mem_support mx ha]

/-- A pointwise split of an event of a draw and a continuation into two such events survives the
draw. -/
theorem prEvent_bind_le_add_of_forall_le' {α β γ δ : Type} (mx : ProbComp α)
    (f : α → ProbComp β) (g : α → ProbComp γ) (k : α → ProbComp δ) (p : α → β → Prop)
    (r : α → γ → Prop) (t : α → δ → Prop)
    (h : ∀ a, Pr{let y ← f a}[p a y] ≤ Pr{let y ← g a}[r a y] + Pr{let y ← k a}[t a y]) :
    Pr{let a ← mx; let y ← f a}[p a y] ≤
      Pr{let a ← mx; let y ← g a}[r a y] + Pr{let a ← mx; let y ← k a}[t a y] := by
  have h' := prEvent_bind_le_add_of_forall_le mx (fun a => (fun y => (a, y)) <$> f a)
    (fun a => (fun y => (a, y)) <$> g a) (fun a => (fun y => (a, y)) <$> k a)
    (fun y => p y.1 y.2) (fun y => r y.1 y.2) (fun y => t y.1 y.2) fun a => by
      simpa only [prEvent_norm] using h a
  simpa only [prEvent_norm] using h'

/-- A uniform bound on an event of a continuation bounds the event after a draw. -/
theorem prEvent_bind_le_of_forall_le' {α β : Type} (mx : ProbComp α) (f : α → ProbComp β)
    (p : α → β → Prop) {ε : ℝ≥0∞} (h : ∀ a, Pr{let y ← f a}[p a y] ≤ ε) :
    Pr{let a ← mx; let y ← f a}[p a y] ≤ ε := by
  have h' := prEvent_bind_le_of_forall_le mx (fun a => (fun y => (a, y)) <$> f a)
    (fun y => p y.1 y.2) (ε := ε) fun a => by simpa only [prEvent_norm] using h a
  simpa only [prEvent_norm] using h'

/-- A pointwise bound by a constant and an event survives a draw. -/
theorem prEvent_bind_le_const_add {α β γ : Type} (mx : ProbComp α) (f : α → ProbComp β)
    (g : α → ProbComp γ) (p : α → β → Prop) (r : α → γ → Prop) {C : ℝ≥0∞}
    (h : ∀ a, Pr{let y ← f a}[p a y] ≤ C + Pr{let y ← g a}[r a y]) :
    Pr{let a ← mx; let y ← f a}[p a y] ≤ C + Pr{let a ← mx; let y ← g a}[r a y] := by
  have e : ∀ {δ : Type} (k : α → ProbComp δ) (u : α → δ → Prop),
      Pr{let a ← mx; let y ← k a}[u a y] =
        ∑' a, Pr{let x ← mx}[x = a] * Pr{let y ← k a}[u a y] := by
    intro δ k u
    classical
    have h1 := tsum_prEvent_bind_mul mx (fun a => (fun y => (a, y)) <$> k a)
      (fun z : α × δ => if u z.1 z.2 then 1 else 0)
    simp only [tsum_prEvent_map_mul] at h1
    have h2 := prEvent_eq_tsum_ite (mx >>= fun a => (fun y => (a, y)) <$> k a) fun z => u z.1 z.2
    simp only [mul_ite, mul_one, mul_zero] at h1
    rw [← h2] at h1
    simp only [← prEvent_eq_tsum_ite] at h1
    simpa only [prEvent_norm] using h1
  rw [e f p, e g r]
  have hC := tsum_prEvent_mul_of_const_on_support mx (f := fun _ => C) (fun _ _ => rfl)
  refine (tsum_le_tsum fun a => mul_le_mul_right (h a) _).trans ?_
  simp only [mul_add]
  rw [tsum_add, hC]

/-- An expectation over a first stage is at most the expectation, over the first stage and a
continuation, of a functional that dominates it on every outcome of the continuation. -/
theorem tsum_prEvent_le_bind {α β : Type} (mx : ProbComp α) (f : α → ProbComp β)
    (φ : α → ℝ≥0∞) (ψ : β → ℝ≥0∞) (h : ∀ a ∈ support mx, ∀ b ∈ support (f a), φ a ≤ ψ b) :
    ∑' a, Pr{let u ← mx}[u = a] * φ a ≤ ∑' b, Pr{let u ← mx >>= f}[u = b] * ψ b := by
  rw [tsum_prEvent_bind_mul]
  refine tsum_le_tsum fun a => ?_
  by_cases ha : a ∈ support mx
  · refine mul_le_mul_right ?_ _
    refine le_trans (le_of_eq (tsum_prEvent_mul_of_const_on_support (f a) (f := fun _ => φ a)
      fun _ _ => rfl).symm) (tsum_le_tsum fun b => ?_)
    by_cases hb : b ∈ support (f a)
    · exact mul_le_mul_right (h a ha b hb) _
    · simp [prEvent_eq_zero_of_not_mem_support _ hb]
  · simp [prEvent_eq_zero_of_not_mem_support _ ha]

/-- A weighted sum of sums over a list is the sum over the list of the weighted sums. -/
theorem tsum_mul_list_sum {α β : Type} (w : α → ℝ≥0∞) (φ : α → β → ℝ≥0∞) (l : List β) :
    ∑' u, w u * (l.map (φ u)).sum = (l.map fun a => ∑' u, w u * φ u a).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, mul_add]
    rw [tsum_add, ih]

/-- One phase of a potential argument, composed with the next one. -/
theorem credit_bind {α β : Type} {m : ProbComp α} {k : α → ProbComp β} {g : α → ℝ≥0∞}
    {f : β → ℝ≥0∞} {K : ℝ≥0∞} (hm : K ≤ ∑' x, Pr{let y ← m}[y = x] * g x)
    (hk : ∀ x, g x ≤ ∑' z, Pr{let y ← k x}[y = z] * f z) :
    K ≤ ∑' z, Pr{let y ← m >>= k}[y = z] * f z := by
  rw [tsum_prEvent_bind_mul]
  exact hm.trans (tsum_le_tsum fun x => mul_le_mul_right (hk x) _)

end BonsaiProof.ROM
