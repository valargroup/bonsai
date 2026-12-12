import BonsaiProof.Compression.LazyClass

/-!
# Hits that read the table at the time of the query

A generic lemma about the lazily sampled random oracle with owners (`ownedRomImpl`), independent
of Bonsai. `ROM/Target.lean` bounds a fresh answer that satisfies a predicate fixed before the
run. Here the predicate reads the state in which the answer is sampled: the hit of a final
compression whose block does not show its tweak depends on the chaining values that the table
holds when the final is queried, and it may have several targets.

**Setting.** A run from a state whose logged points are cached and whose cached points are
logged adds every point to the log once, newest first. So the state in which an entry was sampled
is a function of the final state: `s.cut l` is the log `l` with the cache of `s` at the points
of `l`, and for a split `s.log = l₁ ++ e :: l₂` the entry `e` was sampled in `s.cut l₂`.

- `hit s e u`: a predicate of the state before the query, the entry (owner and point) and the
  answer. `HitAt hit s l e`: the cached answer of `e` hits at the state `s.cut l`.
- `histCount hit s l`: the number of entries of `l` that hit at their own states, and
  `HistHit hit s`: some entry of the log does.
- `histSum w s l`: the sum over the entries of `l` of a weight `w` at their own states.

**Statement** (`tsum_histCount_le`). If a uniform answer satisfies `hit s e ·` with probability
at most `w s e`, the expected number of hits grows by at most the expected sum of the weights:
`E[histCount] + histSum s ≤ E[histSum] + histCount s`. The corollary `prEvent_histHit_le` bounds
the probability of a hit by the expected sum of the weights. The weight is a function of the
state: a multiplicity, the number of targets that the table links to the point, is `w = ε * m`.

The statement is about an expected number, not only a probability, because the multiplicity of a
hit on a 256-bit chaining value is bounded through the number of chaining collisions, which is
not a rare event; its expectation is again an instance of the statement.

- `after`, `afterW`: the hits and the weights of the entries with a non-honest owner at points
  that a state `s₀` does not hold; `histCount_after_self`, `histSum_afterW_self`,
  `histSum_afterW_ind` (the weight `ε` on a class is `ε` times `freshClassCount`).
- `histSum_mono`, `histSum_add`, `histSum_mul`: the sum of the weights is monotone and linear in
  the weight.

**Proof.** Induction on the computation. A step that samples at the entry `e` in the state `s`
adds `w s e` to the sum on every outcome, and one to the count with probability at most `w s e`.
The states of the older entries do not change (`cut_record_of_subset`), and the state of the new
entry is `s` (`cut_record_self`).
-/

open OracleSpec OracleComp ENNReal

namespace BonsaiProof.ROM

section Hist

variable {ι Ω : Type} {spec : OracleSpec ι} [DecidableEq ι]

/-! ## The state before an entry -/

/-- The state with the log `l` and the cache of `s` at the points of `l`. For a log of `s` that
ends with `l`, it is the state when `l` was the log. -/
def OwnedCache.cut (s : OwnedCache Ω spec) (l : List (Ω × ι)) : OwnedCache Ω spec :=
  ⟨QueryCache.ofFn fun t => if t ∈ l.map Prod.snd then s.cache t else none, l⟩

variable {s : OwnedCache Ω spec} {l : List (Ω × ι)} {o : Ω} {x t : ι}

theorem cut_log (s : OwnedCache Ω spec) (l : List (Ω × ι)) : (s.cut l).log = l := rfl

theorem cut_cache_of_mem (h : t ∈ l.map Prod.snd) : (s.cut l).cache t = s.cache t :=
  ite_eq_left h

theorem cut_cache_of_not_mem (h : t ∉ l.map Prod.snd) : (s.cut l).cache t = none :=
  ite_eq_right h

/-- A point that the state before holds is a point of its log, with the same answer. -/
theorem cut_cache_eq_some {u : spec.Range t} (h : (s.cut l).cache t = some u) :
    t ∈ l.map Prod.snd ∧ s.cache t = some u := by
  by_cases ht : t ∈ l.map Prod.snd
  · exact ⟨ht, (cut_cache_of_mem ht).symm.trans h⟩
  · rw [cut_cache_of_not_mem ht] at h
    cases h

/-- The state before is logged if the state is, at the entries of the state. -/
theorem logged_cut (hs : s.Logged) (hl : ∀ e ∈ l, e ∈ s.log) : (s.cut l).Logged := fun e he => by
  have he' : e ∈ l := he
  have h : (s.cut l).cache e.2 = s.cache e.2 := cut_cache_of_mem (List.mem_map_of_mem he')
  rw [h]
  exact hs e (hl e he')

theorem covered_cut (s : OwnedCache Ω spec) (l : List (Ω × ι)) : (s.cut l).Covered := by
  intro t ht
  by_cases h : t ∈ l.map Prod.snd
  · obtain ⟨e, he, rfl⟩ := List.mem_map.mp h
    exact ⟨e.1, he⟩
  · rw [cut_cache_of_not_mem h] at ht
    cases ht

/-- A state whose cached points are logged is the state of its own log. -/
theorem cut_self (hcov : s.Covered) : s.cut s.log = s := by
  obtain ⟨c, l⟩ := s
  simp only [OwnedCache.cut, OwnedCache.mk.injEq, and_true]
  refine QueryCache.ext fun t => ?_
  change (if t ∈ l.map Prod.snd then c t else none) = c t
  split_ifs with h
  · rfl
  · cases hc : c t with
    | none => rfl
    | some v =>
      obtain ⟨o, ho⟩ := hcov t (by change (c t).isSome = true; rw [hc]; rfl)
      exact absurd (List.mem_map_of_mem (f := Prod.snd) ho) h

/-- A fresh sample does not change the state before an older entry. -/
theorem cut_record_of_subset (hs : s.Logged) (hx : s.cache x = none) (u : spec.Range x)
    (hl : ∀ e ∈ l, e ∈ s.log) : (s.record o x u).cut l = s.cut l := by
  simp only [OwnedCache.cut, OwnedCache.mk.injEq, and_true]
  refine QueryCache.ext fun t => ?_
  change (if t ∈ l.map Prod.snd then (s.record o x u).cache t else none) =
    if t ∈ l.map Prod.snd then s.cache t else none
  split_ifs with h
  · obtain ⟨e, he, rfl⟩ := List.mem_map.mp h
    exact record_cache_of_mem hs hx u (hl e he)
  · rfl

/-- The state before a fresh sample is the state in which it was sampled. -/
theorem cut_record_self (hs : s.Logged) (hcov : s.Covered) (hx : s.cache x = none)
    (u : spec.Range x) : (s.record o x u).cut s.log = s :=
  (cut_record_of_subset hs hx u fun _ he => he).trans (cut_self hcov)

/-! ## Hits and weights along the log -/

variable (hit : OwnedCache Ω spec → (e : Ω × ι) → spec.Range e.2 → Prop)
  (w w' : OwnedCache Ω spec → Ω × ι → ℝ≥0∞)

/-- The cached answer of the entry `e` hits at the state with the log `l`. -/
def HitAt (s : OwnedCache Ω spec) (l : List (Ω × ι)) (e : Ω × ι) : Prop :=
  ∃ u, s.cache e.2 = some u ∧ hit (s.cut l) e u

/-- The number of entries of `l` that hit at their own states. -/
noncomputable def histCount (s : OwnedCache Ω spec) : List (Ω × ι) → ℕ
  | [] => 0
  | e :: l => @ite ℕ (HitAt hit s l e) (Classical.propDecidable _) 1 0 + histCount s l

/-- The sum of the weights of the entries of `l` at their own states. -/
noncomputable def histSum (s : OwnedCache Ω spec) : List (Ω × ι) → ℝ≥0∞
  | [] => 0
  | e :: l => w (s.cut l) e + histSum s l

/-- **A hit along the log.** Some entry of the log hits at the state in which it was sampled. -/
def HistHit (s : OwnedCache Ω spec) : Prop :=
  ∃ l₁ e l₂, s.log = l₁ ++ e :: l₂ ∧ HitAt hit s l₂ e

variable {hit w w'}

theorem histCount_cons (s : OwnedCache Ω spec) (e : Ω × ι) (l : List (Ω × ι))
    [Decidable (HitAt hit s l e)] :
    histCount hit s (e :: l) =
      (if HitAt hit s l e then 1 else 0) + histCount hit s l := by
  rw [histCount]
  congr 1
  by_cases h : HitAt hit s l e <;> simp [h]

theorem histSum_cons (s : OwnedCache Ω spec) (e : Ω × ι) (l : List (Ω × ι)) :
    histSum w s (e :: l) = w (s.cut l) e + histSum w s l := rfl

theorem one_le_histCount {l₁ l₂ : List (Ω × ι)} {e : Ω × ι} (h : HitAt hit s l₂ e) :
    1 ≤ histCount hit s (l₁ ++ e :: l₂) := by
  classical
  induction l₁ with
  | nil =>
    rw [List.nil_append, histCount_cons, ite_eq_left h]
    exact Nat.le_add_right _ _
  | cons a l₁ ih =>
    rw [List.cons_append, histCount_cons]
    exact ih.trans (Nat.le_add_left _ _)

theorem one_le_histCount_of_histHit (h : HistHit hit s) : 1 ≤ histCount hit s s.log := by
  obtain ⟨l₁, e, l₂, hl, he⟩ := h
  rw [hl]
  exact one_le_histCount he

/-- A fresh sample does not change the hits of the older entries. -/
theorem histCount_record (hs : s.Logged) (hx : s.cache x = none) (u : spec.Range x)
    (hl : ∀ e ∈ l, e ∈ s.log) : histCount hit (s.record o x u) l = histCount hit s l := by
  classical
  induction l with
  | nil => rfl
  | cons e l ih =>
    have hl' : ∀ e' ∈ l, e' ∈ s.log := fun e' he' => hl e' (List.mem_cons_of_mem _ he')
    have he : HitAt hit (s.record o x u) l e ↔ HitAt hit s l e := by
      unfold HitAt
      rw [cut_record_of_subset hs hx u hl', record_cache_of_mem hs hx u (hl e List.mem_cons_self)]
    rw [histCount_cons, histCount_cons, ih hl']
    exact congrArg (· + histCount hit s l) (if_congr he rfl rfl)

/-- A fresh sample does not change the weights of the older entries. -/
theorem histSum_record (hs : s.Logged) (hx : s.cache x = none) (u : spec.Range x)
    (hl : ∀ e ∈ l, e ∈ s.log) : histSum w (s.record o x u) l = histSum w s l := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    have hl' : ∀ e' ∈ l, e' ∈ s.log := fun e' he' => hl e' (List.mem_cons_of_mem _ he')
    rw [histSum_cons, histSum_cons, ih hl', cut_record_of_subset hs hx u hl']

/-- The new entry of a fresh sample hits if its answer hits in the state of the sample. -/
theorem hitAt_record (hs : s.Logged) (hcov : s.Covered) (hx : s.cache x = none)
    (u : spec.Range x) : HitAt hit (s.record o x u) s.log (o, x) ↔ hit s (o, x) u := by
  unfold HitAt
  rw [cut_record_self hs hcov hx u]
  constructor
  · rintro ⟨v, hv, h⟩
    have e : v = u := by simpa [OwnedCache.record] using hv.symm
    exact e ▸ h
  · exact fun h => ⟨u, by simp [OwnedCache.record], h⟩

/-- The sum of the weights is monotone in the weight. -/
theorem histSum_mono (h : ∀ s e, w s e ≤ w' s e) (s : OwnedCache Ω spec)
    (l : List (Ω × ι)) : histSum w s l ≤ histSum w' s l := by
  induction l with
  | nil => exact le_rfl
  | cons e l ih => exact add_le_add (h _ _) ih

theorem histSum_add (s : OwnedCache Ω spec) (l : List (Ω × ι)) :
    histSum (fun s e => w s e + w' s e) s l = histSum w s l + histSum w' s l := by
  induction l with
  | nil => simp [histSum]
  | cons e l ih =>
    rw [histSum_cons, histSum_cons, histSum_cons, ih]
    ac_rfl

theorem histSum_mul (c : ℝ≥0∞) (s : OwnedCache Ω spec) (l : List (Ω × ι)) :
    histSum (fun s e => c * w s e) s l = c * histSum w s l := by
  induction l with
  | nil => simp [histSum]
  | cons e l ih => rw [histSum_cons, histSum_cons, ih, mul_add]

/-! ## The expected number of hits -/

/-- A weighted sum with a constant added on both sides. -/
theorem tsum_add_le_tsum_add {γ : Type} (mx : ProbComp γ) (f g : γ → ℝ≥0∞) (a b : ℝ≥0∞)
    (h : ∀ y ∈ support mx, f y + a ≤ g y + b) :
    (∑' y, Pr{let z ← mx}[z = y] * f y) + a ≤ (∑' y, Pr{let z ← mx}[z = y] * g y) + b := by
  have e : ∀ (f : γ → ℝ≥0∞) (a : ℝ≥0∞), (∑' y, Pr{let z ← mx}[z = y] * f y) + a =
      ∑' y, Pr{let z ← mx}[z = y] * (f y + a) := fun f a => by
    simp only [mul_add]
    rw [tsum_add, tsum_prEvent_mul_of_const_on_support mx (f := fun _ => a) fun _ _ => rfl]
  rw [e, e]
  refine tsum_le_tsum fun y => ?_
  by_cases hy : y ∈ support mx
  · exact mul_le_mul_right (h y hy) _
  · simp [prEvent_eq_zero_of_not_mem_support mx hy]

variable [∀ t, SampleableType (spec.Range t)]

/-- **The expected number of hits.** Let a uniform answer at the entry `e` hit in the state `s`
with probability at most the finite weight `w s e`. Then in a run from a state whose logged
points are cached and whose cached points are logged, the expected number of entries that hit at
their own states grows by at most the expected sum of the weights of the entries at their own
states. -/
theorem tsum_histCount_le
    (hw : ∀ s e, s.Logged → s.Covered → s.cache e.2 = none →
      Pr{let u ← ($ᵗ spec.Range e.2 : ProbComp (spec.Range e.2))}[hit s e u] ≤ w s e)
    (hfin : ∀ s e, w s e ≠ ⊤) {α : Type} (oa : OracleComp (unifSpec + ownedSpec Ω spec) α)
    {s : OwnedCache Ω spec} (hlog : s.Logged) (hcov : s.Covered) :
    (∑' z, Pr{let y ← (simulateQ (ownedRomImpl Ω spec) oa).run s}[y = z] *
        (histCount hit z.2 z.2.log : ℝ≥0∞)) + histSum w s s.log ≤
      (∑' z, Pr{let y ← (simulateQ (ownedRomImpl Ω spec) oa).run s}[y = z] *
        histSum w z.2 z.2.log) + histCount hit s s.log := by
  classical
  induction oa using OracleComp.inductionOn generalizing s with
  | pure a =>
    simp only [simulateQ_pure, StateT.run_pure, tsum_prEvent_pure_mul]
    exact le_of_eq (add_comm _ _)
  | query_bind t k ih =>
    rw [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, tsum_prEvent_bind_mul,
      tsum_prEvent_bind_mul]
    rcases t with n | ⟨o, x⟩
    · refine tsum_add_le_tsum_add _ _ _ _ _ fun y hy => ?_
      rw [ownedRomImpl_run_inl, support_map] at hy
      obtain ⟨_, -, rfl⟩ := hy
      exact ih _ hlog hcov
    · cases hx : s.cache x with
      | some u =>
        refine tsum_add_le_tsum_add _ _ _ _ _ fun y hy => ?_
        rw [ownedRomImpl_run_of_some o hx, support_pure, Set.mem_singleton_iff] at hy
        rw [hy]
        exact ih _ hlog hcov
      | none =>
        rw [ownedRomImpl_run_of_none o hx, tsum_prEvent_map_mul, tsum_prEvent_map_mul]
        -- The step: the sum grows by `w s (o, x)`, the count by one on a hit.
        have hstep : ∀ u : spec.Range x,
            (∑' z, Pr{let y ← (simulateQ (ownedRomImpl Ω spec) (k u)).run (s.record o x u)}[
                y = z] * (histCount hit z.2 z.2.log : ℝ≥0∞)) +
              (w s (o, x) + histSum w s s.log) ≤
            ((∑' z, Pr{let y ← (simulateQ (ownedRomImpl Ω spec) (k u)).run (s.record o x u)}[
                y = z] * histSum w z.2 z.2.log) + if hit s (o, x) u then 1 else 0) +
              histCount hit s s.log := fun u => by
          have h := ih u (s := s.record o x u) (logged_record hlog u) (covered_record hcov u)
          have e1 : histSum w (s.record o x u) (s.record o x u).log =
              w s (o, x) + histSum w s s.log := by
            change histSum w (s.record o x u) ((o, x) :: s.log) = _
            rw [histSum_cons, cut_record_self hlog hcov hx u,
              histSum_record hlog hx u fun _ he => he]
          have e2 : (histCount hit (s.record o x u) (s.record o x u).log : ℝ≥0∞) =
              (if hit s (o, x) u then 1 else 0) + histCount hit s s.log := by
            change ((histCount hit (s.record o x u) ((o, x) :: s.log) : ℕ) : ℝ≥0∞) = _
            rw [histCount_cons, histCount_record hlog hx u fun _ he => he, Nat.cast_add]
            congr 1
            by_cases hh : hit s (o, x) u
            · rw [ite_eq_left hh, ite_eq_left ((hitAt_record hlog hcov hx u).mpr hh),
                Nat.cast_one]
            · rw [ite_eq_right hh,
                ite_eq_right fun h' => hh ((hitAt_record hlog hcov hx u).mp h'), Nat.cast_zero]
          rw [e1, e2] at h
          rw [add_assoc]
          exact h
        have hsum := tsum_add_le_tsum_add ($ᵗ spec.Range x : ProbComp (spec.Range x)) _ _ _ _
          fun u _ => hstep u
        have hhit : (∑' u, Pr{let v ← ($ᵗ spec.Range x : ProbComp (spec.Range x))}[v = u] *
            ((∑' z, Pr{let y ← (simulateQ (ownedRomImpl Ω spec) (k u)).run (s.record o x u)}[
                y = z] * histSum w z.2 z.2.log) + if hit s (o, x) u then 1 else 0)) ≤
            (∑' u, Pr{let v ← ($ᵗ spec.Range x : ProbComp (spec.Range x))}[v = u] *
              ∑' z, Pr{let y ← (simulateQ (ownedRomImpl Ω spec) (k u)).run (s.record o x u)}[
                y = z] * histSum w z.2 z.2.log) + w s (o, x) := by
          simp only [mul_add]
          rw [tsum_add]
          refine add_le_add le_rfl (le_trans (le_of_eq ?_) (hw s (o, x) hlog hcov hx))
          rw [prEvent_eq_tsum_ite]
          exact tsum_congr fun u => by split_ifs <;> simp
        have hall := hsum.trans (add_le_add hhit le_rfl)
        refine ENNReal.le_of_add_le_add_right (hfin s (o, x)) ?_
        calc _ = (∑' u, Pr{let v ← ($ᵗ spec.Range x : ProbComp (spec.Range x))}[v = u] *
              ∑' z, Pr{let y ← (simulateQ (ownedRomImpl Ω spec) (k u)).run (s.record o x u)}[
                y = z] * (histCount hit z.2 z.2.log : ℝ≥0∞)) +
              (w s (o, x) + histSum w s s.log) := by ac_rfl
          _ ≤ _ := hall
          _ = _ := by ac_rfl

/-- **A hit along the log** has probability at most the expected sum of the weights, from a
state without hits. -/
theorem prEvent_histHit_le
    (hw : ∀ s e, s.Logged → s.Covered → s.cache e.2 = none →
      Pr{let u ← ($ᵗ spec.Range e.2 : ProbComp (spec.Range e.2))}[hit s e u] ≤ w s e)
    (hfin : ∀ s e, w s e ≠ ⊤) {α : Type} (oa : OracleComp (unifSpec + ownedSpec Ω spec) α)
    {s : OwnedCache Ω spec} (hlog : s.Logged) (hcov : s.Covered)
    (h0 : histCount hit s s.log = 0) :
    Pr{let z ← (simulateQ (ownedRomImpl Ω spec) oa).run s}[HistHit hit z.2] ≤
      ∑' z, Pr{let y ← (simulateQ (ownedRomImpl Ω spec) oa).run s}[y = z] *
        histSum w z.2 z.2.log := by
  refine (prEvent_le_tsum_prEvent_mul_cost _ _ (fun z => (histCount hit z.2 z.2.log : ℝ≥0∞))
    fun z hz => ?_).trans ?_
  · exact_mod_cast one_le_histCount_of_histHit hz
  · have h := tsum_histCount_le hw hfin oa hlog hcov
    rw [h0, Nat.cast_zero, add_zero] at h
    exact le_self_add.trans h

/-- The expected number of hits is at most the expected sum of the weights, from a state without
hits. -/
theorem tsum_histCount_le_of_zero
    (hw : ∀ s e, s.Logged → s.Covered → s.cache e.2 = none →
      Pr{let u ← ($ᵗ spec.Range e.2 : ProbComp (spec.Range e.2))}[hit s e u] ≤ w s e)
    (hfin : ∀ s e, w s e ≠ ⊤) {α : Type} (oa : OracleComp (unifSpec + ownedSpec Ω spec) α)
    {s : OwnedCache Ω spec} (hlog : s.Logged) (hcov : s.Covered)
    (h0 : histCount hit s s.log = 0) :
    ∑' z, Pr{let y ← (simulateQ (ownedRomImpl Ω spec) oa).run s}[y = z] *
        (histCount hit z.2 z.2.log : ℝ≥0∞) ≤
      ∑' z, Pr{let y ← (simulateQ (ownedRomImpl Ω spec) oa).run s}[y = z] *
        histSum w z.2 z.2.log := by
  have h := tsum_histCount_le hw hfin oa hlog hcov
  rw [h0, Nat.cast_zero, add_zero] at h
  exact le_self_add.trans h

/-! ## The entries of non-honest owners after a state -/

variable (honest : Ω → Bool) (s₀ : OwnedCache Ω spec)

/-- A hit of a point with a non-honest owner that the cache of `s₀` does not hold. -/
def after (hit : OwnedCache Ω spec → (t : ι) → spec.Range t → Prop) :
    OwnedCache Ω spec → (e : Ω × ι) → spec.Range e.2 → Prop :=
  fun s e u => honest e.1 = false ∧ s₀.cache e.2 = none ∧ hit s e.2 u

/-- A weight of the points with a non-honest owner that the cache of `s₀` does not hold. -/
noncomputable def afterW (w : OwnedCache Ω spec → ι → ℝ≥0∞) :
    OwnedCache Ω spec → Ω × ι → ℝ≥0∞ :=
  fun s e => if honest e.1 = false ∧ s₀.cache e.2 = none then w s e.2 else 0

variable {honest s₀} {hit₀ : OwnedCache Ω spec → (t : ι) → spec.Range t → Prop}
  {w₀ : OwnedCache Ω spec → ι → ℝ≥0∞}

omit [∀ t, SampleableType (spec.Range t)] in
/-- No entry of a state whose logged points are cached is a hit after that state. -/
theorem histCount_after_of_logged (hs₀ : s₀.Logged) (s : OwnedCache Ω spec)
    (hl : ∀ e ∈ l, e ∈ s₀.log) : histCount (after honest s₀ hit₀) s l = 0 := by
  classical
  induction l with
  | nil => rfl
  | cons e l ih =>
    rw [histCount_cons, ih fun e' he' => hl e' (List.mem_cons_of_mem _ he'), add_zero]
    refine ite_eq_right ?_
    rintro ⟨u, -, -, hn, -⟩
    have h := hs₀ e (hl e List.mem_cons_self)
    rw [hn] at h
    cases h

omit [∀ t, SampleableType (spec.Range t)] in
theorem histCount_after_self (hs₀ : s₀.Logged) :
    histCount (after honest s₀ hit₀) s₀ s₀.log = 0 :=
  histCount_after_of_logged hs₀ s₀ fun _ he => he

omit [DecidableEq ι] in
/-- A weight after a state is bounded by the probability of a hit after it. -/
theorem prEvent_after_le
    (hw : ∀ s x, s.Logged → s.Covered → s.cache x = none →
      Pr{let u ← ($ᵗ spec.Range x : ProbComp (spec.Range x))}[hit₀ s x u] ≤ w₀ s x)
    (s : OwnedCache Ω spec) (e : Ω × ι) (hlog : s.Logged) (hcov : s.Covered)
    (hx : s.cache e.2 = none) :
    Pr{let u ← ($ᵗ spec.Range e.2 : ProbComp (spec.Range e.2))}[after honest s₀ hit₀ s e u] ≤
      afterW honest s₀ w₀ s e := by
  unfold afterW after
  split_ifs with h
  · exact (prEvent_mono _ _ _ fun u hu => hu.2.2).trans (hw s e.2 hlog hcov hx)
  · exact le_of_eq (prEvent_eq_zero_of_forall_mem_support _ _ fun u _ hu => h ⟨hu.1, hu.2.1⟩)

omit [∀ t, SampleableType (spec.Range t)] in
/-- **A weight on a class.** The sum of the weights `ε` at the points of a class with a
non-honest owner that the cache of `s₀` does not hold is `ε` times their number. -/
theorem histSum_afterW_ind (cls : ι → Bool) (ε : ℝ≥0∞) (s : OwnedCache Ω spec) :
    histSum (afterW honest s₀ fun _ x => if cls x = true then ε else 0) s s.log =
      ε * freshClassCount honest cls s₀ s := by
  unfold freshClassCount
  generalize s.log = l
  induction l with
  | nil => simp [histSum]
  | cons e l ih =>
    rw [histSum_cons, ih, List.countP_cons, Nat.cast_add, mul_add, add_comm]
    congr 1
    unfold afterW
    by_cases h1 : honest e.1 = false <;> by_cases h2 : s₀.cache e.2 = none <;>
      by_cases h3 : cls e.2 = true <;> simp [h1, h2, h3]

end Hist

end BonsaiProof.ROM
