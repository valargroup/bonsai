import BonsaiProof.Compression.G3Count

/-!
# Weighted counts in hybrid 0

The terms of `game3` and the digit hash are counted in two programs for hybrid 0: `game3` with
its recorded second stage, and the real end of the first hop. Their weighted counts are added in
the real end of the first hop and moved to the last hybrid as one count, so the cost of the
hops is paid once.

- `mem_support_runO_gameRO`, `cntW_outR_le`: the real end records at most as many compression
  queries as the adversary costs.
- `udCountR`, `udCountR_add`, `udCountR_le`: the weighted count in hybrid 0, and its transfer to
  hybrid 1.
- `g3CountW_le_udCountR`: the weighted count of `game3` is at most that of hybrid 0, up to the
  exhaustion term.
- `g3CountW_add_udCountR_le`: **the weighted counts of `game3` and of hybrid 0 in the last
  hybrid.**
-/

open OracleSpec OracleComp ENNReal

namespace BonsaiProof.Compression

open BonsaiSpec BonsaiSpec.Scheme BonsaiSpec.Security BonsaiSpec.Security.Notions
  BonsaiProof.Scheme BonsaiProof.Generic BonsaiProof.Generic.Wots BonsaiProof.StandardModel
  BonsaiProof.StandardModel.Collection BonsaiProof.StandardModel.Wots BonsaiProof.ROM

/- Unfolding the first stage of `redWots` evaluates the sampler of a table of all addresses. -/
attribute [local irreducible] Wots.choose

/-- **The run of the real end**: before the second stage no compression query of the program is
logged, and the second stage runs from that state, or not at all. -/
theorem mem_support_runO_gameRO (K : Address → Prop) [DecidablePred K] {β : Type}
    {Tw : UdAdvO β} (hp : AllQueriesSatisfy Tw.pick NoDirP) {z : Option β × OCache}
    (hz : z ∈ support (runO (gameRO K Tw) OwnedCache.empty)) :
    ∃ s₂ : OCache, (∀ cls, clsCount cls s₂ = 0) ∧ (z = (none, s₂) ∨
      ∃ l st S y, z.1 = some y ∧ (y, z.2) ∈ support (runO (Tw.out l st S) s₂)) := by
  unfold gameRO at hz
  simp only [runO_bind, runO_liftM, bind_map_left, mem_support_bind_iff] at hz
  obtain ⟨S, -, y₁, hy₁, T, -, hz⟩ := hz
  have h1 : ∀ cls, clsCount cls y₁.2 = 0 := fun cls =>
    Nat.le_zero.1 (clsCount_le_of_noDir cls (noDir_honQ _) hy₁)
  rw [udReal_eq, run'_bodyO, runO_bind, mem_support_bind_iff] at hz
  obtain ⟨w, hw, hz⟩ := hz
  have h2 : ∀ cls, clsCount cls w.2 = 0 := fun cls =>
    Nat.le_zero.1 ((clsCount_le_of_noDir cls (noDir_udGen S _ (fun _ => noDir_honQ _)
      (noDir_stage K S hp) _) hw).trans (h1 cls).le)
  refine ⟨w.2, h2, ?_⟩
  split at hz
  · rw [runO_map, support_map] at hz
    obtain ⟨u, hu, rfl⟩ := hz
    exact .inr ⟨_, _, _, u.1, rfl, hu⟩
  · simp only [runO, simulateQ_pure, StateT.run_pure, support_pure,
      Set.mem_singleton_iff] at hz
    exact .inl hz

section Lazy

variable (mode : Mode) (A : Security.Compression.Adversary)

/-- A weighted count of the real end of hybrid `k` is at most the largest weight times the cost
of the adversary. -/
theorem cntW_outR_le {q qs : ℕ} (hA : A.QueryBound q qs) (k : ℕ)
    {wt : Security.Compression.Query → ℕ} {W : ℕ} (hW : ∀ x, wt x ≤ W) {o : Option RecOut}
    (ho : o ∈ support (outR mode A k)) : cntW wt o ≤ W * q := by
  rw [outR, run'_implR_eq, support_map] at ho
  obtain ⟨z, hz, rfl⟩ := ho
  obtain ⟨s₂, -, hz' | ⟨l, st, S, y, hy, hsup⟩⟩ :=
    mem_support_runO_gameRO (stepK k) (udTwO_noDir mode A k) hz
  · rw [hz']
    exact Nat.zero_le _
  · have hc : cntW wt z.1 = wtSum wt y.2 := by rw [hy]; rfl
    rw [hc]
    change (y, z.2) ∈ support (runO (udOut mode A l st S) s₂) at hsup
    unfold udOut at hsup
    split at hsup
    · have h2 := length_le_of_mem_support_runO_rec (isQueryBoundP_udDist hA mode l st S) [] s₂
        hsup
      simp only [List.length_nil, zero_add] at h2
      exact (wtSum_le hW y.2).trans (Nat.mul_le_mul_left W h2)
    · simp only [runO, simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff,
        Prod.mk.injEq] at hsup
      rw [hsup.1]
      exact Nat.zero_le _

/-- **The weighted count in hybrid 0**: the expectation of the weighted count of the recorded
compression queries in the real end of the first hop. -/
noncomputable def udCountR (wt : Security.Compression.Query → ℕ) : ℝ≥0∞ :=
  ∑' o, Pr{let u ← outR mode A 0}[u = o] * (cntW wt o : ℝ≥0∞)

theorem udCountR_add (w₁ w₂ : Security.Compression.Query → ℕ) :
    udCountR mode A (fun x => w₁ x + w₂ x) = udCountR mode A w₁ + udCountR mode A w₂ := by
  rw [udCountR, udCountR, udCountR, ← tsum_mul_natCast_add]
  refine tsum_congr fun o => ?_
  cases o with
  | none => rfl
  | some y => simp only [cntW, wtSum_add]

/-- **A weighted count moves from hybrid 0 to hybrid 1 at the cost of the first hop.** -/
theorem udCountR_le {q qs : ℕ} (hA : A.QueryBound q qs)
    {wt : Security.Compression.Query → ℕ} {W : ℕ} (hW : ∀ x, wt x ≤ W) :
    udCountR mode A wt ≤ udCountW mode A 0 wt + (W * q : ℕ) * udErr mode A 0 :=
  tsum_mul_le_add_of_prEvent_le _ _ _ _ (W * q)
    (fun _ ho => cntW_outR_le mode A hA 0 hW ho) _ fun j => prEvent_cntW_outR_le mode A 0 wt j

/-- **The weighted count of `game3` is at most that of hybrid 0**, plus the largest weight times
the cost of the adversary times the average exhaustion term. -/
theorem g3CountW_le_udCountR {q qs : ℕ} (hA : A.QueryBound q qs)
    {wt : Security.Compression.Query → ℕ} {W : ℕ} (hW : ∀ x, wt x ≤ W) :
    g3CountW mode A wt ≤ udCountR mode A wt + (W * q : ℕ) * exhAvg mode := by
  refine tsum_mul_le_add_of_prEvent_le _ _ _ _ (W * q)
    (fun z hz => (wtSum_le hW z.2).trans (Nat.mul_le_mul_left W (length_out3_le mode A hA hz))) _
    fun j => ?_
  have h1 := prEvent_out3_le mode A (fun L => decide (j < wtSum wt L)) (by simp [wtSum])
  have conv : ∀ o : Option RecOut,
      ((o.map fun y : RecOut => decide (j < wtSum wt y.2)).getD false = true) ↔
        j < cntW wt o := by
    rintro (_ | y) <;> simp [cntW]
  simpa only [conv, decide_eq_true_eq] using h1

/-- **The weighted counts of `game3` and of hybrid 0 in the last hybrid.** A weighted count of
`game3` and a weighted count of hybrid 0, whose weights add up to at most `W` at every
compression query, are together at most the count of the sum of the weights in hybrid 6, plus
`W` times the cost of the adversary times the bounds of the six hops and the average exhaustion
term. -/
theorem g3CountW_add_udCountR_le {q qs : ℕ} (hA : A.QueryBound q qs)
    {w₃ w₀ : Security.Compression.Query → ℕ} {W : ℕ} (hW : ∀ x, w₃ x + w₀ x ≤ W) :
    g3CountW mode A w₃ + udCountR mode A w₀ ≤
      udCountW mode A 5 (fun x => w₃ x + w₀ x) +
        (W * q : ℕ) * (∑ k ∈ Finset.range 6, udErr mode A k + exhAvg mode) := by
  have h3 : ∀ x, w₃ x ≤ W := fun x => (Nat.le_add_right _ _).trans (hW x)
  have h1 := g3CountW_le_udCountR mode A hA h3
  have h2 := udCountR_le mode A hA hW
  have h4 := udCountW_le_add mode A hA 0 5 hW
  rw [Nat.zero_add] at h4
  have hs : ∑ k ∈ Finset.range 6, udErr mode A k =
      udErr mode A 0 + ∑ i ∈ Finset.range 5, udErr mode A (0 + 1 + i) := by
    rw [Finset.sum_range_succ' _ 5, add_comm]
    simp only [Nat.zero_add, add_comm]
  calc g3CountW mode A w₃ + udCountR mode A w₀
      ≤ (udCountR mode A w₃ + (W * q : ℕ) * exhAvg mode) + udCountR mode A w₀ :=
        add_le_add h1 le_rfl
    _ = udCountR mode A (fun x => w₃ x + w₀ x) + (W * q : ℕ) * exhAvg mode := by
        rw [udCountR_add]
        ring
    _ ≤ (udCountW mode A 0 (fun x => w₃ x + w₀ x) + (W * q : ℕ) * udErr mode A 0) +
          (W * q : ℕ) * exhAvg mode := add_le_add h2 le_rfl
    _ ≤ ((udCountW mode A 5 (fun x => w₃ x + w₀ x) +
          (W * q : ℕ) * ∑ i ∈ Finset.range 5, udErr mode A (0 + 1 + i)) +
          (W * q : ℕ) * udErr mode A 0) + (W * q : ℕ) * exhAvg mode :=
        add_le_add (add_le_add h4 le_rfl) le_rfl
    _ = _ := by
        rw [hs]
        ring

end Lazy

end BonsaiProof.Compression
