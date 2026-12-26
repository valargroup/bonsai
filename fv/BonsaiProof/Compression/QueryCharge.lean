import BonsaiProof.ROM.HonestCollision

/-!
# A query budget shared with a rejection sampler

One paid query either creates an opportunity for a future signing search, or
tests a hidden input and a target output. All probabilities are on one joint
execution. In particular the class of each query may depend on earlier answers.

For a prepared randomizer the digest has to pass the mode filter before a search
can use it. The filter probability cancels against the rate at which a search
terminates. This argument needs neither independence between different queries
nor a fixed number of attempts by the signer.
-/

open OracleComp ENNReal

namespace BonsaiProof.Compression

/-- Records for one paid query, including its possible use by a later search.
`reach i` includes only runs with an initially eligible digest and an attempt at
counter `i` for its message. `useAt i` records selection of that particular
randomizer at this counter. Counters above the search limit need no records. -/
structure QueryCharge (Ω : Type) where
  digest : Ω → Prop
  /-- Probability mass reserved for recorded endpoint queries. The deferred
  opening lemma counts those queries across the whole execution. -/
  opening : ℝ≥0∞
  /-- A key or seed guess, disjoint in shape from an endpoint query. -/
  guess : Ω → Prop
  hit : Ω → Prop
  reach : ℕ → Ω → Prop
  useAt : ℕ → Ω → Prop

namespace QueryCharge

variable {Ω : Type} (s : QueryCharge Ω) (μ : ProbComp Ω)

/-- The failure modes charged to one query up to a fixed counter limit. -/
def Bad (limit : ℕ) (w : Ω) : Prop :=
  (s.guess w ∨ s.hit w) ∨ ∃ i < limit, s.useAt i w

/-- Unconditional forms of the local probability inequalities. `ε` is one
guess probability and `p` is the probability of passing the digest filter.
At least half the randomizer space must still yield fresh trials. -/
structure Local (ε p : ℝ≥0∞) (limit : ℕ) : Prop where
  guess : ε * s.opening + Pr{let w ← μ}[s.guess w] ≤ ε * Pr{let w ← μ}[¬ s.digest w]
  hit : Pr{let w ← μ}[s.hit w] ≤ ε * Pr{let w ← μ}[¬ s.digest w]
  start : Pr{let w ← μ}[s.reach 0 w] ≤ p * Pr{let w ← μ}[s.digest w]
  stop : ∀ i < limit, Pr{let w ← μ}[s.reach (i + 1) w] +
    p / 2 * Pr{let w ← μ}[s.reach i w] ≤ Pr{let w ← μ}[s.reach i w]
  select : ∀ i < limit, Pr{let w ← μ}[s.useAt i w] ≤ ε * Pr{let w ← μ}[s.reach i w]

variable {s μ} {ε p : ℝ≥0∞} {limit : ℕ}

/-- Sum the probability of reaching the counters, retaining the unused mass
at the end. This also covers a search which fails on every attempt. -/
theorem Local.tries (h : s.Local μ ε p limit) (n : ℕ) (hn : n ≤ limit) :
    Pr{let w ← μ}[s.reach n w] +
      p / 2 * ∑ i ∈ Finset.range n, Pr{let w ← μ}[s.reach i w] ≤
      p * Pr{let w ← μ}[s.digest w] := by
  induction n with
  | zero => simpa using h.start
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, add_comm (_ * ∑ _ ∈ _, _), ← add_assoc]
    exact (add_le_add (h.stop n hn) le_rfl).trans (ih (by omega))

/-- The expected charge for all attempts using a single prepared digest.
The rate is independent of the filter density for every positive finite `p`. -/
theorem Local.prepared (h : s.Local μ ε p limit) (hp : p ≠ 0) (ht : p ≠ ⊤) :
    Pr{let w ← μ}[∃ i < limit, s.useAt i w] ≤ 2 * ε * Pr{let w ← μ}[s.digest w] := by
  have hs := prEvent_exists_finset_le (Finset.range limit) μ s.useAt
  simp only [Finset.mem_range] at hs
  refine hs.trans ((Finset.sum_le_sum fun i hi => h.select i (Finset.mem_range.mp hi)).trans ?_)
  rw [← Finset.mul_sum]
  have hx := le_trans le_add_self (h.tries limit le_rfl)
  have he : p / 2 * 2 = p := ENNReal.div_mul_cancel (by norm_num) (by simp)
  have hy := (ENNReal.mul_le_mul_iff_right (show p / 2 ≠ 0 by
    exact ENNReal.div_ne_zero.mpr ⟨hp, by simp⟩) (by finiteness)).mp
    (hx.trans_eq (by rw [← mul_assoc, he] : p * Pr{let w ← μ}[s.digest w] =
      p / 2 * (2 * Pr{let w ← μ}[s.digest w])))
  exact (mul_le_mul_right hy ε).trans_eq (by ring)

/-- Two units per query, with the two kinds of charges paid on complementary
classes of the same run. -/
theorem Local.bound (h : s.Local μ ε p limit) (hp : p ≠ 0) (ht : p ≠ ⊤) :
    ε * s.opening + Pr{let w ← μ}[s.Bad limit w] ≤ 2 * ε := by
  unfold Bad
  refine (add_le_add le_rfl ((prEvent_or_le _ _ _).trans
    (add_le_add (prEvent_or_le _ _ _) (h.prepared hp ht)))).trans ?_
  rw [← add_assoc, ← add_assoc]
  refine (add_le_add (add_le_add h.guess h.hit) le_rfl).trans ?_
  rw [← two_mul, ← mul_assoc, ← mul_add, add_comm (Pr{let w ← μ}[¬ s.digest w]),
    prEvent_add_prEvent_not_eq_prEvent_true]
  simp

end QueryCharge
end BonsaiProof.Compression
