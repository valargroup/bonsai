module

public import Zpq.Coverage

@[expose] public section

namespace Zpq.Coverage

open Finset

/-- Seeing another signature cannot hide a previously exposed secret. -/
theorem freshCoverage_mono (bits : ℕ) : Monotone (freshCoverage bits) := by
  let f := fun n : ℕ => (1 - (1023/1024 : ℚ)^n)^18
  have step (n : ℕ) : f n ≤ f (n+1) := by
    apply pow_le_pow_left₀ (sub_nonneg.mpr (pow_le_one₀ (by norm_num) (by norm_num)))
    exact sub_le_sub_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)) _
  apply monotone_nat_of_le_succ
  intro s
  change avg bits s f 0 ≤ avg bits (s+1) f 0
  rw [avg]
  rw [avg_shift bits s f 0]
  have h := mul_le_mul_of_nonneg_left (avg_mono bits s step 0) (show 0 ≤ p bits by unfold p; positivity)
  linarith

/-- A single selection multiplies the expected value of x raised to the
number of hits by (1-p)+p*x. -/
private theorem geometric (bits s : ℕ) (x : ℚ) (n : ℕ) :
    avg bits s (fun i => x^i) n = x^n * (1-p bits + p bits*x)^s := by
  induction s generalizing n with
  | zero => simp [avg]
  | succ s ih => simp only [avg, ih, pow_succ]; ring

def base (bits j : ℕ) : ℚ := 1 - p bits + p bits * (1023/1024 : ℚ)^j

def coeff (j : ℕ) : ℚ := (-1 : ℚ)^j * (Nat.choose 18 j : ℚ)

/-- Expand the conditional coverage before averaging over position hits.
Only nineteen terms remain, regardless of the number of signatures. -/
theorem freshCoverage_eq_sum (bits s : ℕ) :
    freshCoverage bits s = ∑ j ∈ range 19, coeff j * base bits j ^ s := by
  have expand (n : ℕ) : (1 - (1023/1024 : ℚ)^n)^18 =
      ∑ j ∈ range 19, coeff j * ((1023/1024 : ℚ)^j)^n := by
    rw [sub_eq_add_neg, add_comm, add_pow]
    apply sum_congr rfl
    intro j _
    rw [one_pow, neg_eq_neg_one_mul, mul_pow, ← pow_mul, Nat.mul_comm n j, pow_mul]
    unfold coeff
    ring
  unfold freshCoverage
  simp_rw [expand]
  rw [avg_sum]
  simp only [avg_scale, geometric, pow_zero, one_mul, base]

end Zpq.Coverage
end
