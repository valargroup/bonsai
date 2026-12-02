module

public import Mathlib.Combinatorics.Enumerative.Stirling
public import Mathlib.Tactic

@[expose] public section

/-! Coverage of a fresh digest in the independent-view experiment.
Condition on its key and its sixteen target leaves. One fresh signing view hits that
key with probability p. Given n hits, each target leaf was exposed with probability
1 - (511/512)^n, independently across the sixteen trees. -/
namespace Zpq.Coverage

open Finset

abbrev p : ℚ := 1 / 2^29

/-- Expectation after s independent key selections, starting with n hits. -/
def avg : ℕ → (ℕ → ℚ) → ℕ → ℚ
  | 0, f, n => f n
  | s+1, f, n => (1-p) * avg s f n + p * avg s f (n+1)

private theorem avg_mono (s : ℕ) {f g : ℕ → ℚ} (h : ∀ n, f n ≤ g n) :
    ∀ n, avg s f n ≤ avg s g n := by
  induction s with
  | zero => exact h
  | succ s ih =>
    intro n
    exact add_le_add (mul_le_mul_of_nonneg_left (ih n) (by norm_num [p]))
      (mul_le_mul_of_nonneg_left (ih (n+1)) (by norm_num [p]))

private theorem avg_const (s : ℕ) (c : ℚ) (n : ℕ) : avg s (fun _ => c) n = c := by
  induction s generalizing n with
  | zero => rfl
  | succ s ih => simp only [avg, ih]; ring

private theorem avg_add (s : ℕ) (f g : ℕ → ℚ) (n : ℕ) :
    avg s (fun x => f x + g x) n = avg s f n + avg s g n := by
  induction s generalizing n with
  | zero => rfl
  | succ s ih => simp only [avg, ih]; ring

theorem avg_scale (s : ℕ) (c : ℚ) (f : ℕ → ℚ) (n : ℕ) :
    avg s (fun x => c * f x) n = c * avg s f n := by
  induction s generalizing n with
  | zero => rfl
  | succ s ih => simp only [avg, ih]; ring

private theorem avg_sum (s : ℕ) (f : ℕ → ℕ → ℚ) (n k : ℕ) :
    avg s (fun x => ∑ j ∈ range k, f j x) n = ∑ j ∈ range k, avg s (f j) n := by
  induction k with
  | zero => simp [avg_const]
  | succ k ih => simp only [sum_range_succ, avg_add, ih]

private theorem avg_shift (s : ℕ) (f : ℕ → ℚ) (n : ℕ) :
    avg s f (n+1) = avg s (fun i => f (i+1)) n := by
  induction s generalizing n with
  | zero => rfl
  | succ s ih => simp only [avg, ← ih]

private def falling (k n : ℕ) : ℚ := n.descFactorial k

private theorem falling_step (j n : ℕ) :
    falling (j+1) (n+1) = falling (j+1) n + (j+1) * falling j n := by
  unfold falling
  exact_mod_cast (show (n+1).descFactorial (j+1) =
      n.descFactorial (j+1) + (j+1)*n.descFactorial j by
    rw [Nat.succ_descFactorial_succ]
    nlinarith [Nat.descFactorial_mul_self n j])

private theorem factorial_moment (s k : ℕ) :
    avg s (falling k) 0 = falling k s * p^k := by
  induction s generalizing k with
  | zero =>
    cases k with
    | zero => simp [avg, falling]
    | succ j => simp [avg, falling]
  | succ s ih =>
    cases k with
    | zero =>
      change avg (s+1) (fun n => (n.descFactorial 0 : ℚ)) 0 = _
      simp [falling, avg_const]
    | succ j =>
      rw [avg, avg_shift s _ 0]
      simp only [falling_step, avg_add, avg_scale, ih, pow_succ]
      ring

private theorem moment (s k : ℕ) :
    avg s (fun n => (n : ℚ)^k) 0 =
      ∑ j ∈ range (k+1), (Nat.stirlingSecond k j : ℚ) * (falling j s * p^j) := by
  have expand (n : ℕ) : (n : ℚ)^k =
      ∑ j ∈ range (k+1), (Nat.stirlingSecond k j : ℚ) * falling j n := by
    unfold falling
    exact_mod_cast Nat.pow_eq_sum_stirlingSecond_mul_descFactorial n k
  simp_rw [expand]
  rw [avg_sum]
  simp only [avg_scale, factorial_moment]

/-- Exact single-candidate probability in the independent-view occupancy model.
The extra factor is the probability that the candidate's eight grinding bits pass. -/
def freshCoverage (s : ℕ) : ℚ :=
  avg s (fun n => (1/256 : ℚ) * (1 - (511/512 : ℚ)^n)^16) 0

def bound (s : ℕ) : ℚ :=
  (1 / 2^152 : ℚ) * ∑ j ∈ range 17, (Nat.stirlingSecond 16 j : ℚ) * ((s : ℚ)*p)^j

theorem bound_mono {s n : ℕ} (h : s ≤ n) : bound s ≤ bound n := by
  unfold bound
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply Finset.sum_le_sum
  intro j _
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply pow_le_pow_left₀ (by positivity)
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) (by norm_num [p])

theorem freshCoverage_le (s : ℕ) : freshCoverage s ≤ bound s := by
  have leaf (n : ℕ) : 1 - (511/512 : ℚ)^n ≤ (n : ℚ)/512 := by
    have h := one_add_mul_le_pow (show (-2 : ℚ) ≤ -1/512 by norm_num) n
    norm_num at h
    linarith
  have cover (n : ℕ) : (1/256 : ℚ) * (1 - (511/512 : ℚ)^n)^16 ≤
      (1/2^152 : ℚ) * (n : ℚ)^16 := by
    have hn : 0 ≤ 1 - (511/512 : ℚ)^n :=
      sub_nonneg.mpr (pow_le_one₀ (by norm_num) (by norm_num))
    have h := pow_le_pow_left₀ hn (leaf n) 16
    rw [div_pow (n : ℚ) 512 16] at h
    norm_num at h ⊢
    linarith
  refine (avg_mono s cover 0).trans ?_
  rw [avg_scale, moment]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply sum_le_sum
  intro j _
  rw [mul_pow]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  unfold falling
  exact_mod_cast Nat.descFactorial_le_pow s j

end Zpq.Coverage

end
