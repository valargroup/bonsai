module

public import Mathlib.Combinatorics.Enumerative.Stirling
public import Mathlib.Tactic

@[expose] public section

/-! Coverage of a fresh digest in the independent-view experiment.
Condition on its key and its eighteen target leaves. One fresh signing view hits that
key with probability p. Given n hits, each target leaf was exposed with probability
1 - (1023/1024)^n, independently across the eighteen trees. -/
namespace Zpq.Coverage

open Finset

variable (bits : Nat)

abbrev p : ℚ := 1 / (2:ℚ)^bits

/-- Expectation after s independent key selections, starting with n hits. -/
def avg (bits : Nat) : ℕ → (ℕ → ℚ) → ℕ → ℚ
  | 0, f, n => f n
  | s+1, f, n => (1-p bits) * avg bits s f n + p bits * avg bits s f (n+1)

private theorem avg_mono (s : ℕ) {f g : ℕ → ℚ} (h : ∀ n, f n ≤ g n) :
    ∀ n, avg bits s f n ≤ avg bits s g n := by
  induction s with
  | zero => exact h
  | succ s ih =>
    intro n
    have hp : (1:ℚ) ≤ 2^bits := one_le_pow₀ (by norm_num)
    exact add_le_add (mul_le_mul_of_nonneg_left (ih n) (sub_nonneg.mpr (by
      unfold p
      exact (div_le_one (by positivity)).mpr hp)))
      (mul_le_mul_of_nonneg_left (ih (n+1)) (by unfold p; positivity))

private theorem avg_const (s : ℕ) (c : ℚ) (n : ℕ) : avg bits s (fun _ => c) n = c := by
  induction s generalizing n with
  | zero => rfl
  | succ s ih => simp only [avg, ih]; ring

private theorem avg_add (s : ℕ) (f g : ℕ → ℚ) (n : ℕ) :
    avg bits s (fun x => f x + g x) n = avg bits s f n + avg bits s g n := by
  induction s generalizing n with
  | zero => rfl
  | succ s ih => simp only [avg, ih]; ring

theorem avg_scale (s : ℕ) (c : ℚ) (f : ℕ → ℚ) (n : ℕ) :
    avg bits s (fun x => c * f x) n = c * avg bits s f n := by
  induction s generalizing n with
  | zero => rfl
  | succ s ih => simp only [avg, ih]; ring

private theorem avg_sum (s : ℕ) (f : ℕ → ℕ → ℚ) (n k : ℕ) :
    avg bits s (fun x => ∑ j ∈ range k, f j x) n = ∑ j ∈ range k, avg bits s (f j) n := by
  induction k with
  | zero => simp [avg_const]
  | succ k ih => simp only [sum_range_succ, avg_add, ih]

private theorem avg_shift (s : ℕ) (f : ℕ → ℚ) (n : ℕ) :
    avg bits s f (n+1) = avg bits s (fun i => f (i+1)) n := by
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
    avg bits s (falling k) 0 = falling k s * (p bits)^k := by
  induction s generalizing k with
  | zero =>
    cases k with
    | zero => simp [avg, falling]
    | succ j => simp [avg, falling]
  | succ s ih =>
    cases k with
    | zero =>
      change avg bits (s+1) (fun n => (n.descFactorial 0 : ℚ)) 0 = _
      simp [falling, avg_const]
    | succ j =>
      rw [avg, avg_shift bits s _ 0]
      simp only [falling_step, avg_add, avg_scale, ih, pow_succ]
      ring

private theorem moment (s k : ℕ) :
    avg bits s (fun n => (n : ℚ)^k) 0 =
      ∑ j ∈ range (k+1), (Nat.stirlingSecond k j : ℚ) * (falling j s * (p bits)^j) := by
  have expand (n : ℕ) : (n : ℚ)^k =
      ∑ j ∈ range (k+1), (Nat.stirlingSecond k j : ℚ) * falling j n := by
    unfold falling
    exact_mod_cast Nat.pow_eq_sum_stirlingSecond_mul_descFactorial n k
  simp_rw [expand]
  rw [avg_sum]
  simp only [avg_scale, factorial_moment]

/-- Exact single-candidate probability in the independent-view occupancy model.
Conditioned on the candidate selecting a live signing position. -/
def freshCoverage (s : ℕ) : ℚ :=
  avg bits s (fun n => (1 - (1023/1024 : ℚ)^n)^18) 0

def bound (s : ℕ) : ℚ :=
  (1 / 2^180 : ℚ) * ∑ j ∈ range 19, (Nat.stirlingSecond 18 j : ℚ) * ((s : ℚ)*(p bits))^j

theorem bound_mono {s n : ℕ} (h : s ≤ n) : bound bits s ≤ bound bits n := by
  unfold bound
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply Finset.sum_le_sum
  intro j _
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply pow_le_pow_left₀ (by positivity)
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) (by unfold p; positivity)

theorem freshCoverage_le (s : ℕ) : freshCoverage bits s ≤ bound bits s := by
  have leaf (n : ℕ) : 1 - (1023/1024 : ℚ)^n ≤ (n : ℚ)/1024 := by
    have h := one_add_mul_le_pow (show (-2 : ℚ) ≤ -1/1024 by norm_num) n
    norm_num at h
    linarith
  have cover (n : ℕ) : (1 - (1023/1024 : ℚ)^n)^18 ≤
      (1/2^180 : ℚ) * (n : ℚ)^18 := by
    have hn : 0 ≤ 1 - (1023/1024 : ℚ)^n :=
      sub_nonneg.mpr (pow_le_one₀ (by norm_num) (by norm_num))
    have h := pow_le_pow_left₀ hn (leaf n) 18
    rw [div_pow (n : ℚ) 1024 18] at h
    norm_num at h ⊢
    linarith
  refine (avg_mono bits s cover 0).trans ?_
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
