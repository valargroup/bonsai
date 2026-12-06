module

public import Zpq.Lifetime

@[expose] public section
namespace Zpq.Coverage

open Finset

/-! Each endpoint represents an integer multiple of 2⁻²⁵⁶. Round down on
the left and up on the right at every multiplication, including squaring. -/
private def scale : ℕ := 2^256

private def decode (n : ℕ) : ℚ := n / (scale : ℚ)

private def mul (up : Bool) (x y : ℕ) : ℕ :=
  x*y / scale + (if up then 1 else 0)

private def power (up : Bool) (x : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => scale
  | k+1, s =>
    let half := power up x k (s/2)
    let square := mul up half half
    if s % 2 = 0 then square else mul up square x

private def endpoint (up : Bool) (x : ℚ) (s : ℕ) : ℚ :=
  decode (power up (⌊x * scale⌋₊ + (if up then 1 else 0)) 32 s)

private def estimate (up : Bool) (bits s : ℕ) : ℚ :=
  ∑ j ∈ range 19, coeff j * endpoint (if coeff j < 0 then !up else up) (base bits j) s

private def Encloses (lo hi : ℕ) (x : ℚ) : Prop :=
  decode lo ≤ x ∧ x ≤ decode hi

private theorem positive : 0 < scale := by decide

private theorem nonneg (n : ℕ) : 0 ≤ decode n := by unfold decode; positivity

private theorem mul_bounds (a b : ℕ) :
    Encloses (mul false a b) (mul true a b) (decode a * decode b) := by
  have pos : 0 < (scale : ℚ) := by exact_mod_cast positive
  unfold Encloses decode
  rw [div_mul_div_comm, ← div_div]
  constructor
  · apply div_le_div_of_nonneg_right _ pos.le
    rw [le_div_iff₀ pos]
    simpa [mul] using (show (((a*b/scale)*scale : ℕ) : ℚ) ≤ ↑(a*b : ℕ) by
      exact_mod_cast Nat.div_mul_le_self (a*b) scale)
  · apply div_le_div_of_nonneg_right _ pos.le
    rw [div_le_iff₀ pos]
    have h : a*b ≤ (a*b/scale+1)*scale := by
      rw [add_mul, one_mul]
      exact (Nat.lt_div_mul_add positive).le
    simpa [mul] using (show (↑(a*b : ℕ) : ℚ) ≤ ↑((a*b/scale+1)*scale : ℕ) by exact_mod_cast h)

private theorem Encloses.product {a b c d : ℕ} {x y : ℚ}
    (hx : Encloses a b x) (hy : Encloses c d y) :
    Encloses (mul false a c) (mul true b d) (x*y) :=
  ⟨(mul_bounds a c).1.trans (mul_le_mul hx.1 hy.1 (nonneg c) ((nonneg a).trans hx.1)),
    (mul_le_mul hx.2 hy.2 ((nonneg c).trans hy.1) (nonneg b)).trans (mul_bounds b d).2⟩

private theorem power_bounds {a b : ℕ} {x : ℚ} (hx : Encloses a b x)
    (k s : ℕ) (hs : s < 2^k) :
    Encloses (power false a k s) (power true b k s) (x^s) := by
  induction k generalizing s with
  | zero =>
    have : s = 0 := by simpa using hs
    simp [this, power, Encloses, decode, scale]
  | succ k ih =>
    rw [pow_succ] at hs
    have half := ih (s/2) (by omega)
    have sq := half.product half
    simp only [power]
    split
    · rwa [← pow_add, show s/2 + s/2 = s by omega] at sq
    · have odd := sq.product hx
      rwa [← pow_add, ← pow_succ, show s/2 + s/2 + 1 = s by omega] at odd

private theorem endpoint_bounds (x : ℚ) (hx : 0 ≤ x) (s : ℕ) (hs : s < 2^32) :
    endpoint false x s ≤ x^s ∧ x^s ≤ endpoint true x s := by
  have pos : 0 < (scale : ℚ) := by exact_mod_cast positive
  apply power_bounds _ 32 s hs
  unfold Encloses decode
  simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero, Nat.cast_add, Nat.cast_one]
  rw [div_le_iff₀ pos, le_div_iff₀ pos]
  exact ⟨Nat.floor_le (by positivity), (Nat.lt_floor_add_one _).le⟩

private theorem estimate_bounds (bits s : ℕ) (hs : s < 2^32) :
    estimate false bits s ≤ freshCoverage bits s ∧
    freshCoverage bits s ≤ estimate true bits s := by
  have step (j : ℕ) := endpoint_bounds (base bits j) (by
    have hp : p bits ≤ 1 := (div_le_one (by positivity)).mpr (one_le_pow₀ (by norm_num))
    exact add_nonneg (sub_nonneg.mpr hp) (by unfold p; positivity)) s hs
  rw [freshCoverage_eq_sum]
  constructor
  · apply sum_le_sum
    intro j _
    split
    · exact mul_le_mul_of_nonpos_left (step j).2 (by order)
    · exact mul_le_mul_of_nonneg_left (step j).1 (by order)
  · apply sum_le_sum
    intro j _
    split
    · exact mul_le_mul_of_nonpos_left (step j).1 (by order)
    · exact mul_le_mul_of_nonneg_left (step j).2 (by order)

/-- Strict inequalities on consecutive counts certify the last count meeting
the target. The nine omitted bits contribute the factor 1/512 only once. -/
theorem regular_crossing :
    freshCoverage 23 2921618 / 512 < (1:ℚ)/2^160 ∧
    (1:ℚ)/2^160 < freshCoverage 23 2921619 / 512 := by
  constructor
  · refine lt_of_le_of_lt (div_le_div_of_nonneg_right
      (estimate_bounds 23 2921618 (by decide)).2 (by norm_num : (0:ℚ) ≤ 512)) ?_
    decide +kernel
  · refine lt_of_lt_of_le ?_ (div_le_div_of_nonneg_right
      (estimate_bounds 23 2921619 (by decide)).1 (by norm_num : (0:ℚ) ≤ 512))
    decide +kernel

/-- All positions are live for custody keys. -/
theorem custody_crossing :
    freshCoverage 32 462276008 < (1:ℚ)/2^160 ∧
    (1:ℚ)/2^160 < freshCoverage 32 462276009 := by
  constructor
  · refine lt_of_le_of_lt (estimate_bounds 32 462276008 (by decide)).2 ?_
    decide +kernel
  · refine lt_of_lt_of_le ?_ (estimate_bounds 32 462276009 (by decide)).1
    decide +kernel

end Zpq.Coverage
end
