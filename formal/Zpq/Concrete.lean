module

public import Zpq.Simulation

@[expose] public section
namespace Zpq
open Game
set_option exponentiation.threshold 512

/-- The bound becomes trivial beyond the signing budget. -/
def forgeryBound (mode : Mode) (s q : ℕ) : ℚ :=
  if s ≤ signingLimit mode then min 1 ((((gateCount mode : ℚ) + 4) * q + 1314) / 2^160)
  else 1

private theorem atMostOne (c : Coins Bool) : probability c ≤ 1 := by
  refine le_trans (expect_mono c (g := fun _ => 1) ?_) (expect_const _ _).le
  intro b
  split <;> norm_num

private theorem coverage {mode : Mode} {s : ℕ} (hs : s ≤ signingLimit mode) :
    coverageCost mode s ≤ 1 / (2:ℚ)^160 := by
  cases mode with
  | regular =>
    exact (div_le_div_of_nonneg_right (Coverage.freshCoverage_mono 23
      (hs.trans (by decide : signingLimit .regular ≤ 2921618))) (by norm_num : (0:ℚ) ≤ 512)).trans
        Coverage.regular_crossing.1.le
  | custody =>
    exact (Coverage.freshCoverage_mono 32
      (hs.trans (by decide : signingLimit .custody ≤ 462276008))).trans Coverage.custody_crossing.1.le

private theorem wide {mode : Mode} {s q : ℕ} (hs : s ≤ signingLimit mode) (hq : q ≤ 2^160) :
      (pairs (innerCount mode s q) + innerCount mode s q * (q+1) : ℕ)/(2:ℚ)^512 ≤
        1/(2:ℚ)^160 := by
  let N : ℕ := 2^160
  let m := innerCount mode s q
  have hm : m ≤ 2*N := by
    have hs' : s * trials mode ≤ 2^53 :=
      (Nat.mul_le_mul_right _ hs).trans (by cases mode <;> decide)
    exact (Nat.add_le_add_right (Nat.add_le_add hs' hq) 1).trans (by decide)
  have hq' : q+1 ≤ 2*N := (Nat.add_le_add_right hq 1).trans (by decide)
  have mono {a b : ℕ} (hab : a ≤ b) : pairs a ≤ pairs b :=
    Nat.div_le_div_right (Nat.mul_le_mul hab (Nat.sub_le_sub_right hab 1))
  have bound : pairs m + m*(q+1) ≤ 7*N^2 :=
    (Nat.add_le_add (mono hm) (Nat.mul_le_mul hm hq')).trans
      (by decide)
  refine le_trans (div_le_div_of_nonneg_right (Nat.cast_le (α := ℚ) |>.mpr bound)
    (by positivity)) ?_
  norm_num [N]

attribute [local irreducible] ByteTrace.traces ByteTrace.game probability experiment

/-- Compose the simulation, accounting for verification even at q = 0. -/
theorem concreteBound {mode : Mode} {s q : ℕ} {a : Bytes → Strategy s q}
    (hs : s ≤ signingLimit mode) (sim : Simulation mode a) :
    probability (experiment mode a) ≤ forgeryBound mode s q := by
  rw [forgeryBound, ite_eq_left hs]
  refine le_min (atMostOne _) ?_
  by_cases hq : q ≤ 2^160
  · have keys := ByteTrace.keyBound mode a sim.keyTests
    have inputs := ByteTrace.hiddenBound mode a sim.hiddenTests
    have targets := probeBound sim.targets
    have replay := replayBound mode sim.paths
    have cov := (paddedUnion sim.candidates _ sim.padDisclosures).trans
      (mul_le_mul_of_nonneg_left (coverage hs) (by positivity))
    rw [Nat.cast_pow, Nat.cast_ofNat] at replay
    simp only [show publicCalls q = q + 656 from rfl, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] at inputs targets cov
    linarith only [keys, sim.extract, inputs, targets, replay, cov,
      wide hs hq]
  · have large : (2:ℚ)^160 < q := by exact_mod_cast Nat.lt_of_not_ge hq
    refine (atMostOne _).trans ?_
    rw [le_div_iff₀ (by positivity)]
    nlinarith [show (0:ℚ) ≤ (gateCount mode : ℚ) * q by positivity]

theorem regularBound {s q : ℕ} {a : Bytes → Strategy s q}
    (hs : s ≤ 2^21) (sim : Simulation .regular a) :
    probability (experiment .regular a) ≤ min 1 ((516*(q:ℚ) + 1314)/2^160) := by
  have h := concreteBound hs sim
  simp only [forgeryBound, signingLimit, hs, ↓reduceIte, gateCount] at h
  norm_num at h ⊢
  exact h

theorem custodyBound {s q : ℕ} {a : Bytes → Strategy s q}
    (hs : s ≤ 2^28) (sim : Simulation .custody a) :
    probability (experiment .custody a) ≤ min 1 ((5*(q:ℚ) + 1314)/2^160) := by
  have h := concreteBound hs sim
  simp only [forgeryBound, signingLimit, hs, ↓reduceIte, gateCount] at h
  norm_num at h ⊢
  exact h

/-- The common benchmark follows for every query count, even after clipping. -/
theorem commonBound {mode : Mode} {s q : ℕ} {a : Bytes → Strategy s q}
    (hs : s ≤ signingLimit mode) (sim : Simulation mode a) :
    probability (experiment mode a) ≤ ((q:ℚ) + 1)/2^128 := by
  have h := concreteBound hs sim
  rw [forgeryBound, ite_eq_left hs] at h
  refine (le_trans h (min_le_right _ _)).trans ?_
  cases mode <;> norm_num [gateCount] <;> linarith [Nat.cast_nonneg (α := ℚ) q]

/-- Only in-budget strategies need a simulation. This implication intentionally
does not fill the whole-scheme acceptance gate. -/
theorem stronglyUnforgeableOfSimulation (mode : Mode)
    (simulate : ∀ s q (a : Bytes → Strategy s q), s ≤ signingLimit mode → Simulation mode a) :
    StronglyUnforgeable mode (forgeryBound mode) := by
  intro s q a
  by_cases hs : s ≤ signingLimit mode
  · exact concreteBound hs (simulate s q a hs)
  · simpa [forgeryBound, hs] using atMostOne (experiment mode a)

end Zpq
end
