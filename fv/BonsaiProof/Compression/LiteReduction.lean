import BonsaiProof.Compression.LiteWide
import BonsaiProof.Compression.LiteCost
import BonsaiProof.Compression.LiteOpen
import BonsaiProof.Compression.QueryCharge

/-!
# From the real byte experiment to a Lite security level

First remove coverage in the real game. `security_of_uncovered` reduces the security
statement to the remaining wins averaged over tables, with an explicit allowance for
the cost of separate hops. `security_of_cases` uses concrete witnesses from the verifier
and signing history. `security_of_comparison` recovers the tighter coefficients
when the two charges per query can be justified on one distribution.

The comparison is open. The argument in
`fv/lite-icm.md` proposes an eager construction for it. In particular, the cache
in `real` must still be the original, lazily sampled cache. Replacing it by the
eager table would invalidate the application of `coverage_sharp`.

We budget two units per paid query plus the FORS moment and one unit of
`2^-154` for the full-width coincidences. The small-query case uses the cost of the two mandatory message
hashes. The large-query case uses the probability ceiling.
-/

open OracleComp ENNReal NNReal

namespace BonsaiProof.Compression.Lite

open BonsaiSpec.Scheme BonsaiSpec.Security.Compression BonsaiSpec.Security.Lite
  BonsaiProof.Numerics.IcmEvents SchemeGame

/-- A joint execution of the real game and a comparison game. Each of the
`q` slots is a direct compression or a verification compression, with unused
slots padded by empty events. The `wide` slots cover comparisons of 512-bit
values, including guesses of hidden chaining values. -/
structure Comparison (mode : Mode) (A : Adversary) (q qs : ℕ) where
  Ω : Type
  joint : ProbComp Ω
  real : Ω → Bool × Cache
  marginal : real <$> joint =ᵈ run scheme mode A
  sim : Simulation
  opened : Ω → Bool × ℕ
  /-- Both the opening failure flag and the endpoint count come from the
  same deferred simulation of the two secret families. -/
  opening_marginal : opened <$> joint =ᵈ openingRun sim
  slot : Fin q → QueryCharge Ω
  /-- Every logged endpoint must have a paid query. Precomputed endpoints
  use the challenge interface and must stay out of this count. -/
  paid : (∑' z, Pr{let u ← openingRun sim}[u = z] * z.2) ≤ ∑ i, (slot i).opening
  wide : Fin (2 ^ 290) → Ω → Prop
  /-- A full-width test compares an independent value to a fixed candidate. -/
  wide_test : ∀ i, Pr{let w ← joint}[wide i w] ≤ 1 / 2 ^ 512
  /-- The hidden guesses, target tests and prepared searches of one slot are
  all measured on this joint distribution. -/
  charges : ∀ i, (slot i).Local joint (1 / 2 ^ 144) (1 / 2 ^ costBits mode) (2 ^ 32)
  /-- The pathwise reduction, including the length and ownership conditions of
  `Cover`. This obligation refers to every winning execution in the support. -/
  split : ∀ w ∈ support joint, (real w).1 = true →
    Cover mode qs (real w).2 ∨
      ((opened w).1 = true ∨ ∃ i, (slot i).Bad (2 ^ 32) w) ∨ ∃ i, wide i w

/-- The simulator is only needed where the signing history fits the FORS
calculation and at least half the randomizer space is available. -/
def HasComparisonAt (mode : Mode) (limit : ℕ) : Prop :=
  ∀ (A : Adversary) (q qs : ℕ), scheme.QueryBound A q qs →
    qs ≤ limit → 2 ≤ q → q + 2 ^ 116 ≤ 2 ^ 143 → Nonempty (Comparison mode A q qs)

/-- Restrict an existing comparison to a smaller signing budget. A larger
budget requires the simulation laws to hold for the additional requests. -/
theorem HasComparisonAt.restrict {mode : Mode} {small large : ℕ}
    (h : HasComparisonAt mode large) (hle : small ≤ large) : HasComparisonAt mode small :=
  fun A q qs hA hn => h A q qs hA (hn.trans hle)

variable {mode : Mode} {A : Adversary} {q qs : ℕ}

set_option exponentiation.threshold 512 in
/-- At most `2^144` samples, each compared with fewer than `2^146` values.
The generous allowance also covers the hidden states of the keyed chains. -/
theorem Comparison.wide_bound (C : Comparison mode A q qs) :
    Pr{let w ← C.joint}[∃ i, C.wide i w] ≤ 1 / 2 ^ 154 := by
  refine (prEvent_exists_le_card_mul C.joint C.wide C.wide_test).trans ?_
  rw [Fintype.card_fin]
  exact natCast_mul_inv_le (by decide)

/-- Sum the slot costs without transferring counts between different games. -/
theorem Comparison.slot_bound (C : Comparison mode A q qs) :
    Pr{let w ← C.joint}[(C.opened w).1 = true ∨ ∃ i, (C.slot i).Bad (2 ^ 32) w] ≤
      q * (2 * (1 / 2 ^ 144)) := by
  have he := C.opening_marginal.prEvent_eq (fun z => z.1 = true)
  rw [prEvent_map] at he
  have ho := (he.le.trans (opening_bound C.sim)).trans (mul_le_mul_right C.paid _)
  refine (prEvent_or_le _ _ _).trans ((add_le_add ho
    (prEvent_exists_le _ (fun i => (C.slot i).Bad (2 ^ 32)))).trans ?_)
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  have hp : (1 / 2 ^ costBits mode : ℝ≥0∞) ≠ 0 := by
    rw [one_div]
    exact ENNReal.inv_ne_zero.mpr (by finiteness)
  refine (Finset.sum_le_sum (fun i _ => (C.charges i).bound hp (by finiteness))).trans ?_
  simp

/-- Lite pays the existing coverage cost on the real record, even when the rest of
the argument starts by sampling the full table. The remaining event includes every
win for which the ownership or history-length side condition of coverage fails. -/
theorem advantage_le_coverage_add_uncovered (mode : Mode) {A : Adversary} {q n limit u : ℕ}
    (hA : scheme.QueryBound A q n) (hn : n ≤ limit) (hu : charge mode limit ≤ u) :
    scheme.advantage mode A ≤ q * (u / 2 ^ 154) +
      avg fun g => Pr{let z ← atTable g scheme mode A}[z.1 = true ∧ ¬ Cover mode n z.2] := by
  rw [project, ← event_eq_average scheme mode A (fun z => z.1 = true ∧ ¬ Cover mode n z.2)]
  refine le_trans ?_ (add_le_add (coverage_sharp mode hA hn hu) le_rfl)
  refine le_trans ?_ (prEvent_or_le _ _ _)
  exact prEvent_mono_of_support _ _ _ fun z _ hz =>
    or_iff_not_imp_left.mpr fun h => ⟨hz, h⟩

/-- Three events are still to be bounded in the real experiment.
Only prepared points need the first-access record. Changes and openings
refer to the submitted bytes and the honest values at a fixed table. -/
def Residual (g : Table) (z : Transcript scheme × Cache) :=
  DigestTrace.Prepared g z.1 z.2 ∨ Match g z.1 ∨ OpeningGuess g z.1

theorem residual_le (mode : Mode) {n : ℕ} (ha : scheme.QueryBound A q n)
    (hn : n ≤ 2 ^ 21) (hq : q + 2 ^ 116 ≤ 2 ^ 143) :
    (avg fun g => Pr{let z ← transcriptAt scheme g mode A}[Remaining g mode z]) ≤
      (avg fun g => Pr{let z ← transcriptAt scheme g mode A}[Residual g z]) + 1 / 2 ^ 222 := by
  have hw := wide_bound mode ha hq hn
  rw [event_eq_average] at hw
  refine le_trans ?_ (add_le_add le_rfl hw)
  rw [← avg_add]
  refine avg_mono fun g => ?_
  rw [project_transcript, prEvent_map]
  refine le_trans ?_ (prEvent_or_le _ _ _)
  refine prEvent_mono_of_support _ _ _ fun z hz h => ?_
  rcases split_remaining g mode z h with ho | hr
  · rcases DigestTrace.ownership g hz ho with hp | hp
    · exact .inl (.inl hp)
    · exact .inr (DigestTrace.prior_collision g ha hz hp)
  · exact .inl (.inr hr)

/-- The real advantage outside the trivial range. The first term covers
all FORS history collisions. The last term covers full-width coincidences
on both signing and verification hashes, including rejected trials. -/
theorem advantage_le_residual (mode : Mode) {n : ℕ} (ha : scheme.QueryBound A q n)
    (hn : n ≤ 2 ^ 21) (hq : q + 2 ^ 116 ≤ 2 ^ 143) :
    scheme.advantage mode A ≤ q * ((charge mode n : ℝ≥0∞) / 2 ^ 154) +
      ((avg fun g => Pr{let z ← transcriptAt scheme g mode A}[Residual g z]) + 1 / 2 ^ 222) := by
  exact (advantage_le_coverage_add_uncovered mode ha le_rfl le_rfl).trans
    (add_le_add le_rfl ((avg_mono fun g => uncovered_le_cases g mode ha).trans
      (residual_le mode ha hn hq)))

/-- The coefficient includes the two units for every direct or verification
query, the rounded FORS moment and `1/1024` of a unit for all wide tests. -/
noncomputable def coefficient (u : ℕ) : ℝ≥0 :=
  (u : ℝ≥0) * (1 / 2 ^ 10) + (2 + 1 / 2 ^ 10)

theorem rate_sum (u : ℕ) :
    (u : ℝ≥0∞) / 2 ^ 154 + (2 * (1 / 2 ^ 144) + 1 / 2 ^ 154) =
      coefficient u / (2 : ℝ≥0∞) ^ 144 := by
  rw [← mul_one_div, inv_two_pow_add 10 144]
  rw [coefficient, ENNReal.coe_add, ENNReal.coe_add, ENNReal.coe_mul, ENNReal.coe_natCast,
    ENNReal.coe_div (by norm_num), ENNReal.coe_pow, ENNReal.coe_one, ENNReal.coe_ofNat,
    ← mul_one_div (_ + _ : ℝ≥0∞)]
  ring

theorem large_cost (u : ℕ) (h : ¬ q + 2 ^ 116 ≤ 2 ^ 143) :
    1 ≤ coefficient u * (q : ℝ≥0∞) / 2 ^ 144 := by
  have hn : 1024 * 2 ^ 144 ≤ 2049 * q := by omega
  have hc : (2049 / 1024 : ℝ≥0∞) ≤ coefficient u := by
    have h' : (2049 / 1024 : ℝ≥0) ≤ coefficient u := by
      refine le_trans ?_ (le_add_left (le_refl (2 + 1 / 2 ^ 10 : ℝ≥0)))
      norm_num
    have e := ENNReal.coe_le_coe.mpr h'
    rwa [ENNReal.coe_div (by norm_num), ENNReal.coe_ofNat, ENNReal.coe_ofNat] at e
  refine le_trans ?_ (ENNReal.div_le_div_right (mul_le_mul_left hc _) _)
  rw [ENNReal.le_div_iff_mul_le (.inl (by positivity)) (.inl (by simp)), one_mul,
    mul_comm _ (q : ℝ≥0∞), ← mul_div_assoc, mul_comm (q : ℝ≥0∞),
    ENNReal.le_div_iff_mul_le (.inl (by positivity)) (.inl (by simp)),
    mul_comm _ (1024 : ℝ≥0∞)]
  exact_mod_cast hn

/-- A route to the release statement that allows separate probability comparisons.
After removing coverage on the real record, spend two query units plus any extra
cost of the separate hops. The estimate below remains to be proved. It does not
require constructing the joint simulator in the draft. -/
theorem security_of_uncovered (mode : Mode) {limit u : ℕ}
    (hu : charge mode limit ≤ u) (extra : ℝ≥0)
    (hr : ∀ (A : Adversary) (q n : ℕ), scheme.QueryBound A q n →
      n ≤ limit → 2 ≤ q → q + 2 ^ 116 ≤ 2 ^ 143 →
      (avg fun g => Pr{let z ← atTable g scheme mode A}[z.1 = true ∧ ¬ Cover mode n z.2]) ≤
        q * (2 * (1 / 2 ^ 144)) + 1 / 2 ^ 154 + extra * (q : ℝ≥0∞) / 2 ^ 144) :
    scheme.SecurityLevelC mode limit (coefficient u + extra) 0 fun _ _ => 0 := by
  refine ⟨fun A q n hn hA => ?_, fun _ _ _ _ => zero_le⟩
  rw [add_zero, ENNReal.coe_zero, add_zero, ENNReal.coe_add, add_mul, ENNReal.add_div]
  change _ ≤ coefficient u * (q : ℝ≥0∞) / 2 ^ 144 + extra * (q : ℝ≥0∞) / 2 ^ 144
  by_cases hq : q < 2
  · rw [advantage_eq_zero mode hA hq]
    exact zero_le
  by_cases hmid : q + 2 ^ 116 ≤ 2 ^ 143
  · refine (advantage_le_coverage_add_uncovered mode hA hn hu).trans
      ((add_le_add le_rfl (hr A q n hA hn (by omega) hmid)).trans ?_)
    rw [← add_assoc]
    refine add_le_add ?_ le_rfl
    have hw : (1 : ℝ≥0∞) / 2 ^ 154 ≤ q * (1 / 2 ^ 154 : ℝ≥0∞) :=
      le_mul_of_one_le_left' (by exact_mod_cast (show 1 ≤ q by omega))
    refine (add_le_add le_rfl (add_le_add le_rfl hw)).trans_eq ?_
    rw [← mul_add, ← mul_add, rate_sum, ← mul_div_assoc, mul_comm]
  · exact (prEvent_le_one _).trans ((large_cost u hmid).trans (le_add_right le_rfl))

/-- After deterministic extraction, it suffices to bound the concrete cases
outside real coverage. Separate game hops can each spend their own query
budget by adding their coefficients to `extra`. -/
theorem security_of_cases (mode : Mode) {limit u : ℕ}
    (hu : charge mode limit ≤ u) (extra : ℝ≥0)
    (hr : ∀ (A : Adversary) (q n : ℕ), scheme.QueryBound A q n →
      n ≤ limit → 2 ≤ q → q + 2 ^ 116 ≤ 2 ^ 143 →
      (avg fun g => Pr{let z ← transcriptAt scheme g mode A}[Remaining g mode z]) ≤
        q * (2 * (1 / 2 ^ 144)) + 1 / 2 ^ 154 + extra * (q : ℝ≥0∞) / 2 ^ 144) :
    scheme.SecurityLevelC mode limit (coefficient u + extra) 0 fun _ _ => 0 := by
  apply security_of_uncovered mode hu
  intro A q n hA hn hq hm
  exact (avg_mono fun g => uncovered_le_cases g mode hA).trans (hr A q n hA hn hq hm)

/-- The joint simulation supplies the residual estimate with zero extra cost. -/
theorem security_of_comparison_at {mode : Mode} {limit u : ℕ}
    (hu : charge mode limit ≤ u) (hc : HasComparisonAt mode limit) :
    scheme.SecurityLevelC mode limit (coefficient u) 0 fun _ _ => 0 := by
  have e := security_of_uncovered mode hu 0
  rw [add_zero] at e
  apply e
  intro A q n hA hn hq hm
  obtain ⟨C⟩ := hc A q n hA hn hq hm
  let E : Bool × Cache → Prop := fun z => z.1 = true ∧ ¬ Cover mode n z.2
  have he := C.marginal.prEvent_eq E
  rw [prEvent_map] at he
  rw [← event_eq_average scheme mode A E, ← he, ENNReal.coe_zero, zero_mul, ENNReal.zero_div,
    add_zero]
  refine le_trans ?_ ((prEvent_or_le _ _ _).trans (add_le_add C.slot_bound C.wide_bound))
  exact prEvent_mono_of_support _ _ _ fun w hw h => (C.split w hw h.1).resolve_left h.2

/-! ## Target budgets -/

/-- These limits are independent of the number of live positions. -/
def targetBudget : Mode → ℕ
  | .custody => 1000000
  | .regular => 100000

def HasComparison (mode : Mode) : Prop := HasComparisonAt mode (targetBudget mode)

def targetUnits : Mode → ℕ
  | .custody => 285
  | .regular => 371

open BonsaiProof.Numerics.ForsCoverage

/-- Coefficients of the moment polynomial for seventeen FORS trees. -/
theorem stirlingRow_17 : stirlingRow 17 = [0, 1, 65535, 21457825, 694337290, 5652751651,
    17505749898, 25708104786, 20415995028, 9528822303, 2758334150, 512060978, 62022324,
    4910178, 249900, 7820, 136, 1] := by
  decide +kernel

theorem target_charge (mode : Mode) : charge mode (targetBudget mode) = targetUnits mode := by
  suffices charge mode (targetBudget mode) ≤ targetUnits mode ∧
      targetUnits mode - 1 < charge mode (targetBudget mode) by omega
  rw [charge_le_iff, ← not_le, charge_le_iff, not_le]
  cases mode <;>
    simp only [moment, coverageBound, Finset.sum_range_succ, Finset.sum_range_zero,
      ← stirlingRow_getD, stirlingRow_17] <;>
    norm_num [targetBudget, targetUnits, liveCount, topCount, botCount, BonsaiSpec.Lite.profile,
      Profile.lite, Profile.bottom, Layer.built, forsHeight]

noncomputable def targetCoefficient : Mode → ℝ≥0
  | .custody => 1167 / 512
  | .regular => 605 / 256

theorem security_of_comparison {mode : Mode} (hc : HasComparison mode) :
    scheme.SecurityLevelC mode (targetBudget mode) (targetCoefficient mode) 0 fun _ _ => 0 := by
  have h : coefficient (targetUnits mode) = targetCoefficient mode := by
    cases mode <;> rw [← NNReal.coe_inj] <;> norm_num [targetUnits, coefficient, targetCoefficient]
  rw [← h]
  exact security_of_comparison_at (target_charge mode).le hc

end BonsaiProof.Compression.Lite
