import BonsaiProof.Compression.LiteWide
import BonsaiProof.Compression.LiteCost

/-!
# Removing real coverage and full-width failures

Keep the coverage argument on the original first-access record. After
extracting a win, the verifier either changes a public input, uses a
prepared digest, or supplies a secret at an unopened address. The
subsequent comparisons bound those events separately.
-/

open OracleComp ENNReal

namespace BonsaiProof.Compression.Lite

open BonsaiSpec.Scheme BonsaiSpec.Security.Compression BonsaiSpec.Security.Lite
  SchemeGame

variable {A : Adversary} {q : ℕ}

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

end BonsaiProof.Compression.Lite
