import BonsaiProof.Compression.LiteMonitor
import BonsaiProof.Compression.LiteParentHit

/-!
# Remaining private events after key expansion

The digest term is measured after replacing the master key. The opening
term still refers to the original table. Keeping these marginals explicit
prevents charging two different experiments to one query budget.
-/

open OracleComp OracleSpec ENNReal

namespace BonsaiProof.Compression.Lite

open BonsaiSpec.Scheme BonsaiSpec.Lite BonsaiSpec.Security.Compression
  BonsaiSpec.Security.Lite SchemeGame ProfileB BonsaiProof.Numerics.IcmEvents ROM

set_option exponentiation.threshold 512 in
theorem Master.small_of_cost {q n c : ℕ} (hq : q + 2 ^ 116 ≤ 2 ^ 143) (hn : n ≤ 2 ^ 21)
    (hb : setup profile + 2 ^ 21 * c ≤ 2 ^ 130) :
    Master.error (setup profile + (q + n * c)) ≤
      q * (1 / 2 ^ 288) + 1 / 2 ^ 157 := by
  have h : setup profile + (q + n * c) ≤ q + 2 ^ 130 := by
    have := Nat.mul_le_mul_right c hn
    omega
  generalize setup profile + (q + n * c) = L at h ⊢
  have hc : 2 * (L + 2 + 1) ≤ 2 ^ 146 := by omega
  have he : (1 / 2 ^ 158 : ℝ≥0∞) + 1 / 2 ^ 158 = 1 / 2 ^ 157 := by
    rw [← two_mul]
    simpa only [pow_one] using two_pow_mul_inv 1 157
  unfold Master.error
  rw [← he, ← add_assoc, mul_comm, mul_comm (1 / 2 ^ 512 : ℝ≥0∞)]
  refine add_le_add ?_ (le_trans (mul_le_mul_left (Nat.cast_le.mpr hc) _)
    (natCast_mul_inv_le (by decide)))
  refine le_trans (mul_le_mul_left (Nat.cast_le.mpr h) _) ?_
  rw [Nat.cast_add, add_mul]
  exact add_le_add le_rfl (natCast_mul_inv_le (by decide))

theorem Master.small {q n : ℕ} (hq : q + 2 ^ 116 ≤ 2 ^ 143) (hn : n ≤ 2 ^ 21) :
    Master.error (setup profile + (q + n * signCost profile)) ≤
      q * (1 / 2 ^ 288) + 1 / 2 ^ 157 :=
  small_of_cost hq hn (by decide +kernel)

noncomputable def preparedRisk (mode : Mode) (A : Adversary) :=
  Pr{let z ← Master.execute (Master.independent mode (Receipt.annotated A)) OwnedCache.empty}[
    Receipt.event (z.1, (pF z.2).log)]

noncomputable def openingRisk (mode : Mode) (A : Adversary) :=
  avg fun g => Pr{let z ← transcriptAt scheme g mode A}[OpeningGuess g z.1]

theorem advantage_le_expanded (mode : Mode) {A : Adversary} {q n : ℕ}
    (ha : scheme.QueryBound A q n) (hn : n ≤ 2 ^ 21) (hq : q + 2 ^ 116 ≤ 2 ^ 143) :
    scheme.advantage mode A ≤ q * ((charge mode n : ℝ≥0∞) / 2 ^ 154) +
      2 * (q * (1 / 2 ^ 144)) + preparedRisk mode A + openingRisk mode A +
      q * (1 / 2 ^ 288) + 1 / 2 ^ 157 + 2 * (1 / 2 ^ 222) := by
  have he := (Receipt.prepared_le mode A ha).trans (add_le_add le_rfl (Master.small hq hn))
  have h : (avg fun g => Pr{let z ← transcriptAt scheme g mode A}[PrivateEvent g z]) ≤
      preparedRisk mode A + (q * (1 / 2 ^ 288) + 1 / 2 ^ 157) + openingRisk mode A := by
    refine le_trans ?_ (add_le_add he le_rfl)
    unfold openingRisk
    rw [← avg_add]
    exact avg_mono fun g => prEvent_or_le _ _ _
  refine (advantage_le_private mode ha hn hq).trans ((add_le_add (add_le_add le_rfl h) le_rfl).trans ?_)
  exact le_of_eq (by ring)

end BonsaiProof.Compression.Lite
