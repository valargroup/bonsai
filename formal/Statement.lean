module

public import Zpq.Concrete
public import Zpq.OracleLaw
public import Zpq.SignerSearch
public import Zpq.Crossings
public import Zpq.IndependentViews
public import Zpq.WotsTargets

@[expose] public section
namespace Zpq

/-- The strict checks at adjacent counts settle every possible signing count,
including counts outside the range of the numerical evaluator. -/
private theorem lifetime {prob : ℕ → ℚ} {limit : ℕ} (mono : Monotone prob)
    (crossing : prob limit < (1:ℚ)/2^160 ∧ (1:ℚ)/2^160 < prob (limit+1)) (s : ℕ) :
    prob s ≤ (1:ℚ)/2^160 ↔ s ≤ limit := by
  constructor
  · intro h
    by_contra! hlt
    exact (not_lt_of_ge h) (crossing.2.trans_le (mono hlt))
  · exact fun h => (mono h).trans crossing.1.le

/-- In the independent-view experiment a fresh regular candidate must also
hit the nine omitted bits. The threshold is exact for the average over histories. -/
theorem regularLifetime (s : ℕ) (key : Fin (2^23)) (leaves : Fin 18 → Fin 1024) :
    Game.probability (IndependentViews.hit 9 0
      (IndependentViews.disclosures key (List.ofFn leaves) s 0) (.result false)) ≤
      (1 : ℚ) / 2^160 ↔ s ≤ 2921618 := by
  rw [IndependentViews.regular_probability]
  exact lifetime (prob := fun n => Coverage.freshCoverage 23 n / 512)
    (fun _ _ h => div_le_div_of_nonneg_right (Coverage.freshCoverage_mono 23 h) (by norm_num))
    Coverage.regular_crossing s

/-- A custody (high-volume) candidate uses all 32 position bits. -/
theorem custodyLifetime (s : ℕ) (key : Fin (2^32)) (leaves : Fin 18 → Fin 1024) :
    Game.probability (IndependentViews.disclosures key (List.ofFn leaves) s 0) ≤
      (1 : ℚ) / 2^160 ↔ s ≤ 462276008 := by
  rw [IndependentViews.probability_eq_freshCoverage]
  exact lifetime (Coverage.freshCoverage_mono 32) Coverage.custody_crossing s

/-- Each signing view chooses uniformly among 23 live position bits. A fresh
uniform candidate must independently match the other nine bits as well. -/
theorem regularCoverage {s : Nat} (budget : s ≤ 2^21)
    (key : Fin (2^23)) (leaves : Fin 18 → Fin 1024) :
    Game.probability (IndependentViews.hit 9 0
      (IndependentViews.disclosures key (List.ofFn leaves) s 0) (.result false)) <
      (1 : ℚ) / 2^160 := by
  rw [IndependentViews.regular_probability]
  exact lt_of_le_of_lt (div_le_div_of_nonneg_right
    (Coverage.freshCoverage_mono 23 (budget.trans (by decide : 2^21 ≤ 2921618)))
    (by norm_num : (0:ℚ) ≤ 512)) Coverage.regular_crossing.1

/-- Custody uses all 32 bits for both signing views and fresh candidates. -/
theorem custodyCoverage {s : Nat} (budget : s ≤ 2^28)
    (key : Fin (2^32)) (leaves : Fin 18 → Fin 1024) :
    Game.probability (IndependentViews.disclosures key (List.ofFn leaves) s 0) <
      (1 : ℚ) / 2^160 := by
  rw [IndependentViews.probability_eq_freshCoverage]
  exact lt_of_le_of_lt (Coverage.freshCoverage_mono 32
    (budget.trans (by decide : 2^28 ≤ 462276008))) Coverage.custody_crossing.1

end Zpq
end
