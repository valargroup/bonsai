module

public import Zpq.IndependentViews
public import Zpq.WotsTargets

@[expose] public section
namespace Zpq

/-- Each signing view chooses uniformly among 23 live position bits. A fresh
uniform candidate must independently match the other nine bits as well. -/
theorem regularCoverage {s : Nat} (budget : s ≤ 2^21)
    (key : Fin (2^23)) (leaves : Fin 18 → Fin 1024) :
    Game.probability (IndependentViews.hit 9 0
      (IndependentViews.disclosures key (List.ofFn leaves) s 0) (.result false)) <
      (1 : ℚ) / 2^160 := by
  rw [IndependentViews.regular_probability]
  have h := (Coverage.freshCoverage_le 23 s).trans (Coverage.bound_mono 23 budget)
  apply lt_of_le_of_lt (div_le_div_of_nonneg_right h (by norm_num : (0:ℚ) ≤ 512))
  decide +kernel

/-- Custody uses all 32 bits for both signing views and fresh candidates. -/
theorem custodyCoverage {s : Nat} (budget : s ≤ 2^28)
    (key : Fin (2^32)) (leaves : Fin 18 → Fin 1024) :
    Game.probability (IndependentViews.disclosures key (List.ofFn leaves) s 0) <
      (1 : ℚ) / 2^160 := by
  rw [IndependentViews.probability_eq_freshCoverage]
  apply lt_of_le_of_lt ((Coverage.freshCoverage_le 32 s).trans (Coverage.bound_mono 32 budget))
  decide +kernel

end Zpq
end
