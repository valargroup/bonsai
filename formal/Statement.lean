module

public import Zpq.IndependentViews

@[expose] public section

namespace Zpq

/-- In the independent-view model, after 2^26 signatures, one fresh candidate
passes grinding and uses only exposed FORS secrets with probability below 2^-135.
This theorem concerns the FORS component. -/
theorem freshCoverage_at_design_budget {s : Nat} (budget : s ≤ 2^26) :
    Coverage.freshCoverage s < (1 : ℚ) / 2^135 := by
  apply lt_of_le_of_lt (Coverage.freshCoverage_le _)
  apply lt_of_le_of_lt (Coverage.bound_mono budget)
  decide +kernel

/-- The same design-budget result stated for an experiment drawing individual
uniform indices and leaf choices. It holds for every fixed candidate key and leaf vector. -/
theorem independentDraws_at_design_budget {s : Nat} (budget : s ≤ 2^26)
    (key : Fin (2^29)) (leaves : Fin 16 → Fin 512) :
    Game.probability (IndependentViews.hit 8 0
      (IndependentViews.disclosures key (List.ofFn leaves) s 0) (.result false)) <
      (1 : ℚ) / 2^135 := by
  rw [IndependentViews.probability_eq_freshCoverage]
  exact freshCoverage_at_design_budget budget

end Zpq

end
