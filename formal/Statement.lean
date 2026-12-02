module

public import Zpq.IndependentViews
public import Zpq.WotsTargets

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

/-- At the design lifetime, excluding fresh adversary SHA replies that match a
previously recorded WOTS encoding costs at most q/2^132. The first term on the
right is the remaining strong-forgery probability in the actual byte game. -/
theorem encodingHits_at_design_budget {s q : Nat} (budget : s ≤ 2^26)
    (a : Bytes → Game.Strategy s q) :
    Game.probability (Game.experiment a) ≤
      Game.probability (Game.withoutEncodingHits s a) + (q : ℚ) / 2^132 := by
  apply (Game.encodingHitReduction a).trans
  apply add_le_add (le_refl _)
  have hs : (s : ℚ) ≤ 2^26 := by exact_mod_cast budget
  calc (q : ℚ) * (4*s) / 2^160 ≤ (q : ℚ) * (4*2^26) / 2^160 := by gcongr
       _ = _ := by ring

end Zpq

end
