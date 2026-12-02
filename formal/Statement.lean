module

public import Zpq.Coverage

@[expose] public section

namespace Zpq

/-- In the independent-view model, after 2^26 signatures, one fresh candidate
passes grinding and uses only exposed FORS secrets with probability below 2^-135.
This theorem concerns the FORS component. -/
theorem freshCoverage_at_design_budget :
    Coverage.freshCoverage (2^26) < (1 : ℚ) / 2^135 := by
  apply lt_of_le_of_lt (Coverage.freshCoverage_le _)
  decide +kernel

end Zpq

end
