import BonsaiProof.StandardModel.TableExperiment
import BonsaiProof.StandardModel.AdvantageBound
import BonsaiProof.StandardModel.ReductionQueries
import BonsaiProof.StandardModel.PrfQueries
import BonsaiProof.StandardModel.WotsTargetCounts
import BonsaiSpec.Security.Statements

/-!
# T6-B as a statement about the experiment of the specification

T6-B in the form of `BonsaiSpec.Security.Statements.StandardModel`.

Source: `fv/sphincs-roadmap.typ` (T6-B).

`standardModel mode` states T6-B for the experiment of `BonsaiSpec/Security/Games.lean` with every
hash query answered by a fixed hash family: for every hash family `H` and every adversary `A`,
`Statements.advantageAt H mode A ≤ bound H mode (toStandard A)`. The adversary `toStandard A` of
`BonsaiProof/StandardModel/TableExperiment.lean` is `A` against the scheme on messages with their
contexts, with its signing queries translated. The bound and its adversaries are those of
`BonsaiProof/StandardModel/AdvantageBound.lean`. The proof is `advantage_le` of that file and the
agreement of the two experiments (`TableExperiment.advantage_eq_advantageAt`).

`isQueryBoundP_redItsr`: for an adversary with at most `q_s` signing queries with a context of at
most 255 bytes (`BonsaiSpec.Security.Games.Adversary.QueryBound`), the ITSR adversary of the
bound asks at most `q_s` ITSR queries. `isQueryBoundP_redPrf`: for such an adversary, the PRF
adversary for SK.prf asks at most `q_s` function queries for a custody key and `2^32 q_s` for a
regular key outside the inputs of the derived siblings. A signing query with a longer context is
refused by the signer; it is not counted in `q_s`, and it reaches no reduction.

This file imports the oracle declaration, through `BonsaiSpec/Security/Statements.lean`, because
the statement is about `Games.experiment`. The theorem uses no random oracle.
-/

open OracleSpec OracleComp ENNReal

namespace BonsaiProof.StandardModel.GamesBound

open BonsaiSpec.Scheme BonsaiSpec.Security BonsaiSpec.Security.Games TableExperiment

/-- **T6-B.** For every hash family and every adversary, the EU-CMA advantage against the hash
family is at most the bound of `BonsaiProof/StandardModel/AdvantageBound.lean`: the advantages of
explicit adversaries against the notions of `BonsaiSpec/Security/Notions.lean`, and the
exhaustion term. -/
theorem standardModel (mode : Mode) :
    Statements.StandardModel mode fun H A => bound H mode (toStandard A) := by
  intro H A
  show Statements.advantageAt H mode A ≤ bound H mode (toStandard A)
  calc Statements.advantageAt H mode A
      = StandardModel.advantage H mode (toStandard A) := (advantage_eq_advantageAt H mode A).symm
    _ ≤ bound H mode (toStandard A) := advantage_le H mode (toStandard A)

/-- **The ITSR adversary of T6-B asks at most `q_s` ITSR queries** for an adversary of the
experiment of `BonsaiSpec/Security/Games.lean` with at most `q_s` signing queries with a context
of at most 255 bytes. -/
theorem isQueryBoundP_redItsr {q qs : ℕ} (H : Hashes Id) (mode : Mode) (A : Games.Adversary)
    (hA : A.QueryBound q qs) :
    IsQueryBoundP (redItsr H mode (toStandard A)) IsFun qs :=
  StandardModel.isQueryBoundP_redItsr H mode _ qs (isQueryBoundP_toStandard A hA)

/-- **The PRF adversary for SK.prf asks at most `q_s · randomizerQueries mode` function queries
outside the inputs of the derived siblings** for an adversary of the experiment of
`BonsaiSpec/Security/Games.lean` with at most `q_s` signing queries with a context of at most 255
bytes. -/
theorem isQueryBoundP_redPrf {q qs : ℕ} (H : Hashes Id) (mode : Mode) (A : Games.Adversary)
    (hA : A.QueryBound q qs) :
    IsQueryBoundP (redPrf H mode (toStandard A))
      (fun t => ¬ Queries.AnySibIn mode t) (qs * Queries.randomizerQueries mode) :=
  Queries.isQueryBoundP_redPrf H mode _ qs (isQueryBoundP_toStandard A hA)

end BonsaiProof.StandardModel.GamesBound
