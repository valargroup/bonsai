import BonsaiProof.StandardModel.Assembly
import BonsaiProof.StandardModel.WotsForgeBound
import BonsaiProof.StandardModel.UnrevealedBound
import BonsaiProof.StandardModel.WotsCTerm

/-!
# T6-B

Bonsai's standard-model theorem, for the scheme on the message with its context M'.

Source: Theorem T6 of `fv/sphincs-roadmap.typ` (the game sequence G0 to G4) and its section "Where
Bonsai bends the roadmap"; T8, T2 and L7 for the last two hops.

**T6-B** (`advantage_le`). For every hash family `H : Hashes Id`, every key mode and every
adversary `A`, the EU-CMA advantage of `A` against `H` (`BonsaiProof.StandardModel.advantage`, the
experiment of `BonsaiProof/StandardModel/Experiment.lean`) is at most `bound H mode A`: a sum of
advantages against the notions of `BonsaiSpec/Security/Notions.lean`, each for an explicit
adversary, plus the exhaustion term. No random oracle appears.
`BonsaiProof/StandardModel/GamesBound.lean` states it for the experiment of
`BonsaiSpec/Security/Games.lean`, whose adversary signs and forges pairs of a context and a
message.

| Hop | Term of `bound` | Adversary |
| --- | --- | --- |
| G−1 → G0 | A-PRF-K | `redK` |
| G0 → G1 | A-PRF-SEED | `redSeed` |
| G1 → G2 | A-PRF-MSG and A-PRF-SIB, one PRF advantage for SK.prf in its two roles | `redPrf` |
| G2 → G3 | A-ITSR | `redItsr` |
| G3 → G3.1 | A-TCR-H; A-PREU-H | `redTreeColl`; `redSibling` |
| G3.1 → G3.2 | A-TCR-T18 | `redRootsColl` |
| G3.2 → G3.3 | A-TCR-T53 | `redOtsKeyColl` |
| G3.3 → G3.4 | A-TCR-F at the FORS leaves | `redLeafColl` |
| G3.4 → G4 | T8, then T2: A-STCR-G, six times A-UD-F, A-TCR-F in the chains, A-PRE-F | the adversaries of `BonsaiProof/Generic/WotsC.lean` and `BonsaiProof/Generic/WotsGames.lean` for `redWots` |
| G4 | L7: A-FORS-SK as SM-DSPR plus three times SM-TCR of F | `BonsaiProof.Generic.OpenPreFromDspr.toDspr` and `BonsaiProof.Generic.OpenPreFromDspr.toTcr` of `redOpen` |
| — | the exhaustion term `exhaustion H mode` | none |

The exhaustion term is the probability, over a uniform public seed and uniform tables of secrets
and derived siblings, that some one-time key at a leaf of a built slice has no qualifying counter
for the node that it signs. It is not an advantage: for a hash family that is not a random
oracle it stays a term of the bound.

The term A-PREU-H is in the bound for both key modes; for a custody key its adversary asks no
target and the term is 0 (`preUAdvantage_sibling_custody`).

The targets of each adversary against a notion with targets are at most the count of Table 2 at
Bonsai's parameters (`BonsaiProof/StandardModel/CollisionTargetCounts.lean`,
`BonsaiProof/StandardModel/OpenPreTargetCounts.lean`,
`BonsaiProof/StandardModel/WotsTargetCounts.lean`).
-/

open OracleSpec OracleComp ENNReal

namespace BonsaiProof.StandardModel

open BonsaiSpec BonsaiSpec.Security BonsaiSpec.Scheme BonsaiSpec.Security.Notions
  BonsaiProof.StandardModel.Collection BonsaiProof.Generic.Wots BonsaiProof.Scheme

/-- **The bound of T6-B**: the advantages of the explicit adversaries against the notions, and
the exhaustion term. -/
noncomputable def bound (H : Hashes Id) (mode : Mode) (A : Adversary) : ℝ≥0∞ :=
  (prfK H).prfAdvantage (redK H mode A) +
    (prfSeed H).prfAdvantage (redSeed H mode A) + (prfPrf H).prfAdvantage (redPrf H mode A) +
    (itsrAdvantage H mode (redItsr H mode A) +
      (dsprAdvantage (collection H) (memberF H)
          (BonsaiProof.Generic.OpenPreFromDspr.toDspr (memberF H) (redOpen H mode A)) +
        3 * tcrAdvantage (collection H) (memberF H)
          (BonsaiProof.Generic.OpenPreFromDspr.toTcr (memberF H) (redOpen H mode A))) +
      tcrAdvantage (collection H) (memberH H) (redTreeColl H mode A) +
      preUAdvantage (collection H) (memberH H) (redSibling H mode A) +
      tcrAdvantage (collection H) (memberT H 18) (redRootsColl H mode A) +
      tcrAdvantage (collection H) (memberT H 53) (redOtsKeyColl H mode A) +
      tcrAdvantage (collection H) (memberF H) (redLeafColl H mode A) +
      (sTcrAdvantage (collection H) (memberG H) qualifies smallest
          ((wotsC H).stcrRed (redWots H mode A)) +
        ((∑ k ∈ Finset.range 6, udAdvantage (collection H) (memberF H)
            ((wots H).udRed k ((wotsC H).wotsRed (redWots H mode A)))) +
          (tcrAdvantage (collection H) (memberF H)
              ((wots H).tcrRed ((wotsC H).wotsRed (redWots H mode A))) +
            preAdvantage (collection H) (memberF H)
              ((wots H).preRed ((wotsC H).wotsRed (redWots H mode A)))))) +
      exhaustion H mode)

/-- **T6-B.** For every hash family, key mode and adversary, the EU-CMA advantage in the standard
model is at most the bound: three PRF advantages, the ITSR advantage, SM-DSPR and three times
SM-TCR of F for the FORS secrets, SM-TCR of H, SM-PRE with uniform targets of H, SM-TCR of T over
18 and over 53 nodes, SM-TCR of F at the FORS leaves, S-TCR(Prop) of the digit hash, six SM-UD
advantages, SM-TCR and SM-PRE of F in the chains, and the exhaustion term. -/
theorem advantage_le (H : Hashes Id) (mode : Mode) (A : Adversary) :
    advantage H mode A ≤ bound H mode A :=
  advantage_le_of H mode A (prEvent_unrevealed_le_dspr H mode A)
    ((prEvent_wotsForge_le H mode A).trans (wotsC_advantage_le H (redWots H mode A)))

end BonsaiProof.StandardModel
