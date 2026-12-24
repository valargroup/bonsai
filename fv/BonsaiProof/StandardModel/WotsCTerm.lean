import BonsaiProof.Generic.WotsTwBound
import BonsaiProof.Generic.WotsCBound
import BonsaiProof.StandardModel.Collection

/-!
# The WOTS+C term of T6

Source: lemma L8 and Theorem T2 of `fv/sphincs-roadmap.typ`; the rows A-STCR-G, A-UD-F, A-TCR-F and
A-PRE-F of `BonsaiSpec/Security/Notions.lean`.

L8 and T2 at Bonsai, for every hash family `H : Hashes Id`: the advantage against the one-time
keys of Bonsai, as `d` instances of WOTS+C under one public seed (the game of D2,
`BonsaiProof.Generic.Wots.WotsC.game` at `BonsaiProof.StandardModel.Collection.wotsC H`), is at most

  A-STCR-G + 6 · A-UD-F + A-TCR-F + A-PRE-F

for explicit adversaries: one S-TCR(Prop) adversary against the digit hash with the predicate
`qualifies` and the smallest-counter search, the six SM-UD adversaries of the hybrids
(`w − 2 = 6` for `w = 8`), one SM-TCR adversary and one SM-PRE adversary against F, all as
members of the collection of `BonsaiSpec/Security/Notions.lean`.

This is the bound of the hop G3.4 → G4 of T6 once the forgery is reduced to a forgery of this
game. The statement is in the standard model: `H` is an arbitrary function.
-/

open OracleSpec OracleComp ENNReal

namespace BonsaiProof.StandardModel.Collection

open BonsaiSpec.Scheme BonsaiSpec.Security.Notions BonsaiProof.Generic.Wots BonsaiProof.Scheme

/-- **L8 and T2 at Bonsai.** The advantage against `d` instances of Bonsai's WOTS+C is at most
the S-TCR(Prop) advantage against the digit hash, six SM-UD advantages, the SM-TCR advantage and
the SM-PRE advantage against F, for the adversaries of `BonsaiProof/Generic/WotsC.lean` and
`BonsaiProof/Generic/WotsGames.lean`. -/
theorem wotsC_advantage_le (H : Hashes Id) (adv : (wotsC H).Adversary) :
    (wotsC H).advantage adv ≤
      sTcrAdvantage (collection H) (memberG H) qualifies smallest ((wotsC H).stcrRed adv) +
        ((∑ k ∈ Finset.range 6, udAdvantage (collection H) (memberF H)
            ((wots H).udRed k ((wotsC H).wotsRed adv))) +
          (tcrAdvantage (collection H) (memberF H) ((wots H).tcrRed ((wotsC H).wotsRed adv)) +
            preAdvantage (collection H) (memberF H)
              ((wots H).preRed ((wotsC H).wotsRed adv)))) := by
  have hsearch : (wotsC H).search = smallest := funext (search_wotsC H)
  have h8 := (wotsC H).advantage_le (wots_lawful H) (wotsC_lawful H) adv
  have h2 := (wots H).advantage_le (wots_lawful H) ((wotsC H).wotsRed adv)
  rw [hsearch] at h8
  exact h8.trans (add_le_add_right h2 _)

end BonsaiProof.StandardModel.Collection
