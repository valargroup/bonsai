import BonsaiProof.Generic.WotsHybrids
import BonsaiProof.Generic.WotsLastHybrid

/-!
# d WOTS-TW instances (T2)

The advantage against `d` instances of WOTS-TW is at most SM-UD, SM-TCR and SM-PRE advantages.

Source: Theorem T2 of `fv/sphincs-roadmap.typ` (the notes).

Theorem T2 of the notes ([HK22] Theorem 2) in the form of [BDGHMS23] Security Theorem 1: `d`
instances of WOTS-TW with uniform secrets, under one public parameter and for an abstract
encoding with the property of L1, are unforgeable under non-adaptive chosen-message attack (D2).
For every adversary,

  advantage ≤ Σ_{k < w − 2} Adv^sm-ud(udRed k) + Adv^sm-tcr(tcrRed) + Adv^sm-pre(preRed),

where `w − 2 = steps − 1` and the three notions are those of the chain function F as a member of
the collection (`BonsaiSpec/Security/Notions.lean`). The adversaries are explicit
(`BonsaiProof/Generic/WotsGames.lean`). The bound has no factor in the number of instances and no
PRF term: the secrets are uniform, and the PRF hop is made once in the game sequence of T6.

- `BonsaiProof/Generic/WotsHybrids.lean` proves the hybrid argument (`game_zero_le`): hybrid `k`
  plants a uniform value at step `min k (b − 1)` of a chain with digit `b`, and the SM-UD
  adversary of hybrid `k` runs hybrid `k` in the real world and hybrid `k + 1` in the ideal world.
- `BonsaiProof/Generic/WotsLastHybrid.lean` bounds the last hybrid (`game_last_le`) by the
  extraction of `BonsaiProof/Generic/WotsTw.lean`.

T1, one instance, is the case of an adversary with one signing query.
-/

open OracleSpec OracleComp ENNReal

namespace BonsaiProof.Generic.Wots

open BonsaiSpec.Security.Notions

variable {P T Q A I D X : Type} (S : WotsTw P T Q A I D X)
  [SampleableType P] [SampleableType X] [Inhabited X] [DecidableEq I] [DecidableEq T]
  [DecidableEq D] [DecidableEq X] [DecidableEq A]

/-- **T2.** The advantage against `d` instances of WOTS-TW with uniform secrets is at most the
SM-UD advantages of the `steps − 1` hybrid adversaries, the SM-TCR advantage and the SM-PRE
advantage, all for the chain function as a member of the collection. -/
theorem WotsTw.advantage_le (hS : S.Lawful) (adv : S.Adversary) :
    S.advantage adv ≤
      (∑ k ∈ Finset.range (S.steps - 1), udAdvantage S.coll S.F (S.udRed k adv)) +
        (tcrAdvantage S.coll S.F (S.tcrRed adv) + preAdvantage S.coll S.F (S.preRed adv)) :=
  (game_zero_le S hS adv).trans (add_le_add_right (game_last_le S hS adv) _)

end BonsaiProof.Generic.Wots
