import BonsaiProof.Generic.OpenPreFromDspr

/-!
# PRE from SPR and DSPR (L6)

SM-PRE of a tweakable hash from SM-DSPR and SM-TCR.

Source: lemma L6 of `fv/sphincs-roadmap.typ`, for a tweakable hash: for every SM-PRE adversary
`adv`,
`preAdvantage C m adv ≤ dsprAdvantage C m (OpenPreFromDspr.toDspr m (ofPre adv)) +
3 * tcrAdvantage C m (OpenPreFromDspr.toTcr m (ofPre adv))` (`preAdvantage_le`).

SM-PRE is T-openPRE without opening queries: `ofPre adv` is the T-openPRE adversary with the
stages of `adv`, T-openPRE of `ofPre adv` is SM-PRE of `adv` (`openPre_ofPre`), and the bound is
L7 (`openPreAdvantage_le` in `BonsaiProof/Generic/OpenPreFromDspr.lean`) for `ofPre adv`. The
notions are those of `BonsaiSpec/Security/Notions.lean`.
-/

open OracleSpec OracleComp ENNReal

namespace BonsaiProof.Generic.PreFromDspr

open BonsaiSpec.Security.Notions

variable {P T Q A X Y : Type}

/-- An SM-PRE adversary as a T-openPRE adversary that opens nothing. -/
def ofPre (adv : PreAdversary P Q A X Y) : OpenPreAdversary P Q A X Y where
  State := adv.State
  choose := adv.choose
  forge targets st p := liftM (adv.forge targets st p)

/-- A computation without opening queries leaves the opened indices unchanged. -/
theorem run_liftM {α : Type} (targets : List (A × X × Y)) (oa : ProbComp α) (s : List ℕ) :
    (simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (List ℕ) ProbComp) +
      openOracle targets) (liftM oa)).run s = (fun x => (x, s)) <$> oa := by
  simp [QueryImpl.simulateQ_add_liftM_left]

/-- T-openPRE of an adversary that opens nothing is SM-PRE. -/
theorem openPre_ofPre [SampleableType P] [SampleableType X] [DecidableEq T] [DecidableEq Y]
    (C : Collection P T Q Y) (m : Member P T A X Y) (adv : PreAdversary P Q A X Y) :
    openPre C m (ofPre adv) = smPre C m adv := by
  simp only [openPre, smPre, ofPre, run_liftM, bind_map_left, List.not_mem_nil,
    not_false_eq_true, true_and]

/-- **L6.** SM-PRE from SM-DSPR and SM-TCR. -/
theorem preAdvantage_le [SampleableType P] [SampleableType X] [DecidableEq T] [DecidableEq X]
    [DecidableEq Y] (C : Collection P T Q Y) (m : Member P T A X Y)
    (adv : PreAdversary P Q A X Y) :
    preAdvantage C m adv ≤ dsprAdvantage C m (OpenPreFromDspr.toDspr m (ofPre adv)) +
      3 * tcrAdvantage C m (OpenPreFromDspr.toTcr m (ofPre adv)) := by
  rw [preAdvantage, ← openPre_ofPre]
  exact OpenPreFromDspr.openPreAdvantage_le C m (ofPre adv)

end BonsaiProof.Generic.PreFromDspr
