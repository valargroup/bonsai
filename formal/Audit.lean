import Statement
import Zpq.Paths
import Zpq.FixedSum
import Zpq.SignerGrinding

open Lean in
run_cmd do
  let approved := [``propext, ``Classical.choice, ``Quot.sound]
  for decl in [``Zpq.Game.digest_history, ``Zpq.Game.fresh_passing, ``Zpq.Game.first_randomizer_bound,
      ``Zpq.encodingHits_at_design_budget, ``Zpq.Game.encodingHitReduction,
      ``Zpq.merkle_binding, ``Zpq.chain_binding, ``Zpq.independentDraws_at_design_budget, ``Zpq.freshCoverage_at_design_budget, ``Zpq.Coverage.freshCoverage_le,
      ``Zpq.digits_antichain, ``Zpq.firstAccepted_some, ``Zpq.firstAccepted_none,
      ``Zpq.iidFirstMass_exact, ``Zpq.Game.StronglyUnforgeable] do
    let extra := (← collectAxioms decl).filter (!approved.contains ·)
    unless extra.isEmpty do throwError "{decl} depends on unapproved axioms {extra}"
