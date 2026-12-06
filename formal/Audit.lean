import Statement
import Zpq.Paths
import Zpq.FixedSum
import Zpq.SignerGrinding

open Lean in
run_cmd do
  let approved := [``propext, ``Classical.choice, ``Quot.sound]
  let coupling := [``Zpq.Game.ByteTrace.real_session, ``Zpq.Game.ByteTrace.original,
      ``Zpq.Game.ByteTrace.keyedInjective, ``Zpq.Game.ByteTrace.distinctKeys,
      ``Zpq.Game.ByteTrace.roleDistinct, ``Zpq.Game.ByteTrace.digestTreeDistinct,
      ``Zpq.Game.ByteTrace.fLayout, ``Zpq.Game.ByteTrace.publicSplit,
      ``Zpq.Game.ByteTrace.hiddenDummy, ``Zpq.Game.ByteTrace.promoted,
      ``Zpq.Game.ByteTrace.secretWitness, ``Zpq.Game.ByteTrace.hiddenWitness,
      ``Zpq.Game.ByteTrace.resampleProbe, ``Zpq.Game.ByteTrace.chargesOfProbes,
      ``Zpq.Game.ByteTrace.twoHops, ``Zpq.Game.ByteTrace.keyBound, ``Zpq.Game.ByteTrace.hiddenBound]
  let selection := [``Zpq.Game.Selection.exchangeable, ``Zpq.Game.Selection.adaptive,
      ``Zpq.Game.Selection.Reserve.traceFresh, ``Zpq.Game.Selection.Reserve.policyLaw,
      ``Zpq.Game.Selection.Reserve.sibling_unchanged, ``Zpq.Game.Selection.Reserve.rename_exact,
      ``Zpq.Game.Selection.Reserve.internal_exact, ``Zpq.Game.Selection.Reserve.noTree,
      ``Zpq.Game.Selection.Reserve.noFallback, ``Zpq.Game.Selection.Reserve.outcomeLaw,
      ``Zpq.Game.Selection.Reserve.coupled_run, ``Zpq.Game.Selection.Reserve.readSession,
      ``Zpq.Game.Selection.Reserve.other_independent, ``Zpq.Game.Selection.Reserve.sampleWidths,
      ``Zpq.Game.Selection.Reserve.private_trial, ``Zpq.Game.Selection.Reserve.keyed_prefix,
      ``Zpq.Game.Selection.Reserve.Steps.replay, ``Zpq.Game.Selection.Reserve.Linked.raw,
      ``Zpq.Game.Selection.Reserve.followsOfHonest,
      ``Zpq.Game.Selection.Reserve.reachedKey, ``Zpq.Game.Selection.Reserve.SafeAt.excludes,
      ``Zpq.Game.Selection.Reserve.setupLinked, ``Zpq.Game.Selection.Reserve.followsOfSigner,
      ``Zpq.Game.Selection.Reserve.followsWithoutSigning, ``Zpq.Game.Selection.Reserve.sessionSize,
      ``Zpq.Game.Selection.Reserve.setupSeparate, ``Zpq.Game.Selection.Reserve.digestRows,
      ``Zpq.Game.Selection.Reserve.counterReply, ``Zpq.Game.Selection.Reserve.findAgreement,
      ``Zpq.Game.Selection.Reserve.signAgreement, ``Zpq.Game.Selection.Reserve.replayWalk,
      ``Zpq.Game.Selection.Reserve.Signed.promotes, ``Zpq.Game.Selection.Reserve.byteFollows,
      ``Zpq.Game.Selection.Reserve.byteReplayBound, ``Zpq.Game.Selection.Reserve.byteReduction,
      ``Zpq.Game.Selection.Reserve.refresh, ``Zpq.Game.Selection.Reserve.firstVisit,
      ``Zpq.Game.Selection.Reserve.Plan.bound, ``Zpq.Game.Selection.Reserve.visitBudget,
      ``Zpq.Game.Selection.Reserve.masked_source, ``Zpq.Game.Selection.Reserve.hiddenReply,
      ``Zpq.Game.Selection.Reserve.noHitClean, ``Zpq.Game.Selection.Reserve.byteExceptions,
      ``Zpq.Game.Selection.Reserve.selectedReduction,
      ``Zpq.Game.Selection.Coupling.ofReportMass, ``Zpq.Game.Selection.matchLayouts,
      ``Zpq.Game.Selection.bytes_uniform, ``Zpq.Game.Selection.keyed_uniform,
      ``Zpq.Game.Selection.Reserve.traceLaw, ``Zpq.Game.Selection.Wide.bound,
      ``Zpq.Game.Selection.Wide.historyBad, ``Zpq.Game.Selection.Wide.strategyBound,
      ``Zpq.Game.Selection.DigestRows.boundReply, ``Zpq.Game.Selection.Source.publicReplay,
      ``Zpq.Game.Selection.Source.visibleHistory, ``Zpq.Game.Selection.Coupling.OracleLaw.follows,
      ``Zpq.Game.Selection.Coupling.OracleLaw.exceptions, ``Zpq.Game.Selection.Coupling.OracleLaw.reduction,
      ``Zpq.Game.Selection.read_exact, ``Zpq.Game.Selection.read_sound,
      ``Zpq.Game.Selection.rename_search, ``Zpq.Game.Selection.rename_find,
      ``Zpq.Game.Selection.returned_prefix,
      ``Zpq.Game.Selection.selectedBound, ``Zpq.Game.Selection.Coupling.selectionBound,
      ``Zpq.Game.Selection.Layout.uniform, ``Zpq.Game.Selection.Coupling.exactLaw,
      ``Zpq.Game.Selection.visible_sets, ``Zpq.Game.Selection.Coupling.follows_agrees,
      ``Zpq.Game.Selection.Coupling.uniqueBinding, ``Zpq.Game.Selection.Coupling.bindingKnown,
      ``Zpq.Game.Selection.Coupling.replayBound, ``Zpq.Game.Selection.Coupling.removeReplay]
  for decl in selection ++ coupling ++ [``Zpq.PrivateProbe.hiddenGuess, ``Zpq.PrivateProbe.encodingMatch,
      ``Zpq.Game.innerUnique, ``Zpq.Game.discardRejected, ``Zpq.Game.rejectionLaw,
      ``Zpq.Game.firstInterference, ``Zpq.Game.probeBound,
      ``Zpq.Game.paddedUnion, ``Zpq.regularBound, ``Zpq.custodyBound, ``Zpq.commonBound,
      ``Zpq.stronglyUnforgeableOfSimulation,
      ``Zpq.Game.digest_history, ``Zpq.Game.fresh_passing, ``Zpq.Game.first_randomizer_bound,
      ``Zpq.Game.encodingHitReduction,
      ``Zpq.regularLifetime, ``Zpq.custodyLifetime, ``Zpq.Coverage.freshCoverage_eq_sum,
      ``Zpq.merkle_binding, ``Zpq.chain_binding, ``Zpq.regularCoverage, ``Zpq.custodyCoverage, ``Zpq.Coverage.freshCoverage_le,
      ``Zpq.digits_antichain, ``Zpq.firstAccepted_some, ``Zpq.firstAccepted_none,
      ``Zpq.iidFirstMass_exact, ``Zpq.Game.StronglyUnforgeable] do
    let extra := (← collectAxioms decl).filter (!approved.contains ·)
    unless extra.isEmpty do throwError "{decl} depends on unapproved axioms {extra}"

-- Check the two-decimal exponents in the security notes without floating point.
-- Multiplying the rounding boundaries (±0.005) by 200 leaves integer powers.
example : 2^4295 < (2921618 : ℕ)^200 ∧ (2921618 : ℕ)^200 < 2^4297 := by decide +kernel
example : 2^5755 < (462276008 : ℕ)^200 ∧ (462276008 : ℕ)^200 < 2^5757 := by decide +kernel
