import BonsaiSpec.Security.Statements
import BonsaiSpec.Security.Compression
import BonsaiProof.Theorems
import BonsaiProof.Generic.WotsTwBound
import BonsaiProof.Generic.WotsCBound
import BonsaiProof.Generic.PreFromDspr
import BonsaiProof.Numerics.WotsCAcceptance
import BonsaiProof.Numerics.ForsCoverage
import BonsaiProof.Scheme.WotsCAntichain
import BonsaiProof.Scheme.Classify
import BonsaiProof.Scheme.Leakage
import BonsaiProof.StandardModel.GamesBound
import BonsaiProof.StandardModel.CollisionTargetCounts
import BonsaiProof.StandardModel.OpenPreTargetCounts
import BonsaiProof.ROM.DirectAssembly
import BonsaiProof.ROM.SharedAssembly
import BonsaiProof.ROM.SharedPrfAssembly
import BonsaiProof.ROM.LeakageCount
import BonsaiProof.Compression.Release

/-!
# Audit

The internal audit of the development. The release theorems are declared in
`BonsaiProof/Theorems.lean`, each at its full type; this file checks them and declares no theorem.
It defines the release gate, the command `#release`, which checks a release theorem against the
release statements of `BonsaiSpec/Security/Statements.lean` and
`BonsaiSpec/Security/Compression.lean` and against the allowed axioms.

- `#release thm` reads the declared type `Statement` of `thm` and fails unless all of the
  following hold:
  - (a) `thm` is a theorem, and `Statement` is a proposition whose head is one of the release
    statements (`releaseStatements`: `Completeness`, `CustodyBound` and `RegularBound` of the
    module `BonsaiSpec.Security.Statements`, and `CustodyBoundC` and `RegularBoundC` of the module
    `BonsaiSpec.Security.Compression`, each declared in its module), applied to closed arguments
    (no free variables, metavariables or `sorryAx`). The other definitions of the two modules are
    parts of these and are not accepted: `Bound` and `BoundC` without `LowerOrder` hold for every
    scheme with `η = 1`, and with an infinite constant. A reviewer reads `Statement` in
    `BonsaiProof/Theorems.lean`, and the info line of `#release` prints it again;
  - (b) `thm` has no hypotheses of its own: it has no universe parameters and its declared type
    is not a `∀` or an implication. The premises of a release statement, the signing budget
    and the adversary's resources, are inside the `BonsaiSpec.Security.Statements` definition,
    and `BonsaiSpec/Security/Assumptions.lean` lists everything that a release statement assumes;
  - (c) every axiom that `thm` depends on (`Lean.collectAxioms`) is `propext`,
    `Classical.choice` or `Quot.sound`. This excludes `sorryAx`, every `axiom` of the project,
    and the auxiliary axioms that `native_decide` adds in Lean v4.36
    (`<decl>._native.native_decide.ax_…`, which replace the earlier `Lean.ofReduceBool`).

  On success it logs one info line `release: thm : Statement — axioms: …`. On failure it reports
  every failed check in one error, which fails the build.
- The `#release` lines follow the machinery in this file, one for each release theorem of
  `BonsaiProof/Theorems.lean`: `completeness` (both key modes), and the security theorems of the
  two key modes in the classical random-oracle model. These are `custody_release` and
  `regular_release` (the direct finish), `custody_release_shared` and `regular_release_shared`
  (the shared-budget finish), and `custody_release_shared_prf` and `regular_release_shared_prf`
  (the shared-budget finish with the query keyed by SK.prf). The three finishes bound the events
  of one winning run in different ways and prove the same statements at different constants.
  `custody_releaseC` and `regular_releaseC` are the security theorems in the compression model.
  The release theorems are declared in the namespace `BonsaiProof`, which this file opens.
- The sections on the generic results, the numerics and the lemmas about the specification
  print the axioms of the main results with `#print axioms`. They are not release statements,
  and the lines are not checks: they put the axioms of each result in the build log.
- Two sections print the axioms of the standard-model theorem T6-B for the two key modes
  (`t6b_custody`, `t6b_regular` of `BonsaiProof/Theorems.lean`) and those of the counts of its
  adversaries. T6-B is not a release statement: it is an inequality between advantages, not a
  security level, so it has no `#release` line.
- A section prints the axioms of the bounds of the random-oracle model that the security
  theorems add up, and the last section those of the main results of the compression model.
-/

namespace Audit

open Lean Elab Command Meta

/-- The axioms that a release theorem may depend on. -/
def allowedAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- The release statements, each with the module that declares it: the definitions of
`BonsaiSpec.Security.Statements` and `BonsaiSpec.Security.Compression` that a release theorem may
state. `Bound`, `LowerOrder`, `SecurityLevel`, `Complete`, `BoundC` and `SecurityLevelC` are their
parts. -/
def releaseStatements : List (Name × Name) :=
  [(``BonsaiSpec.Security.Statements.Completeness, `BonsaiSpec.Security.Statements),
    (``BonsaiSpec.Security.Statements.CustodyBound, `BonsaiSpec.Security.Statements),
    (``BonsaiSpec.Security.Statements.RegularBound, `BonsaiSpec.Security.Statements),
    (``BonsaiSpec.Security.Compression.CustodyBoundC, `BonsaiSpec.Security.Compression),
    (``BonsaiSpec.Security.Compression.RegularBoundC, `BonsaiSpec.Security.Compression)]

/-- The module in which `c` is declared, if it is imported. -/
def moduleOf? (env : Environment) (c : Name) : Option Name := do
  let idx ← env.getModuleIdxFor? c
  env.header.moduleNames[idx.toNat]?

/-- A comma-separated list of names. -/
def names (ns : Array Name) : String := ", ".intercalate (ns.toList.map toString)

/-- `#release thm` checks that `thm` is a theorem whose declared type is a release statement of
`BonsaiSpec.Security.Statements` or `BonsaiSpec.Security.Compression` applied to closed
arguments, with no hypotheses of its own, and that `thm` depends only on the axioms `propext`,
`Classical.choice` and `Quot.sound`. It fails unless all checks pass. -/
syntax (name := release) "#release " ident : command

@[command_elab release]
def elabRelease : CommandElab := fun stx => do
  let thmStx : Ident := ⟨stx[1]⟩
  liftTermElabM do
    let thm ← realizeGlobalConstNoOverloadWithInfo thmStx
    let env ← getEnv
    let some info := env.find? thm | throwError "unknown constant {thm}"
    let mut errors : Array MessageData := #[]
    -- The theorem.
    unless info matches .thmInfo _ do
      errors := errors.push m!"(a) {.ofConstName thm} is not a theorem"
    unless info.levelParams.isEmpty do
      errors := errors.push m!"(b) {.ofConstName thm} has universe parameters {info.levelParams}"
    -- The statement: the declared type of the theorem.
    let stmt := info.type.consumeMData
    if stmt.isForall then
      errors := errors.push m!"(b) {.ofConstName thm} has hypotheses of its own: its type is {stmt}"
    else
      match stmt.getAppFn.constName? with
      | none =>
        errors := errors.push m!"(a) the statement {stmt} is not an application of a constant"
      | some head =>
        match releaseStatements.lookup head with
        | none =>
          errors := errors.push
            m!"(a) the head {.ofConstName head} of the statement is not one of the release statements {names (releaseStatements.map (·.1)).toArray}"
        | some mod =>
          unless moduleOf? env head == some mod do
            errors := errors.push
              m!"(a) the head {.ofConstName head} of the statement is not declared in {mod}"
    if stmt.hasFVar || stmt.hasMVar || stmt.hasSorry then
      errors := errors.push
        m!"(a) the arguments of the statement {stmt} are not closed (free variables, metavariables or sorryAx)"
    if info.levelParams.isEmpty then
      unless ← isProp stmt do
        errors := errors.push m!"(a) the statement {stmt} is not a proposition"
    -- The axioms.
    let axioms ← collectAxioms thm
    let bad := axioms.filter (!allowedAxioms.contains ·)
    unless bad.isEmpty do
      errors := errors.push m!"(c) {.ofConstName thm} depends on axioms outside {names allowedAxioms.toArray}: {names bad}"
    unless errors.isEmpty do
      throwError (m!"release check failed for {.ofConstName thm}:" ++
        MessageData.joinSep (errors.toList.map (m!"\n- " ++ ·)) "")
    logInfo m!"release: {.ofConstName thm} : {stmt} — axioms: {names axioms}"

open BonsaiProof

/-! ## Completeness -/

#release completeness

/-! ## Security

The security theorems of the two key modes in the classical random-oracle model: `custody_release`
and `regular_release` (the direct finish), `custody_release_shared` and `regular_release_shared`
(the shared-budget finish), and `custody_release_shared_prf` and `regular_release_shared_prf` (the
shared-budget finish with the query keyed by SK.prf). `BonsaiProof/Theorems.lean` states them and
says how each is proven. -/

#release custody_release
#release regular_release
#release custody_release_shared
#release regular_release_shared
#release custody_release_shared_prf
#release regular_release_shared_prf

/-! ## Security in the compression model

The security theorems of the two key modes in the model of
`BonsaiSpec/Security/Compression.lean`: `custody_releaseC` and `regular_releaseC`. -/

#release custody_releaseC
#release regular_releaseC

/-! ## Generic results and numerics (not release statements)

The results of `BonsaiProof/Generic/` that bound an advantage hold for an arbitrary collection of
tweakable hash functions: T2 for `d` instances of WOTS-TW, T8 for WOTS+C, and L7 and L6. Each is
an inequality between advantages against the notions of `BonsaiSpec/Security/Notions.lean`, for
explicit adversaries, with no random oracle. The numerics of `BonsaiProof/Numerics/` are exact
values at Bonsai's parameters: the acceptance probability of the WOTS+C counter search and the
expected number of trials (NUM1), and the average FORS coverage at the signing budgets of custody
and regular keys (NUM2). T2, T8, L7 and L6 are items of `fv/sphincs-roadmap.typ`; the files of
`BonsaiProof/Numerics/` define NUM1 and NUM2. -/

#print axioms BonsaiProof.Generic.Wots.WotsTw.advantage_le
#print axioms BonsaiProof.Generic.Wots.WotsC.advantage_le
#print axioms BonsaiProof.Generic.OpenPreFromDspr.openPreAdvantage_le
#print axioms BonsaiProof.Generic.PreFromDspr.preAdvantage_le
#print axioms BonsaiProof.Numerics.WotsCAcceptance.acceptProb_bonsai
#print axioms BonsaiProof.Numerics.WotsCAcceptance.trials_bonsai
#print axioms BonsaiProof.Numerics.ForsCoverage.avgCoveredFraction_custody_le
#print axioms BonsaiProof.Numerics.ForsCoverage.avgCoveredFraction_regular_le

/-! ## Lemmas about the specification (not release statements)

The lemmas of `BonsaiProof/Scheme/` hold for an arbitrary hash family `H : Hashes Id`, with no
oracle and no probability. The lines below print the axioms of the main ones: the address
encoding is injective (ENC1) and distinct calls evaluate distinct points (ENC2); the digit
vectors of qualifying digit hashes form an antichain (L1 for WOTS+C), and their number is the
size of the slice of NUM1; a signature that verifies under a key of `keyGen` shows one of the
events of extraction; two honest calls of F, H or T with one role and one address are one call,
and every evaluation of `sign` is a call of the key (R5); the trace of `sign` is a function of
public data and of the number of rejected randomizer candidates (LEAK). The labels are defined
in the files that prove the results. -/

#print axioms BonsaiProof.Scheme.Encodings.address_encode_injective
#print axioms BonsaiProof.Scheme.Encodings.point_injective
#print axioms BonsaiProof.Scheme.WotsCAntichain.l1Property
#print axioms BonsaiProof.Scheme.WotsCAntichain.card_qualifies
#print axioms BonsaiProof.Scheme.extraction_keyGen
#print axioms BonsaiProof.Scheme.HonestCall.eq_of_tweak_eq
#print axioms BonsaiProof.Scheme.classified_sign
#print axioms BonsaiProof.Scheme.Leakage.observation_sign

/-! ## The standard-model theorem T6-B (not a release statement)

For every hash family `H : Hashes Id` and every adversary, the EU-CMA advantage in the experiment
of `BonsaiSpec/Security/Games.lean` with every hash query answered by `H` is at most
`BonsaiProof.StandardModel.bound`: a sum of advantages against the notions of
`BonsaiSpec/Security/Notions.lean` for explicit adversaries, plus the probability of an exhausted
counter search. No random oracle appears. The statement has the form
`BonsaiSpec.Security.Statements.StandardModel`, which is not a release statement: it is an
inequality between advantages, not a security level. `t6b_custody` and `t6b_regular` of
`BonsaiProof/Theorems.lean` are T6-B for the two key modes; the bound and the table of its
adversaries are in `BonsaiProof/StandardModel/AdvantageBound.lean`.

The adversaries of the bound are built from `TableExperiment.toStandard A`: the adversary `A`
against the scheme on the message with its context M'. A signing query of `A` with a context of
at most 255 bytes becomes a signing query on its M', a signing query with a longer context is
refused without a query, and the output `(ctx, M, sig)` is read as `(M', sig)`
(`BonsaiProof/StandardModel/ContextExperiment.lean`).

The parts of T6-B for an arbitrary collection of tweakable hash functions are T2 for `d`
instances of WOTS-TW, T8 for WOTS+C, and L7 and L6, printed above; `wotsC_advantage_le` is T8
and T2 at Bonsai's collection. The targets of every adversary of the bound are at most the
counts of `BonsaiProof/Generic/TargetCounts.lean`, and the queries of the PRF adversary for `K`
and of the ITSR adversary are at most `q_K` and `q_s` (the next section). -/

#print axioms t6b_custody
#print axioms t6b_regular
#print axioms BonsaiProof.StandardModel.advantage_le
#print axioms BonsaiProof.StandardModel.Collection.wotsC_advantage_le
#print axioms BonsaiProof.StandardModel.ctxExperiment_eq
#print axioms BonsaiProof.StandardModel.TableExperiment.experiment_eq_simulateQ

/-! ## The counts of T6-B

The targets of the adversaries of `BonsaiProof.StandardModel.bound` against the notions with
targets are at most the counts of `BonsaiProof/Generic/TargetCounts.lean`: SM-TCR (`q_4` to
`q_7`), T-openPRE (`q_8`), SM-PRE with uniform targets (`q_sib`; none for a custody key, whose
term A-PREU-H is 0), and through T8 and T2 the WOTS+C term: `q_G` instances and S-TCR(Prop)
targets, `q_2` SM-UD and SM-PRE targets, `q_3` SM-TCR targets
(`BonsaiProof/StandardModel/WotsTargetCounts.lean`, `BonsaiProof/Generic/WotsQueryBounds.lean`).

The PRF adversary for `K` makes at most `q_K = 2` function queries. For an adversary with at
most `q_s` signing queries with a context of at most 255 bytes, the ITSR adversary makes at most
`q_s` ITSR queries (`BonsaiProof/StandardModel/ReductionQueries.lean`): a signing query with a
longer context is refused before any reduction sees it
(`BonsaiProof.StandardModel.isQueryBoundP_toMsg`). The PRF adversary for SK.seed asks its
function oracle only at the public seed and one of at most `q_1` secrets of the hypertree. The
PRF adversary for SK.prf asks its function oracle, whose input is a role of SK.prf and input
bytes, only at the inputs of at most `q_sib` derived siblings (none for a custody key) and of
randomizer candidates, of which there are at most `q_s` for a custody key and `2^32 q_s` for a
regular key (`BonsaiProof/StandardModel/PrfQueries.lean`). -/

#print axioms BonsaiProof.StandardModel.Counts.length_targets_treeColl_run
#print axioms BonsaiProof.StandardModel.Counts.length_targets_rootsColl_run
#print axioms BonsaiProof.StandardModel.Counts.length_targets_otsKeyColl_run
#print axioms BonsaiProof.StandardModel.Counts.length_targets_leafColl_run
#print axioms BonsaiProof.StandardModel.Counts.length_targets_open_run
#print axioms BonsaiProof.StandardModel.Counts.length_targets_sibling_run
#print axioms BonsaiProof.StandardModel.preUAdvantage_sibling_custody
#print axioms BonsaiProof.StandardModel.Counts.length_signed_wots_run
#print axioms BonsaiProof.StandardModel.Counts.length_targets_stcr_run
#print axioms BonsaiProof.StandardModel.Counts.length_signed_wotsTw_run
#print axioms BonsaiProof.StandardModel.Counts.length_targets_ud_run
#print axioms BonsaiProof.StandardModel.Counts.length_targets_tcr_run
#print axioms BonsaiProof.StandardModel.Counts.length_targets_pre_run
#print axioms BonsaiProof.StandardModel.isQueryBoundP_redK
#print axioms BonsaiProof.StandardModel.isQueryBoundP_toMsg
#print axioms BonsaiProof.StandardModel.GamesBound.isQueryBoundP_redItsr
#print axioms BonsaiProof.StandardModel.Queries.allQueriesSatisfy_seedRun
#print axioms BonsaiProof.StandardModel.Queries.allQueriesSatisfy_redSeed
#print axioms BonsaiProof.StandardModel.Queries.card_secretSet_le
#print axioms BonsaiProof.StandardModel.Queries.allQueriesSatisfy_prfRun
#print axioms BonsaiProof.StandardModel.Queries.isQueryBoundP_prfRun
#print axioms BonsaiProof.StandardModel.Queries.allQueriesSatisfy_redPrf
#print axioms BonsaiProof.StandardModel.Queries.isQueryBoundP_redPrf
#print axioms BonsaiProof.StandardModel.GamesBound.isQueryBoundP_redPrf

/-! ## The bounds of the random-oracle model (not release statements)

The security theorems add up bounds on the events of a winning run of the experiment against a
lazily sampled random oracle (`BonsaiProof/ROM/DirectAssembly.lean`,
`BonsaiProof/ROM/SharedAssembly.lean`, `BonsaiProof/ROM/SharedPrfAssembly.lean`). The lines below
print the axioms of these bounds, each for an adversary of cost at most `q`:

- two honest calls of F, H or T collide, with probability at most `q / 2^160` (O1, and on the
  run of the experiment DIRECT-COLL), where every honest call is the only one at its role and
  address (R5); every winning run shows such a collision or a residual event of the extraction;
- the residual events: an exhausted counter search (PROB2, with the acceptance probability of
  PROB4), a second preimage of the accepted digit hash, and for a regular key a preimage of a
  derived sibling (L3P);
- the key hops: a hash query keyed by `K`, by SK.prf, or with the payload SK.seed at the address
  of a secret;
- a hash query whose input is a hidden chain value or an unrevealed FORS secret;
- a forged digest covered by the FORS secrets that the signatures reveal (B3), for the two key
  modes;
- the sum of these (DIRECT) and the constants of the two key modes (NUM3);
- the bounds of the shared-budget finish: the collisions of F, H and T, the second preimage of
  the accepted digit hash and the preimage of a derived sibling together, with probability at
  most `q / 2^160`; these with the guessed randomizers of a custody key, and with the accepted
  randomizers of a regular key; the expected cost of the query log for SK.prf, and the two
  bounds with the query keyed by SK.prf on the same budget; the constants of the two shared
  finishes (NUM3).

The last line is the leakage count (LEAK): for a regular key the accepted digest of the randomizer
search is independent of the number of rejected candidates, up to the events of the coverage
bound. It is not part of the security theorems. -/

#print axioms BonsaiProof.ROM.prEvent_honestCollision_le
#print axioms BonsaiProof.ROM.honestUnique_instrumented
#print axioms BonsaiProof.ROM.prEvent_collisionWin_le
#print axioms BonsaiProof.ROM.collisionWin_or_residualWin
#print axioms BonsaiProof.ROM.AcceptanceProbability.prEvent_qualifies
#print axioms BonsaiProof.ROM.prEvent_residualWin_searchExhausted_le
#print axioms BonsaiProof.ROM.prEvent_residualWin_digitCollision_le
#print axioms BonsaiProof.ROM.prEvent_residualWin_siblingPreimage_le
#print axioms BonsaiProof.ROM.prEvent_keyQueried_le
#print axioms BonsaiProof.ROM.prEvent_seedQueried_le
#print axioms BonsaiProof.ROM.prEvent_prfQueried_le
#print axioms BonsaiProof.ROM.prEvent_hiddenWin_le
#print axioms BonsaiProof.ROM.coverageBound_custody
#print axioms BonsaiProof.ROM.coverageBound_regular
#print axioms BonsaiProof.ROM.bound_of_coverage
#print axioms BonsaiProof.ROM.custodyBound
#print axioms BonsaiProof.ROM.regularBound
#print axioms BonsaiProof.ROM.prEvent_targetWin_le
#print axioms BonsaiProof.ROM.prEvent_targetWin_or_guess_le
#print axioms BonsaiProof.ROM.prEvent_targetWin_or_badAt_le
#print axioms BonsaiProof.ROM.tsum_prfCost_directRunL_le
#print axioms BonsaiProof.ROM.prEvent_targetWin_or_guess_or_prf_le
#print axioms BonsaiProof.ROM.prEvent_targetWin_or_badAt_or_prf_le
#print axioms BonsaiProof.ROM.custodyBoundShared
#print axioms BonsaiProof.ROM.regularBoundShared
#print axioms BonsaiProof.ROM.custodyBoundPrf
#print axioms BonsaiProof.ROM.regularBoundPrf
#print axioms BonsaiProof.ROM.Leakage.prEvent_findRandomizer_count

/-! ## The compression model (not release statements)

The main results of `BonsaiProof/Compression/`: the cost relation of the simulated adversary,
the invariant of the eager game and the bound on its bad event, from the files of the simulator
and the eager game that the hops import; an adversary of cost zero; the weights of the classes
of compression queries; the hops of T6-B with every bound proven; and the bounds that
`custody_releaseC` and `regular_releaseC` state. -/

#print axioms BonsaiProof.Compression.simAdversary_queryBound
#print axioms BonsaiProof.Compression.preservesInv_invE
#print axioms BonsaiProof.Compression.bad_bound
#print axioms BonsaiProof.Compression.advantage_eq_zero
#print axioms BonsaiProof.Compression.weights_le
#print axioms BonsaiProof.Compression.hops_icm
#print axioms BonsaiProof.Compression.custodyBoundIcm
#print axioms BonsaiProof.Compression.regularBoundIcm

end Audit
