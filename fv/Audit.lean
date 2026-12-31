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
import BonsaiProof.ROM.LeakageCount
import BonsaiProof.Compression.Release
import BonsaiProof.Compression.StandardScheme
import BonsaiProof.Compression.ProfileTarget
import BonsaiProof.Compression.LiteShort
import BonsaiProof.Compression.LiteEndpointHit
import BonsaiProof.Compression.LiteParentHit
import BonsaiProof.Compression.LitePrivate
import BonsaiProof.Compression.LitePrfCost
import BonsaiProof.Compression.LiteBinary
import BonsaiProof.Compression.LiteTargets
import BonsaiProof.Compression.LiteSeed
import BonsaiProof.Compression.LitePrepared
import BonsaiProof.Compression.ProfileCommit
import BonsaiProof.Compression.ProfileSearch
import BonsaiProof.Compression.LiteFrontier
import Extracted.Types
import Extracted.TypesExternal
import Extracted.FunsExternal
import Extracted.Funs
import Refinement.Bytes
import Refinement.Readers
import Refinement.Convert
import Refinement.Core
import Refinement.Hash
import Refinement.Wots
import Refinement.Fors
import Refinement.Verify
import Refinement.SignCore
import Refinement.SignWots
import Refinement.Tree
import Refinement.Search
import Refinement.Paths
import Refinement.SignFors
import Refinement.Randomizer
import Refinement.SignLayers
import Refinement.Sign
import Refinement.KeyGen
import Refinement.Statements
import Refinement.Theorems

/-!
# Audit

The internal audit of the development. The release theorems are declared in
`BonsaiProof/Theorems.lean` and `Refinement/Theorems.lean`, each at its full type; this file
checks them and declares no theorem. It defines the release gate, the command `#release`, which
checks a release theorem against the release statements of `BonsaiSpec/Security/Statements.lean`,
`BonsaiSpec/Security/Compression.lean`, `BonsaiSpec/Security/CompressionScheme.lean` and
`Refinement/Theorems.lean` and against the allowed
axioms.

- `#release thm` reads the declared type `Statement` of `thm` and fails unless all of the
  following hold:
  - (a) `thm` is a theorem, and `Statement` is a proposition whose head is one of the release
    statements (`releaseStatements`: `Completeness`, `CustodyBound` and `RegularBound` of the
    module `BonsaiSpec.Security.Statements`, `CustodyBoundC` and `RegularBoundC` of the module
    `BonsaiSpec.Security.Compression`, `ByteScheme.SecurityLevelC` of the module
    `BonsaiSpec.Security.CompressionScheme` applied to `BonsaiSpec.Security.Lite.scheme`,
    and `VerifyRefines`, `SignRefines`, `KeyGenRefines`,
    `KeyGenSignRefines` and `KeyGenSignVerify` of the module `Refinement.Theorems`, each declared
    in its module), applied to closed arguments (no free
    variables, metavariables or `sorryAx`). The other definitions of the first two modules are
    parts of these and are not accepted: `Bound` and `BoundC` without `LowerOrder` hold for every
    scheme with `η = 1`, and with an infinite constant. A reviewer reads `Statement` in
    `BonsaiProof/Theorems.lean` or `Refinement/Theorems.lean`, and the info line of `#release`
    prints it again;
  - (b) `thm` has no hypotheses of its own: it has no universe parameters and its declared type
    is not a `∀` or an implication. The premises of a release statement, the signing budget
    and the adversary's resources, are inside the corresponding security definition,
    and `BonsaiSpec/Security/Assumptions.lean` lists everything that a release statement assumes;
  - (c) every axiom that `thm` depends on (`Lean.collectAxioms`) is `propext`,
    `Classical.choice` or `Quot.sound`. This excludes `sorryAx`, every `axiom` of the project,
    and the auxiliary axioms that `native_decide` adds in Lean v4.36
    (`<decl>._native.native_decide.ax_…`, which replace the earlier `Lean.ofReduceBool`).

  On success it logs one info line `release: thm : Statement — axioms: …`. On failure it reports
  every failed check in one error, which fails the build.
- `#no_axiom_declared r₁ … rₙ` fails if a module of the environment whose name has one of the
  roots `rᵢ` declares an `axiom`, and otherwise logs one info line with these modules. The
  templates that `scripts/extract.sh` writes to `target/aeneas/` declare the opaque items of the
  Rust code as axioms; they are not in `fv/`, and the definitions of
  `Extracted/TypesExternal.lean` and `Extracted/FunsExternal.lean` replace them. This file imports
  every module of `Extracted/` and `Refinement/` that the build has; a new module is added to the
  imports.
- The `#release` lines follow the machinery in this file, one for each release theorem of
  `BonsaiProof/Theorems.lean`: `completeness` (both key modes), and the security theorems of the
  two key modes in the classical random-oracle model. These are `custody_release` and
  `regular_release` (the direct finish), and `custody_release_shared` and
  `regular_release_shared` (the shared-budget finish). The two finishes bound the events of one
  winning run in different ways and prove the same statements at different constants. The
  release theorems are declared in the namespace `BonsaiProof`, which this file opens.
  `custody_releaseC` and `regular_releaseC` cover standard keys in the compression model.
  Four Lite releases cover the target signing budgets and the two 140-bit limits.
- The sections on the generic results, the numerics and the lemmas about the specification
  print the axioms of the main results with `#print axioms`. They are not release statements,
  and the lines are not checks: they put the axioms of each result in the build log.
- Two sections print the axioms of the standard-model theorem T6 for the two key modes
  (`t6_custody`, `t6_regular` of `BonsaiProof/Theorems.lean`) and those of the counts of its
  adversaries. T6 is not a release statement: it is an inequality between advantages, not a
  security level, so it has no `#release` line.
- A section prints the axioms of the bounds of the random-oracle model that the security
  theorems add up, and the next section those of the main results of the compression model.
- The last section checks the refinement of the Rust verifier, the Rust signer and Rust key
  generation: the `#release` lines of `Refinement.verify_refines`, `Refinement.sign_refines`,
  `Refinement.key_gen_refines`, `Refinement.key_gen_sign_refines` and
  `Refinement.key_gen_sign_verify` (`Refinement/Theorems.lean`), and `#no_axiom_declared` for the
  modules of `Extracted/` and `Refinement/`.
-/

namespace Audit

open Lean Elab Command Meta

/-- The axioms that a release theorem may depend on. -/
def allowedAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- The release statements, each with the module that declares it: the definitions of
`BonsaiSpec.Security.Statements`, `BonsaiSpec.Security.Compression`,
`BonsaiSpec.Security.CompressionScheme` and `Refinement.Theorems` that
a release theorem may state. The generic security predicate is accepted only for Lite. -/
def releaseStatements : List (Name × Name) :=
  [(``BonsaiSpec.Security.Statements.Completeness, `BonsaiSpec.Security.Statements),
    (``BonsaiSpec.Security.Statements.CustodyBound, `BonsaiSpec.Security.Statements),
    (``BonsaiSpec.Security.Statements.RegularBound, `BonsaiSpec.Security.Statements),
    (``BonsaiSpec.Security.Compression.CustodyBoundC, `BonsaiSpec.Security.Compression),
    (``BonsaiSpec.Security.Compression.RegularBoundC, `BonsaiSpec.Security.Compression),
    (``BonsaiSpec.Security.Compression.ByteScheme.SecurityLevelC, `BonsaiSpec.Security.CompressionScheme),
    (``Refinement.VerifyRefines, `Refinement.Theorems),
    (``Refinement.SignRefines, `Refinement.Theorems),
    (``Refinement.KeyGenRefines, `Refinement.Theorems),
    (``Refinement.KeyGenSignRefines, `Refinement.Theorems),
    (``Refinement.KeyGenSignVerify, `Refinement.Theorems)]

/-- The module in which `c` is declared, if it is imported. -/
def moduleOf? (env : Environment) (c : Name) : Option Name := do
  let idx ← env.getModuleIdxFor? c
  env.header.moduleNames[idx.toNat]?

/-- A comma-separated list of names. -/
def names (ns : Array Name) : String := ", ".intercalate (ns.toList.map toString)

/-- `#release thm` checks that `thm` is a theorem whose declared type is a release statement of
`BonsaiSpec.Security.Statements`, `BonsaiSpec.Security.Compression`,
`BonsaiSpec.Security.CompressionScheme` or `Refinement.Theorems`
applied to closed arguments, with no hypotheses of its own, and that `thm` depends only on the
axioms `propext`, `Classical.choice` and `Quot.sound`. It fails unless all checks pass. -/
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
        -- The generic predicate also accepts arbitrary byte schemes. Only the
        -- reviewed Lite instance is a release statement here.
        if head == ``BonsaiSpec.Security.Compression.ByteScheme.SecurityLevelC then
          unless stmt.getAppArgs[0]?.any (·.isConstOf ``BonsaiSpec.Security.Lite.scheme) do
            errors := errors.push m!"(a) expected BonsaiSpec.Security.Lite.scheme in {stmt}"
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

/-- `#no_axiom_declared r₁ … rₙ` fails if a module of the environment whose name has one of the
roots `rᵢ` declares an `axiom`, and otherwise logs these modules. -/
syntax (name := noAxiomDeclared) "#no_axiom_declared" (ppSpace ident)+ : command

@[command_elab noAxiomDeclared]
def elabNoAxiomDeclared : CommandElab := fun stx => do
  let roots := stx[1].getArgs.map (·.getId)
  let env ← getEnv
  let inRoots (n : Name) : Bool := (moduleOf? env n).any (roots.contains ·.getRoot)
  let declared := env.constants.fold (init := #[]) fun acc n ci =>
    if ci matches .axiomInfo _ && inRoots n then acc.push n else acc
  unless declared.isEmpty do
    throwError m!"the modules of {names roots} declare axioms: {names declared}"
  let modules := env.header.moduleNames.filter (roots.contains ·.getRoot)
  logInfo m!"no axiom declared in the {modules.size} modules {names modules}"

open BonsaiProof

/-! ## Completeness -/

#release completeness

/-! ## Security

The security theorems of the two key modes in the classical random-oracle model: `custody_release`
and `regular_release` (the direct finish), and `custody_release_shared` and
`regular_release_shared` (the shared-budget finish). `BonsaiProof/Theorems.lean` states them and
says how each is proven. -/

#release custody_release
#release regular_release
#release custody_release_shared
#release regular_release_shared

/-! ## Security in the compression model

Both modes of standard Bonsai and both signing limits per mode for Lite. -/

#release custody_releaseC
#release regular_releaseC

#release lite_custody_releaseC
#release lite_regular_releaseC
#release lite_custody_140_releaseC
#release lite_regular_140_releaseC

/-! ## Generic results and numerics (not release statements)

The results of `BonsaiProof/Generic/` that bound an advantage hold for an arbitrary collection of
tweakable hash functions: T2 for `d` instances of WOTS-TW, L8 for WOTS+C, and L7 and L6. Each is
an inequality between advantages against the notions of `BonsaiSpec/Security/Notions.lean`, for
explicit adversaries, with no random oracle. The numerics of `BonsaiProof/Numerics/` are exact
values at Bonsai's parameters: the acceptance probability of the WOTS+C counter search and the
expected number of trials (NUM1), and the average FORS coverage at the signing budgets of custody
and regular keys (NUM2). T2, L8, L7 and L6 are items of `fv/sphincs-roadmap.typ`; the files of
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

/-! ## The standard-model theorem T6 (not a release statement)

For every hash family `H : Hashes Id` and every adversary, the EU-CMA advantage in the experiment
of `BonsaiSpec/Security/Games.lean` with every hash query answered by `H` is at most
`BonsaiProof.StandardModel.bound`: a sum of advantages against the notions of
`BonsaiSpec/Security/Notions.lean` for explicit adversaries, plus the probability of an exhausted
counter search. No random oracle appears. The statement has the form
`BonsaiSpec.Security.Statements.StandardModel`, which is not a release statement: it is an
inequality between advantages, not a security level. `t6_custody` and `t6_regular` of
`BonsaiProof/Theorems.lean` are T6 for the two key modes; the bound and the table of its
adversaries are in `BonsaiProof/StandardModel/AdvantageBound.lean`.

The adversaries of the bound are built from `TableExperiment.toStandard A`: the adversary `A`
against the scheme on the message with its context M'. A signing query of `A` with a context of
at most 255 bytes becomes a signing query on its M', a signing query with a longer context is
refused without a query, and the output `(ctx, M, sig)` is read as `(M', sig)`
(`BonsaiProof/StandardModel/ContextExperiment.lean`).

The parts of T6 for an arbitrary collection of tweakable hash functions are T2 for `d`
instances of WOTS-TW, L8 for WOTS+C, and L7 and L6, printed above; `wotsC_advantage_le` is L8
and T2 at Bonsai's collection. The targets of every adversary of the bound are at most the
counts of `BonsaiProof/Generic/TargetCounts.lean`, and the queries of the PRF adversary for `K`
and of the ITSR adversary are at most `q_K` and `q_s` (the next section). -/

#print axioms t6_custody
#print axioms t6_regular
#print axioms BonsaiProof.StandardModel.advantage_le
#print axioms BonsaiProof.StandardModel.Collection.wotsC_advantage_le
#print axioms BonsaiProof.StandardModel.ctxExperiment_eq
#print axioms BonsaiProof.StandardModel.TableExperiment.experiment_eq_simulateQ

/-! ## The counts of T6

The targets of the adversaries of `BonsaiProof.StandardModel.bound` against the notions with
targets are at most the counts of `BonsaiProof/Generic/TargetCounts.lean`: SM-TCR (`q_4` to
`q_7`), T-openPRE (`q_8`), SM-PRE with uniform targets (`q_sib`; none for a custody key, whose
term A-PREU-H is 0), and through L8 and T2 the WOTS+C term: `q_G` instances and S-TCR(Prop)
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
`BonsaiProof/ROM/SharedAssembly.lean`). The lines below print the axioms of these bounds, each
for an adversary of cost at most `q`:

- two honest calls of F, H or T collide, with probability at most `q / 2^160` (O1, and on the
  run of the experiment DIRECT-COLL), where every honest call is the only one at its role and
  address (R5); every winning run shows such a collision or a residual event of the extraction;
- the residual events: an exhausted counter search (PROB2, with the acceptance probability of
  PROB4), a second preimage of the accepted digit hash, and for a regular key a preimage of a
  derived sibling (L3P);
- the key hops: a hash query keyed by `K`, by SK.prf, or with the payload SK.seed at the address
  of a secret;
- a hash query whose input is a hidden chain value or an unrevealed FORS secret, alone and
  together with a hash query keyed by SK.prf (one bound, with the hop for `K` paid once);
- a forged digest covered by the FORS secrets that the signatures reveal, with no hash query
  keyed by SK.prf (B3), for the two key modes;
- the sum of these (DIRECT) and the constants of the two key modes (NUM3);
- the bounds of the shared-budget finish: the collisions of F, H and T, the second preimage of
  the accepted digit hash and the preimage of a derived sibling together, with probability at
  most `q / 2^160`; these with the guessed randomizers of a custody key, and with the accepted
  randomizers of a regular key, at most `q / (2^160 - (q + 2^32))`, and at most `q / 2^160` for
  `q + 2^32 ≤ 2^159`; the constants of the shared-budget finish (NUM3).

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
#print axioms BonsaiProof.ROM.prEvent_hiddenWin_or_prfQueried_le
#print axioms BonsaiProof.ROM.coverageBound_custody
#print axioms BonsaiProof.ROM.coverageBound_regular
#print axioms BonsaiProof.ROM.bound_of_coverage
#print axioms BonsaiProof.ROM.custodyBound
#print axioms BonsaiProof.ROM.regularBound
#print axioms BonsaiProof.ROM.prEvent_targetWin_le
#print axioms BonsaiProof.ROM.prEvent_targetWin_or_guess_le
#print axioms BonsaiProof.ROM.prEvent_targetWin_or_badAt_le
#print axioms BonsaiProof.ROM.prEvent_targetWin_or_badAt_le_unit
#print axioms BonsaiProof.ROM.custodyBoundShared
#print axioms BonsaiProof.ROM.regularBoundShared
#print axioms BonsaiProof.ROM.Leakage.prEvent_findRandomizer_count

/-! ## The compression model (not release statements)

The main results of `BonsaiProof/Compression/`: an adversary of cost zero; the weights of the
classes of compression queries; the split of a win into the events of `game3`, with every event
bounded, including the two-block target bound and the hidden chain values; and the bounds that `custody_releaseC` and
`regular_releaseC` state. -/

#print axioms BonsaiProof.Compression.advantage_eq_zero
#print axioms BonsaiProof.ROM.chain_budget
#print axioms BonsaiProof.ROM.prEvent_chainWin_le
#print axioms BonsaiProof.Compression.digit_budget
#print axioms BonsaiProof.Compression.avg_digitColl_le
#print axioms BonsaiProof.Compression.weightsEv_le
#print axioms BonsaiProof.Compression.advantage_le_of_events
#print axioms BonsaiProof.Compression.events_of
#print axioms BonsaiProof.Compression.avg_hiddenChain_le
#print axioms BonsaiProof.Compression.walkErr_le
#print axioms BonsaiProof.Compression.custodyBoundIcm
#print axioms BonsaiProof.Compression.regularBoundIcm

/-! ## The compression experiment of a byte-level scheme

The experiment of `BonsaiSpec/Security/CompressionScheme.lean`: at `standard` its statement is the
release statement of the compression model, and for every scheme the advantage is a probability
on the run that records the source of each fresh compression. -/

#print axioms BonsaiProof.Compression.standard_securityLevelC_iff
#print axioms BonsaiProof.Compression.SchemeGame.project
#print axioms BonsaiProof.Compression.SchemeGame.budget
#print axioms BonsaiProof.Compression.SchemeGame.advantage_eq_zero_of_reject
#print axioms BonsaiProof.Compression.SchemeGame.run_eq_tables
#print axioms BonsaiProof.Compression.SchemeGame.standard_at
#print axioms BonsaiProof.Compression.SchemeGame.project_transcript
#print axioms BonsaiProof.Compression.SchemeGame.precompute_real
#print axioms BonsaiProof.Compression.SchemeGame.precompute_le
#print axioms BonsaiProof.Compression.ProfileTables.keyGen_at
#print axioms BonsaiProof.Compression.ProfileTables.sign_at
#print axioms BonsaiProof.Compression.ProfileTables.verify_at
#print axioms BonsaiProof.Scheme.ProfileExtraction.extract_keyGen
#print axioms BonsaiProof.Compression.ProfileT.keeps
#print axioms BonsaiProof.Compression.ProfileT.new_of_call
#print axioms BonsaiProof.Compression.ProfileT.new_le
#print axioms BonsaiProof.Compression.ProfileT.target_le

/-! ## Bonsai Lite in the compression model (intermediate results) -/

#print axioms BonsaiProof.Compression.Lite.keep_tag
#print axioms BonsaiProof.Compression.Lite.fresh_acceptance
#print axioms BonsaiProof.Compression.Lite.outer_fresh
#print axioms BonsaiProof.Compression.Lite.charge_mono
#print axioms BonsaiProof.Compression.Lite.security_curve
#print axioms BonsaiProof.Compression.Lite.frontier_140
#print axioms BonsaiProof.Compression.Lite.target_charge
#print axioms BonsaiProof.Scheme.ProfileExtraction.signed_unique
#print axioms BonsaiProof.Compression.ProfileT.roots_unique
#print axioms BonsaiProof.Compression.ProfileT.ends_unique
#print axioms BonsaiProof.Compression.ProfileT.new_of_changed
#print axioms BonsaiProof.Compression.ProfileT.planted
#print axioms BonsaiProof.Compression.ProfileT.plant_cost_profiles
#print axioms BonsaiProof.Compression.ProfileB.outer_length
#print axioms BonsaiProof.Compression.ProfileT.known
#print axioms BonsaiProof.Compression.ProfileVisits.verify_calls
#print axioms BonsaiProof.Compression.ProfileVisits.loop
#print axioms BonsaiProof.Compression.ProfileT.hit_le
#print axioms BonsaiProof.Compression.ProfileT.lite_hit_le
#print axioms BonsaiProof.Compression.Lite.advantage_le_short
#print axioms BonsaiProof.Compression.Resample.paid_le
#print axioms BonsaiProof.Compression.ProfilePaid.public_le
#print axioms BonsaiProof.Compression.ProfileStable.sign
#print axioms BonsaiProof.Compression.Lite.matches_le
#print axioms BonsaiProof.Compression.Lite.digit_hit_le
#print axioms BonsaiProof.Compression.Lite.split_fg
#print axioms BonsaiProof.Compression.Lite.fg_hit_le
#print axioms BonsaiProof.Compression.TreeStable.full_eq
#print axioms BonsaiProof.Compression.TreeStable.pruned_eq
#print axioms BonsaiProof.Compression.ProfileVisits.path_step
#print axioms BonsaiProof.Compression.Lite.parent_public
#print axioms BonsaiProof.Compression.Lite.short_hit_le
#print axioms BonsaiProof.Compression.Lite.advantage_le_private
#print axioms BonsaiProof.Compression.Lite.Master.capture_le
#print axioms BonsaiProof.Compression.Lite.Receipt.prepared_le
#print axioms BonsaiProof.Compression.Lite.advantage_le_expanded
#print axioms BonsaiProof.Compression.OwnedKey.compare
#print axioms BonsaiProof.Compression.Lite.Prf.risk_le
#print axioms BonsaiProof.Compression.Lite.Prf.advantage_le_ideal
#print axioms BonsaiProof.Compression.Lite.SearchBudget.real
#print axioms BonsaiProof.Compression.Lite.SearchBudget.transcript
#print axioms BonsaiProof.Compression.Lite.issued_unique
#print axioms BonsaiProof.Compression.Lite.fors_hidden
#print axioms BonsaiProof.Compression.Lite.wots_hidden
#print axioms BonsaiProof.Compression.Lite.Disclosure.program
#print axioms BonsaiProof.Compression.Lite.changed_or_guess
#print axioms BonsaiProof.Compression.Lite.DigestTrace.ownership
#print axioms BonsaiProof.Compression.Lite.DigestTrace.prior_collision
#print axioms BonsaiProof.Compression.ProfileB.length
#print axioms BonsaiProof.Compression.Lite.wide_bound
#print axioms BonsaiProof.Compression.Lite.advantage_le_residual
#print axioms BonsaiProof.Compression.Lite.Disclosure.adaptive
#print axioms BonsaiProof.Compression.Lite.Prepared.prepared_le
#print axioms BonsaiProof.Compression.Lite.security_140
#print axioms BonsaiProof.Compression.Lite.SearchBudget.search
#print axioms BonsaiProof.Compression.OutsideDigest.signAt
#print axioms BonsaiProof.Compression.Lite.SearchBudget.keyGen
#print axioms BonsaiProof.Compression.Lite.SearchBudget.sign
#print axioms BonsaiProof.Compression.Lite.SearchBudget.space
#print axioms BonsaiProof.Compression.Lite.trial_floor
#print axioms BonsaiProof.Compression.Lite.extract_binary
#print axioms BonsaiProof.Compression.Lite.extract_leaf
#print axioms BonsaiProof.Compression.Lite.endpoint_fields
#print axioms BonsaiProof.Compression.Lite.missing_of_uncovered
#print axioms BonsaiProof.Compression.Lite.cases_of_win
#print axioms BonsaiProof.Compression.Lite.uncovered_le_cases
#print axioms BonsaiProof.Compression.Lite.Candidate.ideal_le
#print axioms BonsaiProof.Compression.Lite.Disclosure.opening_le
#print axioms BonsaiProof.Compression.Lite.antichain
#print axioms BonsaiProof.Compression.Lite.digit_compression
#print axioms BonsaiProof.Compression.Lite.digest_compression
#print axioms BonsaiProof.Compression.Lite.tree_compression
#print axioms BonsaiProof.Compression.Lite.advantage_eq_zero
#print axioms BonsaiProof.Compression.Lite.coverage_sharp
#print axioms BonsaiProof.Compression.Lite.estimate

/-! ## The serial standard Bonsai model

Check verification, signing, key generation and their composition. The last theorem relates
successful signing to verification through the public accessor. The statements exclude
parallel dispatch, erasure and generated machine code. -/

#release Refinement.verify_refines
#release Refinement.sign_refines
#release Refinement.key_gen_refines
#release Refinement.key_gen_sign_refines
#release Refinement.key_gen_sign_verify
#no_axiom_declared Extracted Refinement

end Audit
