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
  `BonsaiProof/Theorems.lean`: `completeness` (both key modes). The release theorems are declared
  in the namespace `BonsaiProof`, which this file opens.
- The last two sections print the axioms of the generic results, of the numerics and of the main
  lemmas about the specification with `#print axioms`. They are not release statements, and the
  lines are not checks: they put the axioms of each result in the build log.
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

end Audit
