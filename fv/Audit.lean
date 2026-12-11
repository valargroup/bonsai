import BonsaiSpec.Security.Statements
import BonsaiSpec.Security.Compression
import BonsaiProof.Theorems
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
import Refinement.Theorems

/-!
# Audit

The internal audit of the development. The release theorems are declared in
`BonsaiProof/Theorems.lean` and `Refinement/Theorems.lean`, each at its full type; this file
checks them and declares no theorem. It defines the release gate, the command `#release`, which
checks a release theorem against the release statements of `BonsaiSpec/Security/Statements.lean`,
`BonsaiSpec/Security/Compression.lean` and `Refinement/Theorems.lean` and against the allowed
axioms.

- `#release thm` reads the declared type `Statement` of `thm` and fails unless all of the
  following hold:
  - (a) `thm` is a theorem, and `Statement` is a proposition whose head is one of the release
    statements (`releaseStatements`: `Completeness`, `CustodyBound` and `RegularBound` of the
    module `BonsaiSpec.Security.Statements`, `CustodyBoundC` and `RegularBoundC` of the module
    `BonsaiSpec.Security.Compression`, and `VerifyRefines` and `SignRefines` of the module
    `Refinement.Theorems`, each declared in its module), applied to closed arguments (no free
    variables, metavariables or `sorryAx`). The other definitions of the first two modules are
    parts of these and are not accepted: `Bound` and `BoundC` without `LowerOrder` hold for every
    scheme with `η = 1`, and with an infinite constant. A reviewer reads `Statement` in
    `BonsaiProof/Theorems.lean` or `Refinement/Theorems.lean`, and the info line of `#release`
    prints it again;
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
- `#no_axiom_declared r₁ … rₙ` fails if a module of the environment whose name has one of the
  roots `rᵢ` declares an `axiom`, and otherwise logs one info line with these modules. The
  generated templates of `Extracted/` declare the opaque items of the Rust code as axioms; no Lake
  target builds them and no file imports them, and the definitions of
  `Extracted/TypesExternal.lean` and `Extracted/FunsExternal.lean` replace them. This file imports
  every module of `Extracted/` and `Refinement/` that the build has; a new module is added to the
  imports.
- The `#release` lines follow the machinery in this file, one for each release theorem of
  `BonsaiProof/Theorems.lean`: `completeness` (both key modes). The release theorems of that file
  are declared in the namespace `BonsaiProof`, which this file opens.
- The last section checks the refinement of the Rust verifier and of the Rust signer: the
  `#release` lines of `Refinement.verify_refines` and `Refinement.sign_refines`
  (`Refinement/Theorems.lean`), and `#no_axiom_declared` for the modules of `Extracted/` and
  `Refinement/`.
-/

namespace Audit

open Lean Elab Command Meta

/-- The axioms that a release theorem may depend on. -/
def allowedAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- The release statements, each with the module that declares it: the definitions of
`BonsaiSpec.Security.Statements`, `BonsaiSpec.Security.Compression` and `Refinement.Theorems` that
a release theorem may state. `Bound`, `LowerOrder`, `SecurityLevel`, `Complete`, `BoundC` and
`SecurityLevelC` are their parts. -/
def releaseStatements : List (Name × Name) :=
  [(``BonsaiSpec.Security.Statements.Completeness, `BonsaiSpec.Security.Statements),
    (``BonsaiSpec.Security.Statements.CustodyBound, `BonsaiSpec.Security.Statements),
    (``BonsaiSpec.Security.Statements.RegularBound, `BonsaiSpec.Security.Statements),
    (``BonsaiSpec.Security.Compression.CustodyBoundC, `BonsaiSpec.Security.Compression),
    (``BonsaiSpec.Security.Compression.RegularBoundC, `BonsaiSpec.Security.Compression),
    (``Refinement.VerifyRefines, `Refinement.Theorems),
    (``Refinement.SignRefines, `Refinement.Theorems)]

/-- The module in which `c` is declared, if it is imported. -/
def moduleOf? (env : Environment) (c : Name) : Option Name := do
  let idx ← env.getModuleIdxFor? c
  env.header.moduleNames[idx.toNat]?

/-- A comma-separated list of names. -/
def names (ns : Array Name) : String := ", ".intercalate (ns.toList.map toString)

/-- `#release thm` checks that `thm` is a theorem whose declared type is a release statement of
`BonsaiSpec.Security.Statements`, `BonsaiSpec.Security.Compression` or `Refinement.Theorems`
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

/-! ## The refinement of the Rust verifier and of the Rust signer

`Refinement.verify_refines` of `Refinement/Theorems.lean`: the model of the Rust verifier
`src/verify.rs` returns the specification's verdict on every input.
`Refinement.sign_refines`: for every built key, the model of `SigningKey::sign` of `src/sign.rs`
returns the encoding of the specification's signature, refuses the contexts that the
specification refuses, or panics when the specification's counter search is exhausted. No module
of the model or of its proofs declares an axiom. -/

#release Refinement.verify_refines
#release Refinement.sign_refines
#no_axiom_declared Extracted Refinement

end Audit
