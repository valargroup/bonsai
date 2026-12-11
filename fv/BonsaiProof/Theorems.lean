import BonsaiSpec.Security.Statements
import BonsaiProof.Scheme.Functional
import BonsaiProof.StandardModel.GamesBound

/-!
# Theorems

The theorems that the development releases about the specification. Each is stated here at its
full type: a statement of `BonsaiSpec/Security/Statements.lean` applied to explicit arguments,
which are part of the claim. The proof of each is one line that names the theorem that carries
the proof, and the docstring says in which file that theorem is. A reviewer reads the statements
in `BonsaiSpec/Security/` and the types in this file, and needs no proof file.

`Audit.lean` checks each release theorem of this file with `#release`: its type is a release
statement applied to closed arguments, it has no hypotheses of its own, and it depends on no axiom
other than `propext`, `Classical.choice` and `Quot.sound`. The standard-model theorem T6-B is
stated here too. It is not a release statement: its form `Statements.StandardModel` is an
inequality between advantages, not a security level. `Audit.lean` prints its axioms.
-/

namespace BonsaiProof

/-- **Completeness** of the specification in both key modes, for arbitrary hash functions: the
bytes of every signature that `sign` produces under a key of `keyGen`, for a context of at most 255
bytes and a message, are accepted by `verify` under the public key and the same context and
message. The proof is `verify_sign` of `BonsaiProof/Scheme/Functional.lean`, which needs no
premise on the context: `sign` produces no signature for a longer one. -/
theorem completeness : BonsaiSpec.Security.Statements.Completeness :=
  fun mode H K S ctx M sig _ h => BonsaiProof.Scheme.Functional.verify_sign H K S mode ctx M sig h

/-- **T6-B for custody keys.** For every hash family and every adversary, the EU-CMA advantage in
the experiment of `BonsaiSpec/Security/Games.lean` with every hash query answered by the hash
family is at most `BonsaiProof.StandardModel.bound`, for the adversary translated by
`TableExperiment.toStandard`. The proof is `standardModel` of
`BonsaiProof/StandardModel/GamesBound.lean`; the bound and the table of its adversaries are in
`BonsaiProof/StandardModel/AdvantageBound.lean`. -/
theorem t6b_custody :
    BonsaiSpec.Security.Statements.StandardModel .custody fun H A =>
      BonsaiProof.StandardModel.bound H .custody
        (BonsaiProof.StandardModel.TableExperiment.toStandard A) :=
  BonsaiProof.StandardModel.GamesBound.standardModel .custody

/-- **T6-B for regular keys.** The statement of `t6b_custody` for a regular key. The proof is
`standardModel` of `BonsaiProof/StandardModel/GamesBound.lean`. -/
theorem t6b_regular :
    BonsaiSpec.Security.Statements.StandardModel .regular fun H A =>
      BonsaiProof.StandardModel.bound H .regular
        (BonsaiProof.StandardModel.TableExperiment.toStandard A) :=
  BonsaiProof.StandardModel.GamesBound.standardModel .regular

end BonsaiProof
