import BonsaiSpec.Security.Statements
import BonsaiProof.Scheme.Functional

/-!
# Theorems

The theorems that the development releases about the specification. Each is stated here at its
full type: a statement of `BonsaiSpec/Security/Statements.lean` applied to explicit arguments,
which are part of the claim. The proof of each is one line that names the theorem that carries
the proof, and the docstring says in which file that theorem is. A reviewer reads the statements
in `BonsaiSpec/Security/` and the types in this file, and needs no proof file.

`Audit.lean` checks each release theorem of this file with `#release`: its type is a release
statement applied to closed arguments, it has no hypotheses of its own, and it depends on no axiom
other than `propext`, `Classical.choice` and `Quot.sound`.
-/

namespace BonsaiProof

/-- **Completeness** of the specification in both key modes, for arbitrary hash functions: the
bytes of every signature that `sign` produces under a key of `keyGen`, for a context of at most 255
bytes and a message, are accepted by `verify` under the public key and the same context and
message. The proof is `verify_sign` of `BonsaiProof/Scheme/Functional.lean`, which needs no
premise on the context: `sign` produces no signature for a longer one. -/
theorem completeness : BonsaiSpec.Security.Statements.Completeness :=
  fun mode H K S ctx M sig _ h => BonsaiProof.Scheme.Functional.verify_sign H K S mode ctx M sig h

end BonsaiProof
