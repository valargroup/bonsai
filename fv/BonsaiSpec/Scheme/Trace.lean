import BonsaiSpec.Scheme.Verify

/-!
# Verification trace

Verification that also returns every oracle call, for extraction.

The trace is produced by running `verify` itself with primitives that record each evaluation, so
it lists exactly the points that `verify` evaluates, in order, with their results.

- `Query` is one evaluation: a `Point` and the result at it.
- `Hashes.logging H` is the hash family `H` in a state monad that also appends each evaluation to
  a log. It works for any instance, so the same wrapper logs BLAKE2, a table of a random oracle
  or an oracle itself.
- `verifyTrace` is `verify` under `Hashes.logging`, with the log.

The security proofs read a forgery through its trace: a winning forgery is accepted by `verify`,
and the points of its trace are the hash values the forgery is checked against
(`verifyTrace_of_ofCache` and `verifyTrace_mem_cache` in `BonsaiProof/StandardModel/Bridge.lean`).
The executable `tracedump` runs key generation and signing under `Hashes.logging` and prints every
call, for the check that the Rust signer makes the hash calls of the specification.
-/

namespace BonsaiSpec.Scheme

variable {m : Type → Type} [Monad m]

/-- One evaluation of a primitive and its result. -/
structure Query where
  point : Point
  out : point.Out

/-- The primitives of `H` in a monad that also appends each evaluation to a log. -/
def Hashes.logging (H : Hashes m) : Hashes (StateT (Array Query) m) where
  query point := do
    let out ← H.query point
    modify (·.push ⟨point, out⟩)
    return out

/-- `verify`, with every evaluation of a primitive that it made, in order. -/
def verifyTrace (H : Hashes m) (pk ctx M sig : Bytes) : m (Bool × Array Query) :=
  (verify H.logging pk ctx M sig).run #[]

end BonsaiSpec.Scheme
