/-!
# Counter search

The search for the smallest counter that an attempt accepts.

Source: spec section 5 (steps 1 and 3).

Signing searches the counters 0 to 2^32 − 1 in order twice: for the randomizer (step 1,
`findRandomizer` in `Sign.lean`) and for the counter of each one-time signature (step 3,
`otsCounter` in `Wots.lean`). Both are `smallestCounter` with an attempt of their own. The search
names no hash: `attempt c` says whether the counter `c` is accepted and, if so, with what result.
An exhausted search gives `none`.

**Why the smallest counter.** A verifier accepts any counter that qualifies, but a signer must
use the smallest (spec section 5, "One counter per one-time key"). Each one-time key always signs
the same node, so with the smallest counter it releases one set of digits however many
signatures pass through it (OTS2: `otsCounter_eq_some` and `signDetail_release_unique` in
`BonsaiProof/Scheme/OneTimeUse.lean`). Under a key that has released two digit sets, a one-time
signature can be forged in about 2^62 hash trials (median). For the randomizer, the first
accepted counter makes signing deterministic. The upward search from 0 is part of the
definition, so every signer that computes `sign` follows the rule, and so does the signing
oracle of the security games, which is `sign` (`BonsaiSpec/Security/Assumptions.lean`).

**Exhaustion.** `smallestCounter` tries the counters 0 to 2^32 − 1 (`searchFrom` with fuel
2^32) and gives `none` if none is accepted. Spec section 5 ends signing without a signature in
that case, and `sign` returns `.error .counterExhausted` (`Sign.lean`). A one-time counter search
takes about 4,141 trials on average, and the randomizer search of a regular key about 512, so an
exhausted search has a negligible probability. The release statements still count it, in the
term `2 / 2^1496310` of their lower-order term (`BonsaiSpec/Security/Statements.lean`).

The standard-model notions use the same search: `Notions.smallest` is the selection of the notion
S-TCR(Prop), and the ITSR oracle draws randomizers with it (`BonsaiSpec/Security/Notions.lean`).
-/

namespace BonsaiSpec.Scheme

variable {m : Type → Type} [Monad m]

/-- The first counter among `c, c + 1, …` for which `attempt` gives a result, trying at most
`fuel` counters. -/
def searchFrom {α : Type} (attempt : UInt32 → m (Option α)) :
    (fuel : Nat) → (c : UInt32) → m (Option (UInt32 × α))
  | 0, _ => pure none
  | fuel + 1, c => do
    match ← attempt c with
    | some result => return some (c, result)
    | none => searchFrom attempt fuel (c + 1)

/-- The smallest counter from 0 to 2^32 − 1 for which `attempt` gives a result, with that result.
`none` if no counter does: the search is exhausted. -/
def smallestCounter {α : Type} (attempt : UInt32 → m (Option α)) : m (Option (UInt32 × α)) :=
  searchFrom attempt (2 ^ 32) 0

end BonsaiSpec.Scheme
