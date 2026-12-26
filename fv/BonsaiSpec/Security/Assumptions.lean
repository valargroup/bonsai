import BonsaiSpec.Scheme.Params

/-!
# Assumptions

Everything that the release theorems on security assume, in one list, with the place where each
assumption is stated. The one assumption that is a premise about the signer, the signing budget,
is defined here for standard Bonsai. The Lite statements give their budgets explicitly.

A release theorem (`BonsaiProof/Theorems.lean`) has no hypotheses of its own: the command
`#release` of `Audit.lean` rejects a theorem whose type is an implication, and one that depends on
an axiom other than `propext`, `Classical.choice` and `Quot.sound`. So what a release theorem
assumes is what the definitions in its statement say, and a reviewer finds all of it by reading
those definitions. This file is the index to them.

| Assumption | Kind | Stated in |
| --- | --- | --- |
| A-ROM: BLAKE2 at each personalization and key is a random oracle | model | `BonsaiSpec/Security/Oracle.lean` |
| B6-C: the two compression functions are random functions | model | `BonsaiSpec/Security/Compression.lean` |
| at most `q` hash queries and `qs` signing queries with a valid context | premise | `BonsaiSpec/Security/Games.lean` |
| standard signing budget `qs ≤ signingBudget mode` | premise | this file |
| Lite compression and signing costs, including `qs ≤ budget` | premise | `BonsaiSpec/Security/CompressionScheme.lean` |
| smallest qualifying counter | by construction | `BonsaiSpec/Security/Games.lean` |
| one key, with a public seed of its own | by construction | `BonsaiSpec/Security/Games.lean` |

## Bonsai Lite

Lite uses B6-C, with the same single-key and smallest-counter conventions as standard
Bonsai. `Security/Lite.lean` instantiates `ByteScheme.experiment` with `Profile.lite`.
`ByteScheme.QueryBound` counts repeated compressions and final verification in `q`,
and uses the same context and length limits as `Compression.Adversary.QueryBound`.
`ByteScheme.SecurityLevelC` takes the signing budget as an argument. Across all contexts,
the regular and custody limits are 100,000 and 1,000,000 for the target releases, or
158,881 and 1,732,869 for the 140-bit releases. Each is a separate claim about a single
key's entire history. These results concern the specification only.

## Standard Bonsai

**The three kinds, and how each enters a statement.**

- A *model* is a choice of definition, not a hypothesis in Lean. The experiment is run with ideal
  hash functions, and the theorem is about that experiment. Whether BLAKE2 behaves like the
  ideal functions is the assumption, and no theorem here addresses it.
  - A-ROM enters through `Games.advantage`, which answers the hash queries with a lazily sampled
    random oracle. The statements `CustodyBound` and `RegularBound` use it.
  - B6-C enters through `Compression.advantage`, which answers compression queries in the same
    way. The statements `CustodyBoundC` and `RegularBoundC` use it in place of A-ROM. It assumes
    less: it keeps the block structure of BLAKE2 and idealizes only the compression function.
- A *premise* is a hypothesis inside the statement. `Statements.Bound` is a statement about every
  adversary within the resources `q` and `qs`, for `qs` within the signing budget.
  - The resources are `Adversary.QueryBound A q qs`. The cost convention, that `q` includes the hash
    queries that verify the forgery, is part of that definition (`BonsaiSpec/Security/Games.lean`).
    So is what `qs` counts: the signing queries with a valid context, one of at most 255 bytes. A
    signing query with a longer context is refused and is free, since the signer answers it
    without hashing and the answer is the same for every key.
    In the compression model the cost counts compressions, and the message with its context of
    each signing query has fewer than `2^64` bytes (`Compression.Adversary.QueryBound`).
  - The signing budget is `qs ≤ signingBudget mode`, in `Statements.Bound`,
    `Statements.LowerOrder` and `Compression.BoundC`.
- A property that holds *by construction* is neither. The experiment `Games.experiment` is
  written so that it holds, and the theorem says nothing about a deployment in which it fails.
  It is listed here because a deployed key must have it for the theorem to speak about that key.
  - The signing oracle of the experiment is `Scheme.sign`, which takes the smallest qualifying
    counters.
  - The experiment has one key, and samples `K` and the public seed `S` uniformly and
    independently.

Completeness (`Statements.Completeness`) assumes none of these: it holds for every hash family.
Its one premise is on the input: the context has at most 255 bytes, the contexts that the scheme
signs.

### The requirements on standard signers

The last three rows are requirements on the signer that no verifier can check: a signer that
breaks one still produces signatures that verify.

- **Signing budget** (spec section 5). The key makes at most `2^21` signatures in regular mode and
  `2^28` in custody mode, over all contexts. In the statements this is the premise
  `qs ≤ signingBudget mode` on the number `qs` of signing queries with a valid context, one of
  at most 255 bytes. A request with a longer context is refused without a signature and without
  a hash, and uses none of the budget. A deployment must enforce the budget.
- **Smallest qualifying counter.** The signing oracle of the experiment is the specification's
  `sign`, which takes the smallest accepted counter for the randomizer and for each one-time key
  (`Scheme.smallestCounter`). A deployed signer has the property when it computes `Scheme.sign`: for
  the Rust signer this is the signer refinement (`fv/Refinement/`).
- **One public seed per key.** The experiment has one key and samples its public seed `S`
  uniformly, independently of `K`. The statements say nothing about several keys that share a
  seed, and a deployment must give each key a fresh uniform `S`.

The budget is a premise and the other two are not, because the budget is a number that the
statement can bound, while the other two are properties of the program that answers signing
queries and of the way the key is drawn. Writing them as hypotheses would need an experiment with
an arbitrary signer or several keys, and the experiment with the specification's signer and one
key is the smaller definition to review.

**Why each matters.**

- Every signature reveals FORS secrets at one position, and a forger needs a fresh digest whose
  eighteen leaves are already revealed. The chance of that grows quickly with the number of
  signatures, and the bound of the release statements holds only up to the budget: spec
  section 5 gives a forger's chance per guess, averaged over keys, of about 2^-162.8 for a
  regular key at 2^21 signatures and 2^-163.5 for a custody key at 2^28. Nothing in a signature
  shows how many signatures its key has made, and the reference signer keeps no count, so the
  budget is a premise of the theorem and a duty of whoever operates the key.
- A one-time key that releases two digit sets can be forged in about 2^62 hash trials (median) (spec
  section 5, `BonsaiSpec/Scheme/Counter.lean`). The verifier accepts any qualifying counter, so only
  the signer's computation keeps the rule. The Rust signer is proven to compute `Scheme.sign` with
  BLAKE2 (`fv/Refinement/`), counter search included.
- The address in a hash input names a place within a key but not the key, so keys that share a
  public seed share every hash function and pool their second-preimage targets (spec section 4).
  The statements are single-key statements; they make no claim about keys with a shared seed.
-/

namespace BonsaiSpec.Security

open Scheme

/-- The signing budget of a key mode (spec section 5): the largest number of signatures that a
key of the mode may make. The security statements assume `qs ≤ signingBudget mode` for the number
`qs` of signing queries with a valid context, one of at most 255 bytes. -/
def signingBudget : Mode → Nat
  | .regular => 2 ^ 21
  | .custody => 2 ^ 28

end BonsaiSpec.Security
