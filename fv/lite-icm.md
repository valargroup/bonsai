# Reading the Bonsai Lite ICM proof

The four [release statements](BonsaiProof/Theorems.lean) bound the probability
of a single-key EU-CMA forgery by $c q / 2^{144}$. The setup cost and additive
error in each statement are zero. The security level is $144-\log_2 c$ bits.

| Release theorem | Signing requests per key | Exact $c$ | Bits |
| --- | ---: | ---: | ---: |
| `lite_regular_releaseC` | 100,000 | 1629/256 | 141.33 |
| `lite_custody_releaseC` | 1,000,000 | 3215/512 | 141.35 |
| `lite_regular_140_releaseC` | 158,881 | 16 | 140 |
| `lite_custody_140_releaseC` | 1,732,869 | 16 | 140 |

## What a reviewer needs to trust

Read [the two parameter sets](BonsaiSpec/Scheme/Profile.lean), [the Lite
instance](BonsaiSpec/Security/Lite.lean) and [the experiment and resource
limits](BonsaiSpec/Security/CompressionScheme.lean) alongside the four
statements. [Audit.lean](Audit.lean) checks their types, lack of premises
outside the security definition and axiom dependencies. It accepts the
generic security predicate only when applied to the reviewed Lite scheme.

The model uses two independent ideal compression functions and retains
BLAKE2's block processing. A classical adaptive adversary sees the public
key, can ask for signatures and wins with an accepted signature for a fresh
context and message pair. The cost $q$ includes repeated compression calls
and verification of the output. The signing limit counts requests with
contexts of at most 255 bytes across the lifetime of the key. The framed
message must have fewer than $2^{64}$ bytes. The result concerns the Lean
specification. There is no Lite Rust refinement claim.

The profile gives the top layer separately because its root is the public
root. Each lower layer consumes the low bits of its input and passes the
remaining bits upward. Regular mode builds a smaller live subtree and
derives siblings above it. The byte experiment can also run the original
typed standard scheme. [StandardScheme.lean](BonsaiProof/Compression/StandardScheme.lean)
proves equivalence to the standard security statement for that adapter.
The standard releases keep their original typed signer and verifier.

## Where the constant comes from

A unit in the following table is $q/2^{144}$. Start at
[LiteRelease.estimate](BonsaiProof/Compression/LiteRelease.lean) and follow
its two private event bounds back to the real byte experiment. Each event
gets its own comparison. Adding these probabilities requires no independence
between events and no common simulation hypothesis.

| What a paid input can accomplish | Units |
| --- | ---: |
| Match an honest hash of a FORS root vector or a WOTS endpoint vector | 1 |
| Match a short public hash with a changed input | 1 |
| Hit the private function used for randomizers and derived siblings | 1 |
| Prepare an acceptable digest that a later signature uses | 2 |
| Guess the secret seed or one undisclosed FORS or WOTS start | 1 |
| Cover all FORS indices at one position | $u(n)/1024$ |
| All remaining full-width errors | $1/1024$ |

### One target at an address

Follow verification from the public root toward a leaf. If an input differs
but its output agrees with the honest output, the verifier has matched a
hash target. Otherwise the walk reaches a secret. A changed binary WOTS
digit vector of the same weight must have a zero where the honest vector
has a one. That zero asks for a chain start. An uncovered FORS index asks
for a start too. [LiteSplit](BonsaiProof/Compression/LiteSplit.lean)
turns these alternatives into witnesses on the actual verification trace.

A factor for every possible tree or chain would overwhelm the bound.
[ProfileInputs](BonsaiProof/Scheme/ProfileInputs.lean) proves that an
address determines the honest signed input. [ProfileTHits](BonsaiProof/Compression/ProfileTHits.lean)
uses this uniqueness to share a charge across both kinds of vector.
For shorter inputs [Resample](BonsaiProof/Compression/Resample.lean)
changes just the queried cell and proves the relevant honest observations
remain stable. [LiteParentHit](BonsaiProof/Compression/LiteParentHit.lean)
also handles a verifier computing a parent where a regular signer used a
derived sibling. There is no honest child pair to preserve at that address.

### A digest queried before signing

An adversary can ask for an outer digest, see the answer and only then
choose what to have signed. [LitePredecessor](BonsaiProof/Compression/LitePredecessor.lean)
shows that outside the full-width exceptions a paid point already fixes
at most one framed message. Completing a missing predecessor later would
require a full-width match. [LitePrfCost](BonsaiProof/Compression/LitePrfCost.lean)
accounts for replacing the keyed randomizers and siblings together with
one lazily sampled function.

Let $p$ be the acceptance probability of a fresh digest. A fresh paid
answer must pass this filter, which costs a factor $p$. Given an accepting
answer, [LiteFuture](BonsaiProof/Compression/LiteFuture.lean) bounds the
probability of selecting its particular randomizer by $2/(p\,2^{144})$.
The factors cancel. A message's search is either untouched or permanently
settled, including counter exhaustion. Repeating the request replays the
same result. [LiteCharge](BonsaiProof/Compression/LiteCharge.lean) charges
the first payment once across the adaptive conversation. The proof records
the selected digest even if a later stage of signing fails.

### Why adaptive disclosure still costs one guess

The signer can reveal some starts. The adversary is free to use them when
choosing the next input. [LiteReveal](BonsaiProof/Compression/LiteReveal.lean)
conservatively records which starts each request may reveal. The record
includes selected FORS leaves and zero WOTS digits at each layer.

[LiteProgram](BonsaiProof/Compression/LiteProgram.lean) swaps independent
uniform words into the secret cells and then into the public endpoint
cells indexed by those starts. Each swap is reversible and leaves its own
choice of addresses unchanged. This preserves the table distribution and
lets us vary hidden starts while keeping the public endpoints fixed.
[LiteAnswers](BonsaiProof/Compression/LiteAnswers.lean) proves that the
signer's reply depends only on the starts it may reveal.

[LiteDialogue](BonsaiProof/Compression/LiteDialogue.lean) tracks the
probability mass reaching each continuation. Before a hit, this weight can
depend on disclosed coordinates. A signing query enlarges that set.
The role and address of a paid input select at most one test, either
of the seed or of one still-hidden start. Averaging over that coordinate
costs $2^{-144}$ per query, even when the next query depends on every
previous answer. [LiteOpeningGame](BonsaiProof/Compression/LiteOpeningGame.lean)
transfers the estimate back to the original experiment.

## Varying the signing budget

[LiteCoverage](BonsaiProof/Compression/LiteCoverage.lean) regroups the
standard uniform 212-bit prefix into seventeen 10-bit indices, 12 top
bits, 9 bottom bits, 5 forced zeros and 16 unused bits. Counting the
forced zeros as part of the 26-bit position charges the filter once.
There are $L=2^{21}$ live positions for custody and $L=2^{17}$ for
regular, giving $p=2^{-5}$ and $p=2^{-9}$ respectively.

For $n$ signing requests, the shared adaptive FORS moment bound uses
Stirling numbers of the second kind, $S(17,j)$.

$$
B(n)=\frac{L}{2^{26}\,2^{170}}\sum_{j=0}^{17}S(17,j)(n/L)^j,\qquad
u(n)=\lceil 2^{154} B(n)\rceil,\qquad
c(n)=6+\frac{1+u(n)}{1024}.
$$

[LiteFrontier.security_curve](BonsaiProof/Compression/LiteFrontier.lean)
proves this bound for every $n\le 2^{21}$. At the target budgets Lean
computes $u=371$ for regular and $u=285$ for custody. For 140 bits we
need $c\le16$, equivalently $u\le10239$. Monotonicity and the exact
integer checks on either side of each crossing prove maximality **for
this formula**. A sharper proof could certify larger budgets.

Run `python3 scripts/lite_frontier.py` from `fv/` to reproduce the arithmetic.
`--budget` accepts additional signing limits and `--mermaid` prints the
two PR charts. Python rounds only the displayed bit levels. The release
proofs check the rational coefficients in Lean independently of the script.
