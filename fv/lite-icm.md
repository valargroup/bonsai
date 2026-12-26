# A proposed ICM proof for Bonsai Lite

**Status.** Lean proves the implication from `HasComparison` to the following
single-key EU-CMA bounds. The construction of that comparison below is a
proof sketch for review. Its existence is open in Lean. Neither row is a
released security level or an approved usage limit.

| Mode | Proposed signing limit | Advantage target | Bits if proved |
| --- | ---: | ---: | ---: |
| Custody | 1,000,000 | $(1167/512)q/2^{144}$ | 142.81 |
| Regular | 100,000 | $(605/256)q/2^{144}$ | 142.76 |

Here $q$ counts the adversary's compression calls and the calls verifying its
output, including repetitions. The [game](BonsaiSpec/Security/CompressionScheme.lean) counts
requests with valid contexts toward $q_s$ and requires each such framed message
to have length below $2^{64}$. The signing limits above are choices for this
calculation. The signer can revisit a position. The [Lean statements](BonsaiProof/Theorems.lean) quantify
over all adversaries satisfying these query bounds.

## Choosing a Lite signing budget

The two modes have fixed numbers of live positions, $L=2^{21}$ for
custody and $L=2^{17}$ for regular. The signer can revisit a position.
The number of requests $n$ therefore varies independently of $L$.
More requests make it easier for the selected FORS leaves to be covered
by earlier signatures. That is why the curve drops so steeply at large
budgets. At small budgets the two other query charges dominate.

| Lite mode | Signing target | Last count at 140 bits | Coverage units at target |
| --- | ---: | ---: | ---: |
| Custody | 1,000,000 | 1,818,652 | 285 |
| Regular | 100,000 | 166,082 | 371 |

These thresholds apply to this conditional calculation. Both targets
leave room for thirteen extra guesses per paid query at the 140-bit
floor. The actual cost of the outstanding proof steps remains open.
The two base guesses alone cost one bit, so even a tiny signing budget
cannot certify 144 bits with this coefficient.

### Reading and checking the curve

The [coverage lemma](BonsaiProof/Compression/LiteCoverage.lean) uses
the existing Poisson moment $B(n)=\mathrm{coverageBound}(17,1024,L,2^{26},n)$.
It already includes the five grind bits. Let $u(n)=\lceil 2^{154} B(n)\rceil$.
At additional cost $e$ in units of $q/2^{144}$, the coefficient and the
corresponding bit level are

$$
c(n,e)=2+\frac{1+u(n)}{1024}+e,\qquad b(n,e)=144-\log_2 c(n,e).
$$

The PR charts use $e=0$. Rounding coverage upwards in units of $2^{-154}$
keeps the 140-bit test exact for this calculation. At $e=0$ it reduces
to $u(n)\le 14335$. [LiteFrontier](BonsaiProof/Compression/LiteFrontier.lean)
checks each crossing and its successor by rational arithmetic.
Monotonicity gives the result for **all** integer budgets.

The theorem `security_curve` uses one `HasComparisonAt mode limit`
hypothesis for all smaller budgets. Increasing the limit requires a new
comparison. The alternative `security_of_cases` accepts a separate
allowance for each additional estimate. The standard statements are unchanged.

Run from `fv/` to print the sweep, test different budgets or generate
the two charts for the PR description.

```sh
python3 scripts/lite_frontier.py
python3 scripts/lite_frontier.py --extra 13 --budget 1000000 100000
python3 scripts/lite_frontier.py --mermaid
```

### How the local search invariant scales

[LiteSearch](BonsaiProof/Compression/LiteSearch.lean) proves two separate
bounds for the executable randomizer search. Every attempt can add one
fresh digest point. Only an accepted attempt can add a kept tag, and
the search stops there. Exhaustion adds no tag. A subsequent failure
to sign the selected node cannot refund that selection.

For $q$ paid queries and $n$ signing requests, `SearchBudget` tracks at
most $q+n\cdot2^{32}$ digest points and $n$ kept tags. Its local rules
cover paid queries, honest computations outside the digest class and a
whole search on a valid framed message. The same BLAKE2b lemma separates
the standard 104-byte and Lite 100-byte outer calls from unrelated hashes.
[ProfileSearch](BonsaiProof/Compression/ProfileSearch.lean) extends the
count to a complete Lite signing request. It also proves that key generation
leaves both counters at zero. After selection, every FORS
or WOTS operation either uses BLAKE2s, has a key block, or starts with
a full seed block. None can make a final BLAKE2b call at 100 bytes.
The same lemma applies to the 104-byte class of the standard profile.
[LiteRecord](BonsaiProof/Compression/LiteRecord.lean) propagates these
two budgets through the adaptive loop and final verification. It works
both on the lazy cache and at each fixed table.

## What Lean proves along the shared route

The [release statements](BonsaiProof/Theorems.lean) are the place to compare
modes. Standard Bonsai still has coefficients $5/2$ and $41/16$ relative to $2^{160}$,
with signing limits $2^{28}$ and $2^{21}$. The two proposed Lite statements
use the same byte-game predicate with an 18-byte node and the proposed
limits above. Only the Lite statements have a comparison hypothesis.
[Audit](Audit.lean) checks the original standard statements with the
release gate and prints the dependencies of the new lemmas separately.

### One table, two access records

Suppose the proof computes the root of a tree that the signer never visits.
The answers must agree if verification later visits it. Marking those calls
as honest in the game would change which queries count towards coverage.

[OwnedTables](BonsaiProof/Compression/OwnedTables.lean) proves that sampling
a full table first gives the same joint law of the win bit and the real
first-access record. At a fixed table, `precompute_real` generates one key,
saves the key-generation record, computes auxiliary targets and resumes the
real program with the saved record. The outer record sees all these calls.
The inner record sees only real calls. The theorem preserves the entire
inner result even when planting uses its own coins. This justifies changing
the order of ordinary lookups. Replacing seeded values with independent
ones still needs its own proof.

[Transcript](BonsaiProof/Compression/Transcript.lean) keeps the generated
key, submitted bytes, verification decision and signing log. Projecting to
the win bit recovers the original game together with its cache. The same
query-budget lemma counts direct and verification calls in both versions.

### Read verification backwards

[ProfileExtraction](BonsaiProof/Scheme/ProfileExtraction.lean) records the
layer, position index and byte offset at each iteration. The positions
and offsets advance independently of the recovered node. This lets us
read the very same signature from the public root downwards using the
existing Merkle, pruned-tree, hypertree and FORS lemmas.
[ProfileHonest](BonsaiProof/Scheme/ProfileHonest.lean) links the honest
roots to one another and to the generated key. The index argument only
needs each full layer height to be below 32. The clean FORS case passes
the signer's slice check in either mode.

The one-time leaf is the point where the profiles need different proofs.
[LiteBinary](BonsaiProof/Compression/LiteBinary.lean) reduces the executable
loop to zero or one steps. A changed leaf input gives a T witness, a G
match on distinct nodes or a hidden chain with a supplied start or another
preimage. The honest digest comes from the first qualifying counter.
Exhaustion leaves all starts hidden.

[LiteWin](BonsaiProof/Compression/LiteWin.lean) applies these lemmas to
the real game. Its `Remaining` event contains no win bit.
[LiteHistory](BonsaiProof/Compression/LiteHistory.lean) computes each
request's selected digest at the same table, even if a later signing
step failed. Outside coverage, either a history check failed or some
FORS endpoint was never selected. The address determines the position,
tree number and index by `endpoint_fields`. In the genuine FORS
case the signature then supplies that missing secret. The history length is already bounded. It remains to explain the
two possible failures of first ownership.

### Why first ownership matters

Suppose the adversary computes an outer digest, then asks for a signature
whose search encounters that exact input. The cache records the first
caller. The signer can use the digest without adding it to honest history.
Conversely the candidate may reuse a point the signer computed earlier.

[FixedTrace](BonsaiProof/Compression/FixedTrace.lean) proves that a
deterministic subcomputation can be replayed against the final cache.
[LiteDigestTrace](BonsaiProof/Compression/LiteDigestTrace.lean) uses this
to recover each selected digest and the candidate's digest. The first
ownership failure above yields a specific prepared point. For the second,
[LiteOrigin](BonsaiProof/Compression/LiteOrigin.lean) finds the exact
signing trial, including rejected trials. The outer block determines the
randomizer and inner digest. Freshness forces the two framed messages
to differ, yet their inner hashes at the same public key and randomizer
agree. Both computations are in the real cache. The shared BLAKE2b
injectivity lemma therefore implies the standard event `Bad512`.

[ProfileB](BonsaiProof/Compression/ProfileB.lean) counts long-hash
compressions by vector length and layer height. A pruned subtree can
charge a single derived sibling to its missing leaves. Short hashes cost
zero in this count. [LiteWide](BonsaiProof/Compression/LiteWide.lean)
proves that the real BLAKE2b log has at most $2^{144}$ entries for
$n\le 2^{21}$ and $q+2^{116}\le 2^{143}$. The standard bound of
$(3N^2+N)/2^{512}$ at this log length gives at most $2^{-222}$.

### Why revisiting a key gives a single target

[ProfileInputs](BonsaiProof/Scheme/ProfileInputs.lean) proves that the
address fixes the node signed by a WOTS key. At the bottom, the FORS
roots ignore the choice of leaves opened. Higher up, equal positions
imply equal tree numbers below. The result applies to both profiles.
[LiteTargets](BonsaiProof/Compression/LiteTargets.lean) uses the first
accepted digit digest at that node. Every visit therefore reveals the
same subset of starts, or none if the counter exhausts. A match with a
later qualifying digest would be too weak for this argument.
[ProfileCommit](BonsaiProof/Compression/ProfileCommit.lean) also proves
uniqueness of the two honest T vectors at a fixed table.

### Charge both T lengths once

A T final alone does not identify the address. Follow its predecessors in
the partial cache back to the seed block. The shared proof uses the
non-wrapping 128-bit counter in place of the old nine-block limit.
Zero-extending an 18-byte seed to name the same padded seed block leaves
every compression input unchanged. The output still has 18 bytes.

[ProfileT](BonsaiProof/Compression/ProfileT.lean) checks the two input
lengths for each profile. For a fixed target per address, a changed vector
at either length costs at most one node guess per paid query in total.
[ProfileTarget](BonsaiProof/Compression/ProfileTarget.lean) applies this
to the byte experiment. With node width $w$ bytes and an outer log of
at most $L$ BLAKE2b entries the bound is
$q/2^{8w} + (2L^2+L)/2^{512}$.

[ProfilePlant](BonsaiProof/Compression/ProfilePlant.lean) computes both
targets for every position before play. This is a proof device. It needs
no prediction about future signing requests and costs fewer than $2^{72}$
additional BLAKE2b calls. The number of short hashes in this private
computation does not enter the T bound. [ProfileLog](BonsaiProof/Compression/ProfileLog.lean)
includes key generation, private computation, adaptive signing and paid calls
in the bound on the outer log.

[ProfileHonestT](BonsaiProof/Compression/ProfileHonestT.lean) checks that
every honest T call uses the prescribed vector. Changing which paths are
opened never changes the roots. [ProfileAdaptiveT](BonsaiProof/Compression/ProfileAdaptiveT.lean)
carries this fact through the adaptive game. Projecting away the inner
record preserves both the program's answer and the outer cache.

[ProfileVisits](BonsaiProof/Compression/ProfileVisits.lean) follows the
verifier in the opposite direction. The first $j$ layers of the extracted
climb determine the input passed to layer $j$ in the byte loop. This gives
an actual interval of the verification for each call used in extraction.
All its cache entries persist to the end of the run.
[ProfileTHits](BonsaiProof/Compression/ProfileTHits.lean) then applies the
shared bound to both T roles at once.

### Charging F, H and G by resampling

Fix the key inputs and the complete compression table. The signer is
now deterministic. [ProfilePaid](BonsaiProof/Compression/ProfilePaid.lean)
replaces it by its answers and keeps a separate trace of the direct
and verification queries. The resulting transcript, including its
signing log, has exactly the same distribution as before.

Focus on one candidate input $x$. Suppose the answer there matches the
target. If changing that answer leaves all honest answers unchanged,
then the probability of visiting $x$ is unchanged too. The adversary
can still change every decision after its first visit. Replacing one
uniform table entry with an independent uniform answer preserves the
table law. If the target persists under this replacement and is unique,
then at most a $2^{-144}$ fraction of replacements can match.
[Resample](BonsaiProof/Compression/Resample.lean) sums the visit
probabilities over inputs. This costs at most $q$ visits in expectation.
[LitePublic](BonsaiProof/Compression/LitePublic.lean) packages the two
local checks, uniqueness and stability.

* At F the verifier supplied a different input. The honest input is
  always the derived start, for both WOTS and FORS.
* At G the verifier signed a different node. Even the rejected trials
  of an honest search use the original node. The
  [signing-loop lemma](BonsaiProof/Compression/ProfileStable.lean)
  carries this condition from the FORS key through each layer.
* At H every computed parent has one ordered pair of children.
  [TreeStable](BonsaiProof/Compression/TreeStable.lean) proves that
  agreeing on these pairs preserves every path and root. At a pruned
  sibling the verifier computes an H output where the signer derives
  the value privately. There is no honest child pair to protect there.

The final counter identifies the role before sampling. All three roles
therefore share one charge of $q/2^{144}$. The argument also works for
a cache hit. Only the first visit enters the probability estimate.

### How the estimates compose

[LiteReduction](BonsaiProof/Compression/LiteReduction.lean) removes coverage
and full-width exceptions on the real record first.
[LiteShort](BonsaiProof/Compression/LiteShort.lean) removes T matches using
the extended record. [LiteParentHit](BonsaiProof/Compression/LiteParentHit.lean)
removes all short-hash matches. Its unconditional `advantage_le_private`
bounds the real advantage in the middle query range by

$$
q u(n) / 2^{154} + 2 q/2^{144} + \Pr[\text{PrivateEvent}] + 2 \cdot 2^{-222}.
$$

Each record contributes one wide error. The remaining probability averages
the actual transcript over complete tables. A signer can select an earlier
paid point, or the verifier can supply a start that the signing history
never released. A bit level requires a bound on both events. The two
public charges already spend two units. Adding separate estimates for
private events will require a larger coefficient unless the proof also
transfers query counts across the comparisons.

[LiteMaster](BonsaiProof/Compression/LiteMaster.lean) handles the shared
master key using the standard proof's hidden BLAKE2b chains. The two
derivations start with the same 36-byte key. The role byte makes their
final points distinct. In the deferred game the two final answers are
independent, and truncating each answer gives a uniform 18-byte value.
[LiteExpand](BonsaiProof/Compression/LiteExpand.lean) applies the comparison
after the parameter hash and before building the top tree.

To use this comparison for a prepared digest we need to recognize the
event using only the output and the paid first samples.
[LiteReceipt](BonsaiProof/Compression/LiteReceipt.lean) keeps the inner
digest alongside the chosen randomizer and digest. Erasing this extra
field recovers the original signing computation, including failures.
[LiteMonitor](BonsaiProof/Compression/LiteMonitor.lean) proves the same
erasure property across adaptive requests. This avoids making any extra
hash query that could change the first owner.

The resulting [advantage_le_expanded](BonsaiProof/Compression/LitePrivate.lean)
replaces the prepared part with its probability after key expansion plus
at most $q/2^{288}+2^{-157}$. The opening event still uses the original
keys. The two probabilities are in different experiments.

[OwnedKey](BonsaiProof/Compression/OwnedKey.lean) treats both uses of
the 18-byte PRF key as a single lazy function indexed by role and message.
[LitePrf](BonsaiProof/Compression/LitePrf.lean) shows that using the real
key in this program gives exactly the preceding prepared event.
[LitePrfCost](BonsaiProof/Compression/LitePrfCost.lean) proves the cost of
replacing this function. A public hash starts at an unkeyed IV, and
every later block uses a previous answer. Thus an honest block can only
test the PRF key if an answer hit a keyed IV. The full-width error
accounts for this possibility.

### Charging a prepared point only once

[LitePreparedGame](BonsaiProof/Compression/LitePreparedGame.lean) closes
the prepared-digest estimate. The adversary may wait to see an answer
before deciding whether to request the corresponding message.

1. [LitePredecessor](BonsaiProof/Compression/LitePredecessor.lean)
   reads the public cache at payment. Outside the wide failures, a
   matching inner hash at the end must already be readable here. A
   fresh intermediate answer cannot complete an old chain or fill in
   the inner digest stored at the end of a Lite outer block. Thus the
   paid input identifies at most one framed message.
2. [LiteReady](BonsaiProof/Compression/LiteReady.lean) tracks each
   message separately. Its counters are all fresh or its search
   result is fixed under every extension of the caches, including
   exhaustion. A fixed success already has its outer point in the
   cache, so a fresh payment cannot create another chance to select it.
3. [LiteFuture](BonsaiProof/Compression/LiteFuture.lean) follows the
   adaptive conversation up to the first request for this message.
   If the acceptance probability is $p$, the stopping bound for its
   search is $2/(p\,2^{144})$ for the specified randomizer. A rejected
   paid answer cannot be selected. [LitePayment](BonsaiProof/Compression/LitePayment.lean)
   averages over the fresh answer, cancelling $p$.
4. [LiteCharge](BonsaiProof/Compression/LiteCharge.lean) splits at the
   first paid sample. A cache hit, a signing request and an ordinary
   random draw cannot create a new paid point. The sum including
   verification is at most $2q/2^{144}$ plus $2^{-221}$ for wide failures.

For $q\le 2^{142}$ and $n\le 2^{21}$, `advantage_le_opening` now
bounds actual advantage by the coverage term, $5q/2^{144}$, the real
opening probability, and $q/2^{288}+2^{-157}+3\cdot 2^{-222}+2^{-221}$.
The five units come from two public estimates, one private function
comparison and two for prepared points. This additive proof uses a
different coefficient from the proposed joint calculation above.

The lemma `security_of_cases` needs an estimate
of at most $(2+e)q/2^{144}+2^{-154}$ for `Remaining`, averaged over tables
in the middle query range. It then gives a security level of
$144-\log_2(c+e)$ bits at the chosen signing budget, where $c=c(n,0)$
or a proved upper bound on that coefficient. The nonnegative allowance $e$
lets separate comparisons spend their own query budgets. The draft joint
comparison gives the original coefficients via `security_of_uncovered`
with $e=0$. Neither estimate has been discharged for Lite.

## What changes from the standard proof

The [standard release](BonsaiProof/Compression/Release.lean) applies the
standard-model reduction to a random compression table, then relates separate
experiments for hidden WOTS steps and FORS openings to counts in the same game.
The byte layout, three explicitly traversed layers and two-block digit hash enter
well before the coefficient calculation. Changing the denominator there cannot
transfer its security theorem.

For Lite the only WOTS step is from a secret start to a public endpoint.
This is also the structure of a FORS leaf. We can try to simulate both with
one rule for opening secrets. This eliminates the need to transfer counts
between two hidden-input experiments. The other useful simplification is that
the entire digit input fits in one compression.

| Input | Final counter | How to recognize the target |
| --- | ---: | --- |
| G | 62 | Seed and address in the only block, personalized IV |
| F, including secret derivation | 104 | Address and 18 bytes after the public seed block |
| H | 122 | Address and 36 bytes after the public seed block |
| D | 100 | Randomizer, public seed and inner digest in one personalized BLAKE2b block |
| FORS T | 456 | Public BLAKE2b chain over seed block, address and 17 roots |
| WOTS T | 2742 | Public BLAKE2b chain over seed block, address and 144 endpoints |

F and H use a single fixed seed state. No argument here requires collision
resistance of arbitrary 256-bit intermediate states. The two T rows need
the provenance of the whole chain. Their counters alone do not identify an
address. See [the short-block identities](BonsaiProof/Compression/LiteBlocks.lean).

## The joint execution to construct

Write $N=2^{144}$ and $p=2^{-5}$ for custody or $2^{-9}$ for regular. It
suffices to treat $2\le q$ and $q+2^{116}\le N/2$. Below that range the
inner and outer digest calls alone exceed the verification budget. Above
it each proposed bound exceeds one.

Run the real program and a simulator with the same adversary coins. The
simulator may precompute every *live* tree, including the FORS instances
and lower trees that the real signer might never use. All random choices
are finite. The comparison must keep two records separate.

* The **real record** stores first access in the order of the actual game.
  Its distribution must be exactly [`run scheme mode A`](BonsaiProof/Compression/SchemeGame.lean).
  Prematurely marking a message digest honest would invalidate coverage.
* The **simulator record** stores commitments to future answers. If a
  comparison fails, continue each experiment with its own correct
  transition law. Account for probabilities on the unconditional simulator
  run, including continuations after secret guesses. Conditioning on no
  earlier guess would bias the remaining secret.

One way to justify precomputation is to start with complete random tables
and reveal their entries in a different order. For an input not seen in
that order, the answer is an independent full chaining value. For a repeat,
use the stored value, including all bytes beyond the truncated node. A proof
by deferred sampling has to recover the real marginal even on runs where the
two records differ.

### Public and private BLAKE2b computations

Keep a public compression table and a dictionary of reachable prefixes from
the public initial states. The dictionary includes the seed block for T,
the parameter block hash, the personalized inner hash I and the one-block
outer hash D. Record the full 512-bit outputs. A final of I identifies the
randomizer, public key and framed message that produced it. The framing
is injective. A final of T identifies the address and the vector supplied
to T. To read a chain, trace nonfinal predecessors to the initial state,
check counters and padding, and recover the last block length. Even when
a query counter wraps, the predecessor count fixes the number of full
blocks and the last block length is unique in its allowed interval.

Use separate private prefix trees for the master key, randomizer and
derived siblings. The master key is 36 bytes. Its two role messages use
one key block and distinct final inputs. Their first 18 output bytes
give independent seed and PRF key. The PRF uses different initial states
for randomizers and siblings. Memoize full outputs by message, including
repeated framed messages and counters. Expose a real private entry to
a public query only in the real game. A public query at a private key
block guesses the master key or the PRF key. Their lengths and the
personalizations distinguish the three cases. The chance of the guess at
one slot in the simulator is at most $1/N$.

For the remaining BLAKE2b exceptions, use a separate list of full-width
tests. Include the following comparisons.

1. A fresh output equals a previous output of another input or a relevant
   initial state.
2. A new output equals an earlier chaining input, or an I digest already
   supplied in a D block. This covers chains built backwards and D queries
   that precede their I computation.
3. A public chaining input guesses a still-private nonfinal state. Keep
   these states private even after a prefix of a final output is released.

In the first two cases fix the comparison value before the new draw.
In the third case use the private prefix tree indexed by strings, whose
internal labels are independent of the public simulation. Never test
against a previously **public** state merely because a public query
legitimately continues its chain. On the complement of these tests the
public predecessor relation is unique and cannot acquire new predecessors
retroactively. A public query to a private continuation requires a key
guess or a full-width test. A query at an unrelated IV that uses a valid
public predecessor still has the same unique public path if it is reachable.

For sizing, there are at most $2^{21}$ live FORS instances and fewer than
$2^{22}$ live one-time keys. The T chains have at most 22 compressions each.
Public setup, all those T calls and sibling derivations fit in $2^{40}$
BLAKE2b calls. One signing attempt uses the keyed message hash, I and D,
together fewer than $2^{60}$ BLAKE2b calls by the framed length limit.
Throughout the 140-bit region both budgets are below $2^{21}$,
so even $2^{32}$ attempts per request fit with setup inside $2^{116}$.
This particular estimate of total BLAKE2b work would need revisiting
for the largest hypothetical budgets in the sweep. The digit searches use only BLAKE2s. The remaining calls are
included in $q$. Thus fewer than $2^{144}$ full-width samples suffice
and each has fewer than $2^{146}$ possible comparison partners, including
previous inputs, outputs, IVs and D fields. Index the tests by creation
order and pad absent tests with false. Each fixed test costs at most
$2^{-512}$. This leaves $2^{-222}$ for their union.

### One rule for WOTS and FORS

At each secret address choose a uniform 18-byte start and an independent
full BLAKE2s answer for its endpoint. At the secret-derivation address
the start is the prefix of the F answer under the secret seed. At the
chain or FORS-leaf address the endpoint is the prefix of the F answer
on that start. These are distinct addresses. Simulate secret derivation
privately. A public request at the correct seed input is a guess.
Before opening a start, answer public endpoint queries from an ordinary
independent table. A query at the actual hidden input is a guess, whether
or not its answer matches the endpoint. At opening, install the full
endpoint answer at the start. A conflict there requires an earlier guess.
On conflict, retain the old answer and set a sticky failure flag. This
is the rule of [`openStep`](BonsaiProof/Compression/HiddenOpen.lean).

This construction lets us sample each unreleased start at its first
opening or at the end. No endpoint, parent, root or digit choice in
the simulator depends on the unreleased start. Before opening, any
particular query to its address guesses it with probability $1/N$.
A different input producing the required endpoint is a target hit.

Compute the live public tree bottom up with those endpoints, including
the derived siblings. For every one-time key compute the first qualifying
G output on its unique honest node, if any. Store rejected answers too.
There is only one honest node at a bottom key because the FORS roots are
fixed, and only one at a top key because the lower root is fixed. Repeated
signatures therefore release the same subset of WOTS starts. Only open
starts actually returned in a successful signature. A failed search
releases none. FORS starts open at the selected leaves of successful
signatures.

At a fresh paid query the address or unique public prefix fixes at most
one target before the answer is drawn. At an H address that is a derived
sibling, the target is the sibling itself and there is no computed honest
parent there. At G only an input signing a different node needs a hit
against the fixed qualifying digest. Such an input was absent from the
honest search. At T the final of a different vector cannot be the same
compression input off the full-width exceptions. Charge a repeat at its
first sample. The chance of a fresh target hit is at most $1/N$.

[LiteOpen](BonsaiProof/Compression/LiteOpen.lean) instantiates the existing
[`HiddenOpenDefer`](BonsaiProof/Compression/HiddenOpenDefer.lean) proof with
one index type containing both endpoint families. It proves the probability
of an opening failure is bounded by the expected number of logged endpoint
queries divided by $N$. This holds for every program using the interface.

[LiteSeed](BonsaiProof/Compression/LiteSeed.lean) compares starts derived
from one uniform seed with an independent lazy table, charging the expected
number of public seed tests divided by $N$. The challenge for a hidden start
can populate its cell before an ordinary query. Such a guess is a cache hit.
[LiteHidden](BonsaiProof/Compression/LiteHidden.lean) keeps the complete
query transcript for the event and proves that at most $q$ ordinary endpoint
calls give probability at most $q/N$ in the independent-start experiment.
These two lemmas concern different handlers. Connecting them to the real
program requires the derivation of the seed and a simulation of the signer.

To use this lemma, draw the public seed compression state first and cache
that specific reply in the simulator. Return it on every repeat. Ask for a
challenge once per live endpoint and memoize the whole response. Any paid
evaluation at a public endpoint must use the ordinary compression interface.
In contrast, repeated computations by the honest signer must use the
committed answer. This distinction is essential for the `paid` field.
For each slot reserve its probability of being an endpoint query. The sum
of these probabilities bounds the expected number of logged endpoints.
The seed and key guess budget uses the remaining non-digest slots.
[`Comparison.slot_bound`](BonsaiProof/Compression/LiteReduction.lean)
applies the opening lemma and sums these contributions.

### Why the grind does not cost a factor of 32 or 512

A paid query to a fresh D point is in the digest class. Fix one such slot.
Before its answer the I dictionary identifies at most one possible framed
message and randomizer for this key. Disregard malformed or unlinked
queries. Giving such a point a relevant predecessor later would trigger a
full-width test. Disregard a message whose search has already run. Replays
use the same memoized answers. The probability of an eligible prepared
point is at most $p$ times the probability of this slot being a digest query.

Follow only the first subsequent signing search for that message. Write
$r_i$ for the unconditional probability that this point is eligible and
that the search reaches counter $i$. If the adversary decides against
requesting the message then that run contributes zero. In particular
$r_0\le p\Pr[\text{digest}]$. Before a trial the private keyed output is
fresh, since a new message and counter give a new keyed input. There
are at most $q+2^{116}$ randomizers in recorded D blocks. A randomizer
outside that set forces a fresh D input whatever I returns. Lean checks
the [fixed-cache calculation](BonsaiProof/Compression/LiteTrial.lean) for
independent randomizer and outer draws. [LitePrepared](BonsaiProof/Compression/LitePrepared.lean) extends this
through the stopped search with the two actual lazy message hashes and
an independent uniform randomizer per attempt. A continuation after
the prepared answer may choose whether to run the search. The simulator
must still relate those independent draws to the keyed hash and show
that each prepared query can be charged for only one message. Consequently

$$
r_{i+1}+(p/2)r_i\le r_i, \qquad
\Pr[\text{use this point at } i]\le r_i/N.
$$

For the first inequality count a trial interrupted by a full-width exception
as terminating this accounting. With a fresh randomizer outside the set,
either the trial stops this way or the outer answer is fresh, with acceptance
probability $p$. The second inequality only tests equality with the one
fixed prepared randomizer. A fresh trial can also stop by selecting a
different prepared digest.

Summing through counter $2^{32}-1$ gives a charge of at most
$2\Pr[\text{digest}]/N$ without assuming the search succeeds.
The [generic Lean lemma](BonsaiProof/Compression/QueryCharge.lean)
proves this telescoping step. For the same paid slot, a hidden guess and
a target hit each cost at most $\Pr[\text{other}]/N$. This is where a
joint distribution matters. The two complementary classes give a total
of $2/N$ per slot, even when the adversary chooses its class adaptively.

## Why a win must be charged

Consider a fresh accepted forgery outside every charge above. Read its
verification backwards from the top root. The steps below specify the
`split` field of [`Comparison`](BonsaiProof/Compression/LiteReduction.lean).

1. At a computed parent an equal result with different ordered children
   would be an H hit. Thus equal roots force equal children down the path.
   If the path enters a pruned subtree it computes a value at a derived
   sibling address. The sibling heights are at least 7, so the verifier
   must compute an H answer there. This would be a sibling hit. Hence the
   leaf is live and equals the honest leaf. The relevant generic lemma is
   [`pruned_fold_cases`](BonsaiProof/Generic/PrunedExtraction.lean).
2. Equal one-time leaves force equal endpoint vectors unless a WOTS T
   hit occurred. Suppose the verifier signs a different node. If it has
   the same digest as an issued signature, this is a G hit. Otherwise
   two different weight-91 strings have a coordinate where the verifier
   has zero and the issued one has one. If nothing was issued, every
   valid string has a zero. In either case the verifier supplied the
   hidden start or found a different preimage of its endpoint. Lean
   checks this part in [`extract_binary`](BonsaiProof/Compression/LiteBinary.lean).
   This handles even an exhausted honest G search. Equal signed nodes
   need no counter-minimality check by the verifier.
3. Apply steps 1 and 2 to the top layer and then the bottom layer.
   The node entering the bottom layer must be the honest FORS public
   key. This is the two-layer instance of
   [`hypertree_extraction`](BonsaiProof/Generic/HypertreeExtraction.lean).
4. A different root vector would hit the FORS T target. A different
   ordered parent input on an opening path would hit H. At each leaf a
   different input would hit F. Giving the actual start of an unopened
   leaf would be a hidden guess. Thus each of the 17 leaves was opened in
   some successful signature at this position. The individual signatures
   can differ. See [`fors_extraction`](BonsaiProof/Generic/ForsExtraction.lean).
5. Each of those signatures comes from an accepted digest. A paid
   first sample of such a digest would have been a prepared point used
   by the search. Its first sample must therefore be honest. Every
   honest D sample passing the filter ends a signing search, giving at
   most $q_s$ kept entries even if a later G search fails. Replays add no
   new entries. Other honest calls cannot have the D input format outside
   the full-width exceptions. In particular I has a different IV and
   the keyed calls start with a key block.
6. Verification recomputes D for a fresh framed message. Its first
   sample cannot be honest, since equality would imply identical I
   digests and hence identical framed messages. Its five grind bits are
   zero. The position is live by step 1, and all its FORS indices are
   covered by step 4. This is precisely `Cover` on the **real** log.

## The remaining arithmetic

[Adaptive coverage](BonsaiProof/Compression/LiteCoverage.lean) uses
$2^{26}$ positions including the five forced bits. With $L$ live positions
and $q_s$ signing requests the per-candidate upper bound is

$$
\frac{L}{2^{26}}\frac{\sum_{j=0}^{17} S(17,j)(q_s/L)^j}{2^{170}}.
$$

Here $S(17,j)$ are Stirling numbers of the second kind. The five forced
bits are already included. Multiplying by another grinding probability
would count the same requirement twice.

In units of $q/N$, the checked rounding is $285/1024$ for custody and
$371/1024$ for regular. Allow $1/1024$ more for all the wide tests.
Adding the two query units gives $1167/512$ and $605/256$. Taking
$144-\log_2 c$ gives the proposed levels in the table.

## Remaining proof obligations

1. Connect the two secret families to the opening comparison. Preserve paid calls and prove
   that the actual signer opens only entries allowed by `MayOpen`.
2. Bound `PrivateEvent` and compose the costs. Recovering the proposed
   coefficient requires a common distribution or a proof transferring
   the relevant counts. Audit both unconditional statements before
   promoting either to a release.
