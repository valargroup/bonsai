# Security notes

The Bonsai parameter set targets 160-bit classical hash preimage resistance. The signing lifetime estimates model only the risk of reusing FORS secrets. See the [README](../README.md) for audit status.

## Security goals

The goal is existential unforgeability under chosen-message attack (EUF-CMA): an attacker who sees signatures on messages of its choice cannot produce a valid signature on any other message, while each key stays within its signing budget. The randomizer and the message digest take the message itself, so this does not rest on the collision resistance of any hash of the message ([specification, section 3](spec.md#3-hashes-and-addresses)).

The properties that the BUFF transformation of Cremers, Düzlü, Fiedler, Fischlin and Janson adds ([ePrint 2020/1525](https://eprint.iacr.org/2020/1525)) concern a dishonest key owner, and none of them is a goal here:

- **Exclusive ownership:** a signature verifies under one public key only, even one an attacker built.
- **Message-bound signatures:** a signature verifies for one message only, even under a key an attacker built.
- **Non-resignability:** someone who sees a signature but not its message cannot sign that message under another key.

ECDSA, which Zcash transparent outputs use today, has none of them, and a transparent output does not need them: it commits to the hash of the public key or script that may spend it, and the signed message is a transaction digest that commits to the whole transaction. The digest here still takes the public key and the message, which makes these attacks harder than for ECDSA but gives no 160-bit bound. For example, a dishonest key owner can make one signature valid for two messages by finding two whose digests agree in the 212 bits that signing reads, which generic collision search does in about 2^106 hash evaluations.

## Signing lifetime

| Signer | Possible FORS positions | Signing budget | Last count meeting 160 bits | First count below 160 bits |
| --- | ---: | ---: | ---: | ---: |
| Regular, 7, 1 and 1 bits pruned | 2^23 | 2^21 | 2,921,618 (≈ 2^21.48) | 2,921,619 |
| Custody, all layers unpruned | 2^32 | 2^28 | 462,276,008 (≈ 2^28.78) | 462,276,009 |

Signing exposes one of 1,024 secrets in each of eighteen FORS trees at a selected position. Reusing a position increases coverage of each tree. The Bonsai estimate averages over signing randomness, with its pruning model for regular keys. These crossings concern an attacker seeking a fresh digest covered by previously exposed secrets. They are expected-model figures. Individual signing histories vary. The signer is stateless and does not count or enforce these budgets. The specification makes them a requirement on signers ([section 5](spec.md#5-signing)), and the table below shows how quickly security falls past them. [Parameter study](https://bonsai.valargroup.dev/)

### Average and unlucky keys

The crossings are averages over keys. Each key's signing history differs: some positions are used more often than others, and those positions dominate a forger's chance. The table gives a forger's chance per guess, in bits, for the average over keys, the median key and the weakest 1% and 0.1% of keys. Running `python3 fors_keys.py` in [`host/`](../host/fors_keys.py) prints it from 100,000 simulated keys per row with a fixed seed. Its model is the one above: signatures pick live positions uniformly, a guess picks any of the 2^32 positions and eighteen leaves, and a position used r times counts with its expected coverage. It leaves out the spread between positions used equally often, and it treats the number of signatures as Poisson-distributed.

| Signer | Signatures | Average over keys | Median key | Weakest 1% | Weakest 0.1% |
| --- | ---: | ---: | ---: | ---: | ---: |
| Regular | 2^21 | 162.8 | 163.2 | 161.0 | 158.0 |
| Regular | 2^21.48 | 160.0 | 160.3 | 157.8 | 155.0 |
| Regular | 2^22 | 156.8 | 157.1 | 154.7 | 152.3 |
| Regular | 2^24 | 141.6 | 141.7 | 140.7 | 139.7 |
| Regular | 2^26 | 121.0 | 121.1 | 120.9 | 120.6 |
| Regular | 2^28 | 94.3 | 94.3 | 94.2 | 94.2 |
| Custody | 2^28 | 163.5 | 163.6 | 162.9 | 161.2 |
| Custody | 2^28.78 | 160.0 | 160.1 | 159.4 | 157.8 |
| Custody | 2^30 | 153.8 | 153.8 | 153.2 | 152.9 |
| Custody | 2^32 | 140.8 | 140.8 | 140.6 | 140.3 |

At the 160-bit crossings, one key in a thousand is about 5 bits weaker than the average for regular keys and about 2 bits for custody. Past the crossings the average falls quickly and the keys converge on it.

## Key separation and message hashing

Bonsai uses BLAKE2s-256 for secret generation, chains, FORS leaves and digits. It uses BLAKE2b-512 for parent nodes, public-key compression and both digest stages. The wide chaining state matters for internal collisions even when a tree output is truncated to 160 bits. The argument also requires keyed BLAKE2b-512 to act as a pseudorandom function for the specified keys and transcripts. [RFC 7693](https://www.rfc-editor.org/rfc/rfc7693) specifies the keyed mode. [Luykx, Mennink and Neves](https://eprint.iacr.org/2016/827) analyze BLAKE2 in a weakly ideal cipher model. Their result leaves the security of the full Bonsai construction, including truncation and selection of the first qualifying randomizer, open.

The earlier draft used HMAC. Its block padding gives the same effective key for a 20-byte key and that key extended with 20 zero bytes, for the same message. The roles have fixed key lengths and distinct transcripts, and no Bonsai exploit is known from this equivalence. Native BLAKE2 encodes the key length at initialization. This simplifies separation without assuming a weakness in HMAC. [Bellare](https://eprint.iacr.org/2006/043) gives an HMAC security argument without requiring collision resistance.

Bonsai keeps all labels at v1. Switching from HMAC to native keyed BLAKE2 changes the derivation even with the same label and parameter block P. Restoring the same inputs generates different secrets, roots and deterministic signatures. The verifier never derives secrets or recomputes a randomizer. An earlier HMAC-based signature still verifies with its original BLAKE2 public key. The signature carries no derivation version.

The authenticated host cache checks roots before reuse. It does not establish protection against fault injection or implement the full subtree root children caching countermeasure. WOTS+CS would change verification and is outside this profile.

Both secret inputs key the BLAKE2b derivation of each secret seed, and mode and role enter its message, so restoring the same inputs in different modes yields distinct one-time secrets. The two keys still share the public seed, and with it their hash functions ([specification, section 4](spec.md#4-key-generation)). The derivation also hashes a block holding every parameter and label that decides what a one-time key signs ([specification, section 4](spec.md#4-key-generation)). Some of these, such as the digit sum and the live heights, change no signature byte. Without the block, a retuned parameter set of the same size and label would make the same one-time keys sign different digit sets or different tree roots. With it, any such change gives unrelated secrets. All five labels use the new `ZPQ-B2SB-160` prefix. The earlier SHA-2 construction has different labels and a different parameter commitment. Equal wire lengths do not identify a scheme. Callers must select the scheme before verification and must not retry the old verifier on failure. Regular setup commits to seven derived right siblings in the top tree. Each lower tree uses one derived right sibling. Their keyed inputs include the layer, tree number, node height and index. The device checks the complete path against its own root before it releases any signature bytes. The pruning model motivates the size of the live subtree. A security reduction for these particular derived siblings remains open.

The message enters the signature only through the randomizer and the two-stage digest, which both take the exact message bytes. The randomizer is keyed by SK.prf and comes before the message in the digest, so an attacker who chooses messages cannot predict which FORS secrets a signature will reveal, and cannot prepare two messages in advance that share a digest. A forger therefore needs a fresh digest covered by revealed secrets, which is the FORS signing budget above, not a hash collision. This is the layout of FIPS 205's pure SLH-DSA. It is an argument, not a proof. The specification lists the hash inputs and the condition for overlap between the first digest stage and a tree hash ([section 3](spec.md#3-hashes-and-addresses)).

## Quantum attacks

Every other margin in these notes is classical. The figures below are generic estimates for the hash functions alone, not an analysis of this construction.

- **Preimages and second preimages of 160-bit nodes.** Grover's algorithm needs about 2^80 hash evaluations in sequence. It does not parallelise well: P machines shorten the search only by a factor of √P, so a search limited to D sequential hash evaluations costs about max(2^80, 2^160 / D) evaluations in total. Once D reaches 2^80, one machine can finish the search. NIST suggests depth limits of 2^40 to 2^96 logical gates, and one hash evaluation is many gates deep. Attacking many targets at once lowers these costs, as it does classically.
- **Security categories.** NIST defines category 1 by key search on AES-128, which it estimates at 2^170 / MAXDEPTH quantum gates or 2^143 classical gates, and category 2 by collision search on SHA-256 ([call for proposals, 2016](https://csrc.nist.gov/CSRC/media/Projects/Post-Quantum-Cryptography/documents/call-for-proposals-final-dec-2016.pdf), section 4.A.5). FIPS 205 assigns its parameter sets with 16-byte hashes to category 1 ([FIPS 205](https://csrc.nist.gov/pubs/fips/205/final), section 11), on the strength of the SPHINCS+ analysis. This scheme's 20-byte hashes cost more to invert generically, but no category is claimed: the construction, its multi-target exposure and its one-time-signature and pruning rules have not been analysed against the category definitions.
- **Collisions of the message digest.** Unforgeability does not rest on them. Only a dishonest key owner gains from two messages whose digests agree in the 212 bits that signing reads (see [Security goals](#security-goals)). The algorithm of Brassard, Høyer and Tapp needs about 2^71 queries for that (2^(n/3)) and as much quantum-accessible memory. Classical search needs about 2^106.

## What is and is not proven

No proof covers the whole scheme. The table lists each component, what it needs and which published proof comes closest.

| Component | Assumption | Closest published proof | Gap |
| --- | --- | --- | --- |
| FORS, 18 trees of height 10 | Secrets from F are pseudorandom. F and T resist second preimages at addressed targets. A fresh digest is unlikely to land on revealed secrets (the signing lifetime above). | SPHINCS+ ([ePrint 2019/1086](https://eprint.iacr.org/2019/1086)) and its tight proof by Hülsing and Kudinov ([ePrint 2022/346](https://eprint.iacr.org/2022/346)), for FORS with tweakable hashes | No bound is computed for these parameters, 20-byte nodes or this BLAKE2 instantiation. The open Lean work ([pull request 5](https://github.com/valargroup/bonsai/pull/5), [pull request 7](https://github.com/valargroup/bonsai/pull/7)) bounds FORS coverage in a model where signing views are independent, and the chance that a fresh hash reply matches a recorded one-time encoding. It does not prove unforgeability, and it models the earlier 7,860-byte construction. |
| Fixed-sum one-time signatures with a zero leading bit | Chains resist preimages. The digit hash resists a targeted match on all 160 bits. Every signer uses the smallest counter. | SPHINCS+C ([paper](https://csrc.nist.gov/csrc/media/Events/2022/fourth-pqc-standardization-conference/documents/papers/sphincs-plus-c-pqc2022.pdf), Theorem 5.2 and appendix B) | SPHINCS+C hashes the signed node and counter under a tweak of its own. Here the digit hash shares address type 0 and its words with the first step of chain 0, and only its label and input length set it apart. The leading-bit rule and these parameters have no computed bound. No verifier can check the smallest-counter rule. |
| Hypertree of heights 16, 8 and 8 | T resists second preimages at addressed targets. | The same SPHINCS+ proofs, for hypertrees of tweakable hashes | As for FORS: no bound for this instantiation and these heights. |
| Regular-mode derived siblings | keyed BLAKE2b-512 under SK.prf is a pseudorandom function. | None | Open. One-time keys of the upper layers sign roots that include these nodes. |
| Message hash, randomizer and digest | keyed BLAKE2b-512 under SK.prf is a pseudorandom function. The digest behaves like a random function of its input. | The SPHINCS+ proofs, which assume a pseudorandom randomizer and interleaved target subset resilience of their own message hash | The layout differs, with two stages. A regular signer keeps the first of about 512 candidates whose position is live, so the randomizer it publishes is not a plain pseudorandom output. Whether the SPHINCS+ argument carries over is not shown. |

## Assumptions and limits

- The tree hashes require pseudorandom secret derivation and second-preimage resistance across addressed targets. The raw 160-bit preimage exponent alone does not bound the complete construction.
- The keyed BLAKE2b randomizer is assumed unpredictable to a chosen-message adversary. Regular signing accepts one in 512 positions on average. Custody accepts its first position. Ordinary FORS grinding is zero in both modes.
- Every valid one-time signature requires a zero leading digit-hash bit and digit sum 232 across the remaining 53 digits. Raising one digit requires lowering another, which requires a chain preimage. The digit hash shares an address type with a chain step, with distinct input lengths and prefixes. [SPHINCS+C](https://csrc.nist.gov/csrc/media/Events/2022/fourth-pqc-standardization-conference/documents/papers/sphincs-plus-c-pqc2022.pdf)
- The fixed-sum argument needs the digit hash to resist a targeted match on all 160 bits, the leading bit included. Given one revealed digit set, a forger who finds another node and counter whose digit hash has a zero leading bit and exactly those digits needs no chain preimage.
- Each one-time key releases exactly one digit set. Every one-time key always signs the same node, so this holds while every signer uses the smallest qualifying counter and computes that node correctly ([specification, section 5](spec.md#5-signing)). A signer that searches counters in another order or skips a counter breaks it, and every signature it produces still verifies. Both secret inputs enter both secret seeds, so reusing one input with a different partner makes a new key rather than breaking this. With two digit sets an attacker knows each chain at the lower digit and forges a one-time signature for that key in about 2^62 hash trials (median). With three, about 2^41. Verifiers do not check counter minimality.
- Each key's public seed is uniformly random and belongs to no other key ([specification, section 4](spec.md#4-key-generation)). Keys that share a seed share every hash function and so pool their second-preimage targets. Nothing in a public key or signature shows whether its seed was chosen this way.
- Multi-key and whole-scheme bounds remain open, and the quantum figures above are generic. The leading-bit rule, fixed sum and pruning at all three layers require analysis for this construction.

## Machine-checked component bounds

The [Lean theorems](../formal/Statement.lean) `regularLifetime` and `custodyLifetime` answer one question. After a fixed number of independent signatures, what is the chance that a fresh uniform digest selects only FORS secrets already revealed? Averaged over signing histories, this chance is at most 2⁻¹⁶⁰ **if and only if** the count is at most 2,921,618 for regular keys or 462,276,008 for custody keys. The signing budgets remain 2²¹ and 2²⁸.

Each signature selects a uniform live position and independently reveals one of 1,024 leaves in each of 18 trees. A fresh digest selects from all 2³² positions. Only 2²³ are live for a regular signer, so a fresh guess has a 1/512 chance of landing on one. All positions are live for custody. Given that the selected position saw *n* signatures, the chance of covering all 18 leaves is `(1 − (1023/1024)^n)^18`.

The [algebraic proof](../formal/Zpq/Lifetime.lean) averages this expression over the number of hits and expands it into 19 terms. The [numerical proof](../formal/Zpq/Crossings.lean) bounds each power by repeated squaring with 256 fractional bits, rounding outwards and reversing bounds for negative coefficients. Lean checks that the probability is strictly below the target at each last count and strictly above it one signature later. Since coverage can only increase, those checks settle every count. The [audit](../formal/Audit.lean) also checks the rounded exponents using integer powers.

The [first-accepted-position theorem](../formal/Zpq/SignerGrinding.lean) concerns the executable signer in a classical random-oracle game. It bounds the chance of returning a view in a given event by the independent first-passing probability plus the probability of encountering a previously queried outer BLAKE2b-512 input before the search stops. The fresh pass rate is 1/512 for regular keys and one for custody keys. This counts even rejected replays. The selected-randomizer analysis below uses a narrower event.

The [encoding-match theorem](../formal/Zpq/WotsTargets.lean) bounds the extra winning probability from fresh adversary hash replies whose first 20 bytes match a prior signature’s encoding hash. The cost is at most 3·s·q / 2¹⁶⁰ for s signing requests and q adversary hash queries, in either mode. Unkeyed BLAKE2s, unkeyed BLAKE2b and native keyed BLAKE2b have independent tables in this idealized game. The [fixed-sum lemma](../formal/Zpq/FixedSum.lean) uses both the zero leading bit and the digit sum to prove that two passing encodings comparable by forward chain steps must coincide. Merkle and chain path lemmas identify hash collisions when distinct inputs converge. Bounding the remaining adaptive forgery probability, including the role of derived siblings and message binding, is open.

### Conditional single-key reduction

The [concrete theorems](../formal/Zpq/Concrete.lean) concern a classical adversary making at most *s* signing requests and *q* raw hash queries. A new verifying signature on an already signed message also counts as a forgery. **Each bound requires a [simulation](../formal/Zpq/Simulation.lean) for that adversary. Constructing it for every strategy remains open.**

| Theorem | Signing budget | Conditional upper bound on forgery probability |
| --- | ---: | ---: |
| `regularBound` | 2²¹ | min(1, (5q + 1,314) / 2¹⁶⁰) |
| `custodyBound` | 2²⁸ | min(1, (5q + 1,314) / 2¹⁶⁰) |

The coefficient five includes one charge each for secret guesses, hidden inputs, competing targets, selected-randomizer prequeries and coverage. The additive 1,314 allows two sets of 656 verifier calls, one final coverage candidate and the wide-digest bound. The same formula applies to both modes under their respective signing budgets. It gives a weaker common corollary of (q + 1) / 2¹²⁸.

The [byte trace](../formal/Zpq/ByteTrace.lean) preserves the original experiment's coin tree. The [two-hop theorem](../formal/Zpq/SecretConflict.lean) bounds its success probability by the sum of three probabilities, with no simulation hypothesis.

* The adversary wins in the [blinded game](../formal/Zpq/ByteGames.lean). Public calls to hidden forest leaves and chain inputs get separate memoized replies. A successful replay of a returned signature against the signer's table makes the traversed inputs public.
* In that game, the same protected BLAKE2s input is used on both sides of the disclosure boundary.
* In the game with separate secret tables, the same algorithm and complete input occur in a private and a public lookup. Both conflict events allow the public query to come first.

The [trace bounds](../formal/Zpq/TraceCharges.lean) charge at most 2⁻¹⁶⁰ per test if the tests cover every conflict and each tested value can be resampled independently of its guess. One raw query names one algorithm and, for keyed BLAKE2b, one key length. Guessing the 40-byte derivation key also guesses its first 20 bytes. This motivates the budget of q secret tests. The hidden-input budget includes final verification. The [resampling proof](../formal/Zpq/ProbeResampling.lean) establishes the required identity for adaptive probes on a table of independent twenty-byte samples. A probe may choose its target using earlier releases, but cannot inspect a hit or miss before the test.

The [hidden-guess proof](../formal/Zpq/PrivateProbe.lean) fixes the public randomness and swaps the tested secret with an independent spare value. Earlier releases may change the choice of target. Earlier hidden matches must remain invisible. The [encoding proof](../formal/Zpq/PreparedEncoding.lean) inspects the canonical counter sequence through its first pass and bounds a distinct matching table entry even when the chosen encoding is biased. Both use a uniform table of independent values.

The [original interference proof](../formal/Zpq/Interference.lean) charges the first prequeried candidate encountered, including rejected candidates. Its regular-mode cost can approach 512q / 2¹⁶⁰. The revised reduction charges a prequery only when the corresponding message and randomizer occur in a returned signature. Lean proves the selected-prequery and wide-digest charges in the blinded byte game for every adaptive strategy.

### Selected randomizer and adaptive prequeries


Fix the public key and a finite set of messages reachable by a bounded strategy. For each message, put the keyed counter stream and the two digest replies at every randomizer in a private table. Repeated randomizers share a row. Fix these tables, including all rejected trials, and independently permute the 2¹⁶⁰ randomizer names for each message. Write πₘ(r) for the private name of public randomizer r. The target for m is the private name selected by the actual capped search, or no target on exhaustion. Renaming both the counter outputs and the digest rows preserves every score, the stopping counter and the selected view.

Before signing m, a public inner query for (m,r) may reveal the entire row and its private name. Subsequent answers may use everything already revealed. On a signing request the entire permutation for that message may be revealed, and later queries for that message are ineligible. Count a hit on the first query for the target, even if the adversary never requests that signature. This can only increase the event of interest.

Let N = 2¹⁶⁰. Fix any transcript of disclosures and misses after at most k queries. Swapping two unexposed public names for an unsigned message preserves that transcript, including the decision to make the next query. The remaining permutations therefore occur in equal numbers under each such swap. At most one name per permutation maps to the target. Summing over the at least N − k unexposed names bounds the fraction hitting any one of them by 1/(N − k). This counting argument also holds for empty transcript classes. With b queries left and b ≤ N − k, the continuation after a miss costs at most (b − 1)/(N − k − 1). Combining the two branches gives b/(N − k), with the last possible query handled by the trivial bound of one. Thus the initial cost is at most q/N. No independence of adaptively selected passing digests is assumed.

The [counting theorem](../formal/Zpq/AdaptiveSelection.lean) proves this for arbitrary adaptive trees, including the trivial bound when q ≥ N. The [byte implementation](../formal/Zpq/SelectedBytes.lean) uses the existing strategy, signer and message layout. It decodes a raw BLAKE2b input only if re-encoding it gives exactly the same bytes. The number of names is 256²⁰. A failed signing request releases nothing. All messages that can occur in the tree are included, even on branches the current execution does not visit.

### Relating the rows to the shared byte table

Use a table of independent first-stage and second-stage replies indexed by the message and private randomizer. For each fixed permutation family, couple the blinded byte game to these rows as follows.

1. For a fresh internal keyed counter call, return the inverse permutation of the private twenty-byte prefix and leave the other 44 bytes alone. The message and fixed-width counter determine the keyed input uniquely for the current key and seed. Use the cached reply for a repeat. For fixed permutations this transformation is a bijection of the 64-byte answer space.
2. Map each exact first-stage input to its private row. Use the row's inner reply, and bind the corresponding outer input to the row's independently sampled outer reply. A public inner lookup discloses the private row name. A raw outer input with no publicly known binding gets a separate memoized reply. All other inputs keep their usual table and address. Private key calls remain separated from raw key guesses as in the blinded game.
3. Compare the two runs through the first exception. A collision between distinct inner replies or a raw outer lookup for a used row before the matching public inner query can break the pairing. Check both time orders, including an outer guess before the inner row was sampled. On an exception the byte game must continue using its own table. Reuse its existing answers and draw genuinely fresh unused coins for new entries.
4. In the absence of an exception, one outer input identifies at most one used row and every raw lookup for such an input has a known binding. The two lookups reproduce the same view at each trial. Rejection keeps the row cached, a repeated counter stream stops at the same point, and signing discloses the inverse image of the selected name. The rest of the signature depends on the view and the unchanged tree tables. The coupled runs must also reproduce the disclosure decisions made by replaying signatures in the blinded game.

The exceptional probability is at most **(n(n − 1)/2 + nq) / 2⁵¹²**. Here n = 2³²s + q + 1 in regular mode and n = s + q + 1 in custody mode. The [visit count](../formal/Zpq/VisitBudget.lean) uses the full counter cap in regular mode. Custody accepts the first trial. Each raw query and the final verification add at most one inner lookup. Only the q raw queries can guess a hidden outer address. These counts include failures and repeated inputs.

**What Lean checks.** The [reserve policy](../formal/Zpq/RowPolicy.lean) assigns separate addresses to inner and outer rows, keyed counter outputs and ordinary calls. The [byte sampler](../formal/Zpq/WideReply.lean) proves that the keyed prefix permutation preserves the entire 64-byte distribution. [Cache consistency](../formal/Zpq/ReserveFresh.lean) prevents distinct fresh calls from consuming the same address. A [finite reserve](../formal/Zpq/FiniteReserve.lean) covers every reachable branch for every naming. The [layout construction](../formal/Zpq/ReserveLayout.lean) proves that filling this reserve once suffices and gives the exact blinded trace law, including exceptional runs. The construction is finite but far too large to enumerate in practice.

The [decoder](../formal/Zpq/DecodeReserve.lean) removes hidden inner rows from the pool used for signing and disclosure replay. It uses the message as an injective marker in place of the inner output during that private computation. This changes no wire bytes. The [strategy induction](../formal/Zpq/StrategySteps.lean) handles coins, failed requests and final verification. The [raw step](../formal/Zpq/RawStep.lean) proves agreement for all three algorithms given the history invariant, including [cached outer requests](../formal/Zpq/CacheReply.lean). [Key generation](../formal/Zpq/SetupReplay.lean) establishes the initial invariant.

A private prefix may contain no public key occurrence. Its own clean flag would then be vacuous. For a run reaching verification, Lean recovers the session key from the verifier calls and rules out both exceptional events in every earlier prefix at that key. [Key widths](../formal/Zpq/KeyWidths.lean) justify parsing the internal inputs. The [signer rows](../formal/Zpq/SignerRows.lean) and [search induction](../formal/Zpq/SignerSearch.lean) prove that the two searches reach the same first accepted view with inversely permuted randomizers, or both exhaust the counter space. The argument retains cache hits and rejected trials. [Signature replay](../formal/Zpq/BodyReplay.lean) proves equality of every byte following the permuted prefix. The [verifier replay](../formal/Zpq/VerifierReplay.lean) recovers each logged digest from honest rows, then compares the short and tree lookups after the digest. Raw queries do not populate this projection. The replay uses the same length checks, accepted view and signature as the byte verifier.

[The byte-game proof](../formal/Zpq/ByteFollows.lean) constructs `Coupling.Follows` for every strategy and both modes. In particular, `byteReplayBound` proves that clean winning runs with a selected prequery have mass at most q / 2¹⁶⁰. No assumption of successful signing or independent trials is needed. The [concrete reduction](../formal/Zpq/Concrete.lean) uses `selectedReduction` directly. The simulation certificate no longer asks for a coupling, replay agreement or an exception bound.

### Charging exceptional runs in the byte game

Fix identity naming and one possible inner address k. [Refresh](../formal/Zpq/Refresh.lean) replaces its answer with a fresh uniform 64-byte string, keeping the joint law of the finite reserve. [First visit](../formal/Zpq/FirstVisit.lean) shows that the change preserves whether k is visited and the list of addresses preceding its first visit. Until then the execution reads only other cells. An unvisited k costs zero. If its first visit has j preceding visits, compare its answer to their answers. Every collision between distinct keys is covered at the later first visit.

For guesses, [the predictor](../formal/Zpq/MaskedPrediction.lean) masks k and runs the same strategy from the beginning. It extracts one candidate answer from each raw input, padding malformed inputs with an arbitrary candidate. Signatures, coins and disclosure decisions can all be computed without the hidden answer. The predicted replies agree until the raw query that releases k. Consequently the list of at most q guesses is fixed when resampling k, even if the actual run would change after a hit.

[The prefix induction](../formal/Zpq/ExceptionCover.lean) fixes the final history and assumes no comparison or prediction hit. At every prefix, any raw outer lookup matching **any** inner row in that final history must already have a public inner lookup. Otherwise the masked predictor for that row would include the current guess. This covers guesses made before a future assignment as well as guesses after a private assignment. The invariant permits the next signing or raw step to use the replay proof. It implies that the entire history is clean, including when the strategy stops early.

For each visited k the union of the two lists costs at most (j + q) / 2⁵¹². [Summing over first visits](../formal/Zpq/VisitCost.lean) gives at most n(n − 1)/2 pair comparisons and nq guesses. This calculation averages the full reserve without conditioning on previous misses. [The byte-game theorem](../formal/Zpq/ByteExceptions.lean) transfers that bound through the exact reserve law. It needs no distributional hypothesis about the auxiliary numbered game. The combined charge for selected prequeries and exceptional runs is at most q / 2¹⁶⁰ + (n(n − 1)/2 + nq) / 2⁵¹².

The full reduction additionally needs the secret and hidden-input tests, competing-target probes, extraction on remaining wins and the coverage law for each padded candidate. Lean proves the union bound without requiring independence between candidates. The axiom audit checks the conditional proofs. The whole-scheme check still requires an unconditional theorem.

With Elan, pkg-config and OpenSSL 3 development headers installed, run `scripts/check-proof --components` from the repository root to build the proofs, audit their axiom dependencies and check the byte model against the committed vectors. The default invocation additionally requires a whole-scheme theorem for both modes.

## Signing devices

These points concern a device that holds a real key. They do not affect verifiers.

- **Fault injection.** Signing is deterministic and the firmware streams the signature as it computes it. In this family of schemes, one corrupted tree computation makes a one-time key sign two different values, and the faulty signature still verifies. A few such signatures let an attacker forge (Castelnovi, Martinelli and Prest, Grafting Trees, [ePrint 2018/102](https://eprint.iacr.org/2018/102); Genêt, Kannwischer, Pelletier and McLauchlan, [ePrint 2018/674](https://eprint.iacr.org/2018/674)). The known defence is to compute each tree twice and compare, which roughly doubles signing time (Genêt, On Protecting SPHINCS+ Against Fault Attacks, [ePrint 2023/042](https://eprint.iacr.org/2023/042)). A fault that only disturbs the one-time counter search, for example by skipping the smallest qualifying counter, gives a valid signature that releases a second digit set. Verifying the signature before releasing it does not detect this. Only computing it twice and comparing does. The Ledger test firmware does neither.
- **Power analysis.** The secret seed is hashed with a known, changing address tens of thousands of times per signature, the setting of published attacks on this family (Kannwischer, Genêt, Butin, Krämer and Buchmann, Differential Power Analysis of XMSS and SPHINCS, COSADE 2018). The Ledger test firmware's hashes have no power-analysis countermeasures, and it does not wipe key material.
- **The Ledger test firmware uses public test seeds.** Anyone can sign with its keys. It asks for no confirmation on the device.

## Related work

- [NIST SP 800-230, initial public draft](https://csrc.nist.gov/pubs/sp/800/230/ipd) (April 2026) adds six SLH-DSA parameter sets limited to 2^24 signatures per key, with smaller signatures and faster verification than the FIPS 205 sets.
- Kudinov and Nick, Hash-based Signature Schemes for Bitcoin, [ePrint 2025/2203](https://eprint.iacr.org/2025/2203), study SPHINCS+ variants with limited signature counts for Bitcoin and report signatures of roughly 3.4 to 4.0 KB at 128-bit hashes.

ZPQ-B2SB-160 signatures are larger than both because nodes are 160 bits wide and because its base-8 chains were chosen to keep signing fast on a hardware wallet.
