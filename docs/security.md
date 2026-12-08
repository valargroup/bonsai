# Security notes

The Bonsai parameter set targets 160-bit classical hash preimage resistance. The signing lifetime estimates model only the risk of reusing FORS secrets. See the [README](../README.md) for audit status.

## Security goals

The goal is existential unforgeability under chosen-message attack (EUF-CMA): an attacker who sees signatures on messages of its choice cannot produce a valid signature on any other message, while each key stays within its signing budget. The randomizer and the message digest take the message itself, so this does not rest on the collision resistance of any hash of the message ([specification, section 3](spec.md#3-hashes-and-addresses)).

The properties that the BUFF transformation of Cremers, Düzlü, Fiedler, Fischlin and Janson adds ([ePrint 2020/1525](https://eprint.iacr.org/2020/1525)) concern a dishonest key owner, and none of them is a goal here:

- **Exclusive ownership:** a signature verifies under one public key only, even one an attacker built.
- **Message-bound signatures:** a signature verifies for one message only, even under a key an attacker built.
- **Non-resignability:** someone who sees a signature but not its message cannot sign that message under another key.

ECDSA, which Zcash transparent outputs use today, has none of them, and a transparent output does not need them: it commits to the hash of the public key or script that may spend it, and the signed message is a transaction digest that commits to the whole transaction. The digest here still takes the public key and the message, which makes these attacks harder than for ECDSA but gives no 160-bit bound. For example, a dishonest key owner can make one signature valid for two messages by finding two whose digests agree in the 199 bits that signing reads, which generic collision search does in about 2^100 hash evaluations.

## Signing lifetime

| Pruning size | Bits pruned (top, middle, bottom) | Possible FORS positions | Required lifetime | Modeled signatures at the 160-bit crossing |
| --- | --- | ---: | ---: | ---: |
| 9 (regular) | 7, 1, 2 | 2^24 | 2^21 | 2^21.12 |
| 10 | 6, 1, 2 | 2^25 | 2^21 | 2^21.88 |
| 11 | 5, 1, 2 | 2^26 | 2^22 | 2^22.63 |
| 12 | 4, 1, 2 | 2^27 | 2^23 | 2^23.38 |
| 13 | 3, 1, 2 | 2^28 | 2^24 | 2^24.12 |
| 14 | 2, 1, 2 | 2^29 | 2^24 | 2^24.85 |
| 15 | 1, 1, 2 | 2^30 | 2^25 | 2^25.57 |
| 16 (high-volume) | none | 2^34 | 2^28 | 2^28.34 |

Signing exposes one of 2,048 secrets in each of fifteen FORS trees at a selected position. Reusing a position increases coverage of each tree. The Bonsai estimate averages over signing randomness, with its pruning model for keys that prune. These crossings concern an attacker seeking a fresh digest covered by previously exposed secrets. They are expected-model figures. Individual signing histories vary. The signer is stateless and does not count or enforce these budgets. The specification makes them a requirement on signers ([section 5](spec.md#5-signing)), and the table below shows how quickly security falls past them. [Parameter study](https://bonsai.valargroup.dev/)

### Average and unlucky keys

The crossings are averages over keys. Each key's signing history differs: some positions are used more often than others, and those positions dominate a forger's chance. The table gives a forger's chance per guess, in bits, for the average over keys, the median key and the weakest 1% and 0.1% of keys. Running `python3 fors_keys.py` in [`host/`](../host/fors_keys.py) prints it from 100,000 simulated keys per row with a fixed seed. Its model is the one above: signatures pick live positions uniformly, a guess picks any of the 2^34 positions and fifteen leaves, and a position used r times counts with its expected coverage. It leaves out the spread between positions used equally often, and it treats the number of signatures as Poisson-distributed.

| Pruning size | Signatures | Average over keys | Median key | Weakest 1% | Weakest 0.1% |
| --- | ---: | ---: | ---: | ---: | ---: |
| 9 | 2^21 | 160.5 | 160.7 | 159.3 | 156.8 |
| 9 | 2^21.12 | 160.0 | 160.2 | 158.8 | 156.8 |
| 9 | 2^22 | 156.0 | 156.1 | 155.0 | 153.7 |
| 9 | 2^24 | 144.7 | 144.7 | 144.0 | 143.1 |
| 9 | 2^26 | 129.2 | 129.2 | 129.1 | 129.0 |
| 9 | 2^28 | 108.6 | 108.6 | 108.6 | 108.6 |
| 12 | 2^23 | 161.4 | 161.5 | 159.8 | 159.6 |
| 12 | 2^23.38 | 160.0 | 160.1 | 159.1 | 158.6 |
| 12 | 2^24 | 157.5 | 157.6 | 156.3 | 156.1 |
| 12 | 2^26 | 147.8 | 147.8 | 147.3 | 146.5 |
| 16 | 2^28 | 161.0 | 161.0 | 160.8 | 160.7 |
| 16 | 2^28.34 | 160.0 | 160.0 | 159.8 | 159.1 |
| 16 | 2^30 | 154.4 | 154.5 | 154.2 | 154.2 |
| 16 | 2^32 | 146.0 | 146.0 | 145.9 | 145.8 |

At the 160-bit crossings, one key in a thousand is about 3 bits weaker than the average for regular keys (pruning size 9) and about 1 bit for high-volume keys (16). Past the crossings the average falls quickly and the keys converge on it.

## Key separation and message hashing

Bonsai uses BLAKE2s-256 for secret generation, chains, FORS leaves, binary parents and digits. It uses BLAKE2b-512 for public-key compression and both digest stages. After the public seed block, H puts the 22-byte address and both 20-byte children in one final block. The only intermediate state is fixed by the public seed. An attacker has no variable prefix state to collide and then extend. H still needs second-preimage resistance at addressed targets. T spans several blocks and retains the wide chaining state. The argument also requires keyed BLAKE2b-512 to act as a pseudorandom function for the specified keys and transcripts. [RFC 7693](https://www.rfc-editor.org/rfc/rfc7693) specifies the keyed mode. [Luykx, Mennink and Neves](https://eprint.iacr.org/2016/827) analyze BLAKE2 in a weakly ideal cipher model. Their result leaves the security of the full Bonsai construction, including truncation and selection of the first qualifying randomizer, open.

The earlier draft used HMAC. Its block padding gives the same effective key for a 20-byte key and that key extended with 20 zero bytes, for the same message. The roles have fixed key lengths and distinct transcripts, and no Bonsai exploit is known from this equivalence. Native BLAKE2 encodes the key length at initialization. This simplifies separation without assuming a weakness in HMAC. [Bellare](https://eprint.iacr.org/2006/043) gives an HMAC security argument without requiring collision resistance.

The five scheme labels remain at v1. The parameter block now includes the name of the binary parent hash. Reusing earlier one-time secrets to sign the revised roots could expose two digit sets for one key. The revised derivation produces different signing seeds even for the same 40-byte secret K. Both revisions use the public seed S directly. Reusing that seed across revisions gives an attacker targets from both keys for the same chain and FORS leaf hash at each shared address.

For each new key, choose a fresh random public seed or use a [derivation path unique to the key, pruning size and revision](spec.md#4-key-generation). Restore an existing key with its original inputs and implementation. The wire format carries no revision.

The authenticated host cache checks roots before reuse. It does not establish protection against fault injection or implement the full subtree root children caching countermeasure. WOTS+CS would change verification and is outside this profile.

The full 40-byte secret keys the BLAKE2b derivation of each secret seed, and the pruning size and role enter its message, so restoring the same inputs with different pruning sizes yields distinct one-time secrets. The two keys still share the public seed, and with it their hash functions ([specification, section 4](spec.md#4-key-generation)). The derivation also hashes a block holding every parameter and label that decides what a one-time key signs ([specification, section 4](spec.md#4-key-generation)). Some of these, such as the digit sum and the live heights, change no signature byte. Without the block, a retuned parameter set of the same size and label would make the same one-time keys sign different digit sets or different tree roots. With it, any such change gives unrelated secrets. The earlier SHA-2 and BLAKE2b-parent constructions have different parameter commitments. Equal wire lengths do not identify a scheme. Callers must select the scheme before verification and must not retry the old verifier on failure. Setup of a key with pruning size $b < 16$ commits to $16 - b$ derived right siblings in the top tree, seven for a regular key. Each bottom tree then uses two derived right siblings and each middle tree one. Their keyed inputs include the layer, tree number, node height and index. The device checks the complete path against its own root before it releases any signature bytes. The pruning model motivates the size of the live subtree. A security reduction for these particular derived siblings remains open.

The message enters the signature only through the randomizer and the two-stage digest, which both take the exact message bytes. The randomizer is keyed by SK.prf and comes before the message in the digest, so an attacker who chooses messages cannot predict which FORS secrets a signature will reveal, and cannot prepare two messages in advance that share a digest. A forger therefore needs a fresh digest covered by revealed secrets, which is the FORS signing budget above, not a hash collision. This is the layout of FIPS 205's pure SLH-DSA. It is an argument, not a proof. The specification lists the hash inputs and the condition for overlap between the first digest stage and a tree hash ([section 3](spec.md#3-hashes-and-addresses)).

## Quantum attacks

Every other margin in these notes is classical. The figures below are generic estimates for the hash functions alone, not an analysis of this construction.

- **Preimages and second preimages of 160-bit nodes.** Grover's algorithm needs about 2^80 hash evaluations in sequence. It does not parallelise well: P machines shorten the search only by a factor of √P, so a search limited to D sequential hash evaluations costs about max(2^80, 2^160 / D) evaluations in total. Once D reaches 2^80, one machine can finish the search. NIST suggests depth limits of 2^40 to 2^96 logical gates, and one hash evaluation is many gates deep. Attacking many targets at once lowers these costs, as it does classically.
- **Security categories.** NIST defines category 1 by key search on AES-128, which it estimates at 2^170 / MAXDEPTH quantum gates or 2^143 classical gates, and category 2 by collision search on SHA-256 ([call for proposals, 2016](https://csrc.nist.gov/CSRC/media/Projects/Post-Quantum-Cryptography/documents/call-for-proposals-final-dec-2016.pdf), section 4.A.5). FIPS 205 assigns its parameter sets with 16-byte hashes to category 1 ([FIPS 205](https://csrc.nist.gov/pubs/fips/205/final), section 11), on the strength of the SPHINCS+ analysis. This scheme's 20-byte hashes cost more to invert generically, but no category is claimed: the construction, its multi-target exposure and its one-time-signature and pruning rules have not been analysed against the category definitions.
- **Collisions of the message digest.** Unforgeability does not rest on them. Only a dishonest key owner gains from two messages whose digests agree in the 199 bits that signing reads (see [Security goals](#security-goals)). The algorithm of Brassard, Høyer and Tapp needs about 2^66 queries for that (2^(n/3)) and as much quantum-accessible memory. Classical search needs about 2^100.

## What is and is not proven

No proof covers the whole scheme. The table lists each component, what it needs and which published proof comes closest.

| Component | Assumption | Closest published proof | Gap |
| --- | --- | --- | --- |
| FORS, 15 trees of height 11 | Secrets from F are pseudorandom. F, H and T resist second preimages at addressed targets. A fresh digest is unlikely to land on revealed secrets (the signing lifetime above). | SPHINCS+ ([ePrint 2019/1086](https://eprint.iacr.org/2019/1086)) and its tight proof by Hülsing and Kudinov ([ePrint 2022/346](https://eprint.iacr.org/2022/346)), for FORS with tweakable hashes | No bound is computed for these parameters, 20-byte nodes or this BLAKE2 instantiation. The open Lean work ([pull request 5](https://github.com/valargroup/bonsai/pull/5), [pull request 7](https://github.com/valargroup/bonsai/pull/7)) bounds FORS coverage in a model where signing views are independent, and the chance that a fresh hash reply matches a recorded one-time encoding. It does not prove unforgeability, and it models the earlier 7,860-byte construction. |
| Fixed-sum one-time signatures with a zero leading bit | Chains resist preimages. The digit hash resists a targeted match on all 160 bits. Every signer uses the smallest counter. | SPHINCS+C ([paper](https://csrc.nist.gov/csrc/media/Events/2022/fourth-pqc-standardization-conference/documents/papers/sphincs-plus-c-pqc2022.pdf), Theorem 5.2 and appendix B) | SPHINCS+C hashes the signed node and counter under a tweak of its own. Here the digit hash shares address type 0 and its words with the first step of chain 0, and only its label and input length set it apart. The leading-bit rule and these parameters have no computed bound. No verifier can check the smallest-counter rule. |
| Hypertree of heights 16, 9 and 9 | H resists second preimages at addressed targets. | The same SPHINCS+ proofs, for hypertrees of tweakable hashes | As for FORS: no bound for this instantiation and these heights. |
| Derived siblings of pruned keys | keyed BLAKE2b-512 under SK.prf is a pseudorandom function. | None | Open. One-time keys of the upper layers sign roots that include these nodes. |
| Message hash, randomizer and digest | keyed BLAKE2b-512 under SK.prf is a pseudorandom function. The digest behaves like a random function of its input. | The SPHINCS+ proofs, which assume a pseudorandom randomizer and interleaved target subset resilience of their own message hash | The layout differs, with two stages. A regular signer keeps the first of about 1,024 candidates whose position is live (fewer for larger pruning sizes), so the randomizer it publishes is not a plain pseudorandom output. Whether the SPHINCS+ argument carries over is not shown. |

## Assumptions and limits

- The tree hashes require pseudorandom secret derivation and second-preimage resistance across addressed targets. The raw 160-bit preimage exponent alone does not bound the complete construction.
- The keyed BLAKE2b randomizer is assumed unpredictable to a chosen-message adversary. A regular key accepts one in 1,024 positions on average, a key of pruning size $b < 16$ one in $2^{19-b}$, and a high-volume key its first position. Ordinary FORS grinding is zero at every pruning size.
- Every valid one-time signature requires a zero leading digit-hash bit and digit sum 232 across the remaining 53 digits. Raising one digit requires lowering another, which requires a chain preimage. The digit hash shares an address type with a chain step, with distinct input lengths and prefixes. [SPHINCS+C](https://csrc.nist.gov/csrc/media/Events/2022/fourth-pqc-standardization-conference/documents/papers/sphincs-plus-c-pqc2022.pdf)
- The fixed-sum argument needs the digit hash to resist a targeted match on all 160 bits, the leading bit included. Given one revealed digit set, a forger who finds another node and counter whose digit hash has a zero leading bit and exactly those digits needs no chain preimage.
- Each one-time key releases exactly one digit set. Every one-time key always signs the same node, so this holds while every signer uses the smallest qualifying counter and computes that node correctly ([specification, section 5](spec.md#5-signing)). A signer that searches counters in another order or skips a counter breaks it, and every signature it produces still verifies. Both derived seeds depend on the entire secret, so changing either half changes the one-time keys too. With two digit sets an attacker knows each chain at the lower digit and forges a one-time signature for that key in about 2^62 hash trials (median). With three, about 2^41. Verifiers do not check counter minimality.
- Each key's public seed is uniformly random and belongs to no other key ([specification, section 4](spec.md#4-key-generation)). Keys that share a seed share every hash function and so pool their second-preimage targets. Nothing in a public key or signature shows whether its seed was chosen this way.
- Multi-key and whole-scheme bounds remain open, and the quantum figures above are generic. The leading-bit rule, fixed sum and pruning at all three layers require analysis for this construction.

## Signing devices

These points concern a device that holds a real key. They do not affect verifiers.

- **Fault injection.** Signing is deterministic and the firmware streams the signature as it computes it. In this family of schemes, one corrupted tree computation makes a one-time key sign two different values, and the faulty signature still verifies. A few such signatures let an attacker forge (Castelnovi, Martinelli and Prest, Grafting Trees, [ePrint 2018/102](https://eprint.iacr.org/2018/102); Genêt, Kannwischer, Pelletier and McLauchlan, [ePrint 2018/674](https://eprint.iacr.org/2018/674)). The known defence is to compute each tree twice and compare, which roughly doubles signing time (Genêt, On Protecting SPHINCS+ Against Fault Attacks, [ePrint 2023/042](https://eprint.iacr.org/2023/042)). A fault that only disturbs the one-time counter search, for example by skipping the smallest qualifying counter, gives a valid signature that releases a second digit set. Verifying the signature before releasing it does not detect this. Only computing it twice and comparing does. The Ledger test firmware does neither.
- **Key material in memory.** The reference signer wipes its copy of the key input, the tags used to derive the seeds, FORS secrets, secret chain values and temporary signature buffers on return or panic unwinding. It wipes both heap-allocated seeds when the signing key drops. Callers must wipe their own copies of the input. Overwriting keyed BLAKE2b states is best effort because the underlying hash library provides no wipe. Moves, hash input buffers and compression routines can leave copies on the stack. Aborting a process skips destructors.
- **Power analysis.** The secret seed is hashed with a known, changing address tens of thousands of times per signature, the setting of published attacks on this family (Kannwischer, Genêt, Butin, Krämer and Buchmann, Differential Power Analysis of XMSS and SPHINCS, COSADE 2018). The Ledger test firmware's hashes have no power-analysis countermeasures, and it does not wipe key material.
- **The Ledger test firmware uses public test seeds.** Anyone can sign with its keys. It asks for no confirmation on the device.

## Related work

- [NIST SP 800-230, initial public draft](https://csrc.nist.gov/pubs/sp/800/230/ipd) (April 2026) adds six SLH-DSA parameter sets limited to 2^24 signatures per key, with smaller signatures and faster verification than the FIPS 205 sets.
- Kudinov and Nick, Hash-based Signature Schemes for Bitcoin, [ePrint 2025/2203](https://eprint.iacr.org/2025/2203), study SPHINCS+ variants with limited signature counts for Bitcoin and report signatures of roughly 3.4 to 4.0 KB at 128-bit hashes.

ZPQ-B2SB-160 signatures are larger than both because nodes are 160 bits wide and because its base-8 chains were chosen to keep signing fast on a hardware wallet.
