# Formal Verification of Bonsai

## Background

Apple's [verification of `corecrypto`](https://security.apple.com/blog/formal-verification-corecrypto/) checks the portable C code against NIST FIPS 203 and 204. It also checks that the ARM64 replacements match the C subroutines.

H = human-written artifacts, G = generated artifacts, T = trusted components.

Isabelle proof scripts are H. The [Isabelle kernel](https://isabelle.in.tum.de/overview.html) (T) checks the logical inferences.

### Portable C correctness

Apple writes the Cryptol model by hand from the portable C code.

```text
[NIST FIPS 203/204 (H)] -- (manual) --> [Isabelle FIPS spec (H)]                        [Cryptol implementation model (H)]      [Portable C (H)]
                                          ^           ^                                         |                  ^                   |
                                          |           |                              cryptol-to-isabelle (T)       |               Clang (T)
                                          |           |                                         v                  |                   v
                                          |           |                             [Cryptol in Isabelle (G)]      |             [LLVM IR (G)]
                                          v           |                                         ^                  |                   ^
                       [ML-KEM security proof* (H)]   +----- Isabelle refinement proof (H) -----+                  +----- SAW (T) -----+
```

Paired upward arrows point to the two artifacts that a proof or check relates.

Isabelle proves that the translated Cryptol model refines the Isabelle FIPS spec. SAW checks the C code in LLVM IR against the Cryptol model. Together these checks establish functional correctness for the inputs that Apple's proofs cover, under Apple's stated assumptions.

The asterisk marks a possible extension to Apple's workflow. A human-written Isabelle proof could use the FIPS 203 model to prove IND-CCA security under stated cryptographic assumptions.

### Portable C and ARM64 equivalence

```text
   [Portable C subroutine (H)]                     [ARM64 replacement (H)]
                |                                             |
         AutoCorres2 (T)                          Isabelle ARM64 model (T)
                v                                             v
       [C in Isabelle (G)]                         [ARM64 in Isabelle (G)]
                ^                                             ^
                +------ Isabelle equivalence proof (H) -------+
```

Isabelle uses `refine_arm64` to help prove that each ARM64 replacement is equivalent to its C subroutine. Apple combines that result with the C correctness proof.

## Bonsai's FV Pipeline

A = AI-assisted Lean source. The Lean kernel (T) checks the proofs.

```text
                                                                              +-------------------------------------------------------------+
                                                                              |                                                             |
[Bonsai design] -- auto-fv --> [Hash-generic Lean spec (A)]        [BLAKE2b/s in Lean (A)]               [Rust implementation (H)]          |
                                     |           |                            |                               ^              |              |
                                     |           +--------------+-------------+                               |         Charon (T)          |
                                     |                     Instantiate                                        |              v              |
                                     |                          v                                             |   [MIR-derived LLBC (G)]    |
                                     |               [Bonsai Lean impl (A)]                                   |              |              |
                                     |                  ^              |                                      |         Aeneas (T)          |
                                     |                  |        Vectors.lean                                 |              v              |
                                     |                  |              v                                      |  [Rust model in Lean (G)]   |
                                     |                  |       [kat.json (G)] --- Rust differential tests ---+              ^              |
                                     |                  |                                                                    |              |
                                     |                  +-------------------- Lean refinement proofs (A) --------------------+              |
                                     v                                                                                                      |
+-------------------------------------------------------+                                                                                   |
|               EU-CMA proofs (A)                       |                                                                                   |
| Standard-model bound in terms of primitive advantages |                                                                                   |
+-----------------------------+-------------------------+                                                                                   |
                              |                                                                                                             |
             +----------------+----------------------+                                                                                      |
             |                                       |                                                                                      |
             v                                       v                                                                                      |
    [ROM security bits]              [Compression-model security bits]   <------------ block construction + ideal compressions -------------+
```

The Lean specification implements the [Bonsai design](../docs/spec.md). The Lean development follows the mathematical roadmap [`sphincs-roadmap.typ`](sphincs-roadmap.typ), which lays out the reductions of the SPHINCS+ security proof and the places where Bonsai departs from them. The docstrings cite its items (D1, T6, T7, B6, ...).

## Layout

| Path | Lean library | Contents |
| --- | --- | --- |
| [`BonsaiSpec/Scheme/`](BonsaiSpec/Scheme) | `BonsaiSpec` | Hash-generic specification: parameters, addresses, WOTS+C, FORS, the hypertree, key generation, signing, verification and the signature codec |
| [`BonsaiSpec/Concrete/`](BonsaiSpec/Concrete) | `BonsaiSpec` | RFC 7693 BLAKE2s and BLAKE2b, and the scheme run with them |
| [`BonsaiSpec/Security/`](BonsaiSpec/Security) | `BonsaiProof` | Random-oracle declaration, EU-CMA experiment, hash-function notions, compression model, assumptions and security statements |
| [`BonsaiProof/README.md`](BonsaiProof/README.md) | | The proof folders file by file: the import order, the namespaces, and the main definitions and theorems of each file |
| [`BonsaiProof/Generic/`](BonsaiProof/Generic) | `BonsaiProof` | Results for any hash, any tree and any encoding: the extraction lemmas L1 to L5, WOTS-TW (T1, T2), WOTS+C (T8), the preimage results L6 and L7, and the target counts |
| [`BonsaiProof/Numerics/`](BonsaiProof/Numerics) | `BonsaiProof` | Arithmetic at Bonsai's parameters: the acceptance probability of the counter search, FORS coverage at the signing budgets, and the constants of the security bounds |
| [`BonsaiProof/Scheme/`](BonsaiProof/Scheme) | `BonsaiProof` | Lemmas about the specification: bits and digits, positions, sizes and layout, the codec, the parts of the signer and of the verifier, one-time use of the one-time keys, completeness, domain separation, the honest structure, extraction, and the hash calls of the signer |
| [`BonsaiProof/StandardModel/`](BonsaiProof/StandardModel) | `BonsaiProof` | The standard-model theorem T6-B: the game hops, the reductions to the hash-function notions, the bound, and the target and query counts of its adversaries |
| [`BonsaiProof/ROM/`](BonsaiProof/ROM) | `BonsaiProof` | The random-oracle model: generic lemmas about a lazily sampled random oracle, the EU-CMA experiment with the owner of every hash query, its run with the honest structure computed before the adversary, the extraction theorem on the run, the bound of each event of a winning run, and their sums by the direct finish and by the shared-budget finish, the security bounds of custody and regular keys |
| [`BonsaiProof/Compression/`](BonsaiProof/Compression) | `BonsaiProof` | The compression model: the compression experiment as an average over uniform compression tables, the hops of T6-B bounded against a lazily sampled compression function by counts of classes of compression queries, and the security bounds of custody and regular keys |
| [`BonsaiProof/Theorems.lean`](BonsaiProof/Theorems.lean) | `BonsaiProof` | The released theorems, each at its full type with a one-line proof |
| [`Audit.lean`](Audit.lean) | `BonsaiProof` | Internal audit: the release gate `#release`, one `#release` line for each release theorem, and the axioms of the standard-model theorem and of the main results that are not release theorems |
| [`Vectors.lean`](Vectors.lean) | executable `vectors` | Writes `vectors/kat.json` from the specification, or checks the file against it |
| [`scripts/ci_checks.py`](scripts/ci_checks.py), [`REVIEWED`](REVIEWED) | | Source checks and the hashes of the reviewed files |

## Specification

The specification in `BonsaiSpec/Scheme` takes the hash family as a parameter, `H : Hashes m` for a monad `m`, and uses Bonsai's fixed scheme dimensions. Every hash of the scheme is one of ten calls of four primitives, each with a personalization: unkeyed BLAKE2s-256 truncated to 20 bytes, unkeyed BLAKE2b-512, and BLAKE2b-512 keyed by 40 or by 20 bytes. A personalization is part of the point that a call evaluates, so calls with different personalizations are different functions. Signing and verification take a context of at most 255 bytes with the message. The same definition runs with BLAKE2 for the reference outputs and with hash oracles in the security games.

`BonsaiSpec/Concrete` defines BLAKE2 by RFC 7693, with the personalization field of the BLAKE2 specification, and checks it against the examples of the RFC and against digests computed with Python's `hashlib`. The [executable reference](BonsaiSpec/Concrete/Scheme.lean) is the BLAKE2 instance `Hashes.blake2` of the hash family and key generation, signing and verification with it; `BonsaiSpec/Scheme` imports no hash function. The `BonsaiSpec` library imports nothing beyond Lean's standard library.

## Vectors and completeness

Two checks say that the specification is the scheme and that it is consistent.

- **Vectors.** `lake exe vectors --check ../vectors/kat.json` computes [`vectors/kat.json`](../vectors/kat.json) from the specification with BLAKE2 ([`Vectors.lean`](Vectors.lean)) and compares it with the file byte for byte. The Rust tests write the same file from the Rust signer and fail when the file on disk differs. So the two agree on the 36 cases of the file: the public key, the derived seeds, the intermediate values and the 7,812 signature bytes of ten honest signatures, by regular and custody keys, with and without a context, and the verdict of `verify` on all 36, which include a signature with a wrong digit sum or a set leading bit in each layer, single-bit changes across the signature, the message and the public key, wrong lengths, and a context that is added, dropped, moved into the message or too long.
- **Completeness.** `completeness` in [`BonsaiProof/Theorems.lean`](BonsaiProof/Theorems.lean) is a release theorem: for every hash family, both key modes, every context of at most 255 bytes and every message, the bytes of a signature that `sign` produces under a key of `keyGen` are accepted by `verify` under the public key, the same context and the same message. Its proof is `verify_sign` in [`BonsaiProof/Scheme/Functional.lean`](BonsaiProof/Scheme/Functional.lean), over the lemmas of `BonsaiProof/Scheme/` and `BonsaiProof/Generic/`. It uses no property of the hash, so it holds for BLAKE2 and for the oracles of the security games alike.

The agreement of the vector files is strong evidence that the Lean specification and the Rust code compute the same scheme, but it is not unconditional: it covers these fixtures only, and says nothing about other keys, messages or contexts. The Lean specification is much shorter and cleaner than the Rust code, which is why it is the one to read.

## Generic results and numerics

The roadmap derives the security of SPHINCS+ from results that mention no scheme, and `BonsaiProof/Generic/` proves each of them once, for an arbitrary step function, tree, encoding or collection of tweakable hash functions. The extraction lemmas L1 to L5 are deterministic. They say what a verifying forgery contains: a strictly smaller digit in some chain (L1), the honest value or a collision on a chain (L2 and chain extraction), on a Merkle path (L3, with its form for a pruned tree), in a layer of the hypertree (L4) or in a FORS key (L5). The reductions bound an advantage by advantages against the notions of `BonsaiSpec/Security/Notions.lean`, for explicit adversaries and with no random oracle: `d` instances of WOTS-TW by SM-UD, SM-TCR and SM-PRE of the chain function (T1 and T2, `WotsTw.advantage_le`), WOTS+C by S-TCR(Prop) of the digit hash and WOTS-TW (T8, `WotsC.advantage_le`), and preimage resistance by SM-DSPR and three times SM-TCR, with opening queries (L7, `openPreAdvantage_le`) and without them (L6, `preAdvantage_le`). `TargetCounts.lean` defines the target counts of Table 2 of the roadmap for any parameters and evaluates them for Bonsai.

`BonsaiProof/Numerics/` has the arithmetic at Bonsai's parameters. The counter search of a one-time signature accepts a counter with probability `|S| / 2^160`, where `S` is the set of the vectors of 53 digits in base 8 with sum 232, so it takes between 4,140 and 4,141 trials on average (NUM1). The average fraction of the digests that the revealed FORS secrets cover is at most `2^-160` at the budget of `2^28` signatures of a custody key and of `2^21` signatures of a regular key (NUM2). The last two files evaluate the constants of the security bounds (NUM3). None of these results is a release theorem; `Audit.lean` prints the axioms of the main ones. [`BonsaiProof/README.md`](BonsaiProof/README.md) lists every file with its main definitions and theorems.

## Lemmas about the specification

`BonsaiProof/Scheme/` proves what the security proofs need to know about the specification itself. Every statement is for an arbitrary hash family in the monad `Id`, a deterministic function, with no oracle and no probability.

- **Domain separation.** Distinct calls of the table of spec section 3 evaluate distinct points: `Call.point` is injective (`point_injective` in [`Encodings.lean`](BonsaiProof/Scheme/Encodings.lean)), with no condition on the public seed or on the inputs. The proof is a decoder that reads a point back into its call. It tells the calls of one primitive apart by their personalization and, for the calls that share one, by the length of their input. The address encoding is injective, and two honest calls of F, H or T of one key with the same role and address are the same call (`HonestCall.eq_of_tweak_eq` in [`Classify.lean`](BonsaiProof/Scheme/Classify.lean)).
- **Extraction.** A signature that verifies under a key of `keyGen` shows one of a fixed list of events against the values that the honest signer computes: a collision of F, H or T, a collision of the digit hash, a hidden chain value, a preimage of a derived sibling, an exhausted counter search, or FORS secrets that are all honest (`extraction_keyGen` in [`Extraction.lean`](BonsaiProof/Scheme/Extraction.lean), from L1 to L5 of `BonsaiProof/Generic/`). [`ExtractionWotsForgery.lean`](BonsaiProof/Scheme/ExtractionWotsForgery.lean) states it with one event for a forgery against a one-time key, the form that the WOTS+C game counts.
- **The hash calls of the signer.** Every hash call of key generation and of signing is a call of the key, and an honest call if its role is F, H or T (`classified_keyGen`, `classified_sign`). The sequence of the calls of `sign`, without payloads, keys and outputs, is a function of the key mode, the public key, the message with its context, the signature and the number of rejected randomizer candidates (`observation_sign` in [`Leakage.lean`](BonsaiProof/Scheme/Leakage.lean)); a context of more than 255 bytes is refused before any hash call.
- **Congruences.** The honest computations give the same results under two hash families and two sets of secrets that agree where the computations use them (`Sim`, `SeedSim`), and when the secret values are read through an interface of cells (`Cells`). The specification commutes with monad morphisms (`Natural`). The game hops and the reductions of the security proofs are instances of these statements.

None of these results is a release theorem; `Audit.lean` prints the axioms of the main ones.

## The standard-model theorem

`BonsaiProof/StandardModel/` proves T6-B: Theorem T6 of the roadmap for Bonsai. For every hash family `H`, an arbitrary function, and every adversary `A`, the EU-CMA advantage of `A` in the experiment of `BonsaiSpec/Security/Games.lean`, with every hash query answered by `H`, is at most a sum of advantages against hash-function notions plus one term for exhausted counter searches. Each advantage is that of an explicit attack on one primitive, an adversary built from `A` and written out as a program:

| Term | Notion | What the attack does |
| --- | --- | --- |
| A-PRF-K, A-PRF-SEED, A-PRF-MSG and A-PRF-SIB | PRF, three advantages | tells the seed derivation from `K`, the secrets from SK.seed, or the randomizers and derived siblings from SK.prf, apart from random values |
| A-ITSR | ITSR | outputs a message whose FORS indices are all covered by the signed messages |
| A-TCR-F, A-TCR-H, A-TCR-T18, A-TCR-T53 | SM-TCR, five advantages: F has one at the FORS leaves and one in the chains | finds another input that collides with an honest call of F, H or T |
| A-PREU-H | SM-PRE with uniform targets | finds a pair of nodes that H maps to a derived sibling (regular keys; the term is 0 for a custody key) |
| A-STCR-G, A-UD-F, A-PRE-F | S-TCR(Prop), SM-UD, SM-PRE | forges a one-time signature: a collision of the digit hash, or an attack on a chain (T8 and T2) |
| A-FORS-SK | SM-DSPR and SM-TCR, by L7 | finds a FORS secret that no signature has revealed |

The table of [`AdvantageBound.lean`](BonsaiProof/StandardModel/AdvantageBound.lean) gives the term and the adversary of each game hop, and `bound` is their sum. The last term, `exhaustion H mode`, is the probability that some one-time key has no qualifying counter for the node that it signs. It depends on no adversary.

The theorem holds for any fixed hash family. It assumes nothing about BLAKE2 and uses no random oracle: it says that an attack on the signature scheme is an attack on one of the notions, with what advantage. A security level follows once each notion has a bound of its own, and the same inequality serves every model in which the notions are bounded. With classical generic bounds for the notions it would give about 155.67 bits for a custody key and about 155.59 bits for a regular key; [`CompositionalConstants.lean`](BonsaiProof/Numerics/CompositionalConstants.lean) has the arithmetic. With quantum generic bounds it would give a statement in the quantum random-oracle model, so the theorem is the route to one. This development proves neither set of generic bounds.

The proof works on the message with its context M', the byte string that the scheme hashes. An adversary of the experiment signs and forges pairs of a context and a message; [`ContextExperiment.lean`](BonsaiProof/StandardModel/ContextExperiment.lean) translates it into an adversary on M'. A signing query with a context of more than 255 bytes is refused before any reduction sees it, and a pair is fresh exactly when its M' is. The notions range over all byte strings M'.

The adversaries stay within the target counts of Table 2 of the roadmap at Bonsai's parameters, `q_4` to `q_8` and `q_sib` for the notions with targets, and `q_G`, `q_2` and `q_3` for the one-time signatures. For an adversary with at most `q_s` signing queries with a context of at most 255 bytes, the ITSR adversary makes at most `q_s` queries, and the PRF adversary for SK.prf makes at most `q_s` function queries for a custody key and `2^32 q_s` for a regular key, apart from the derived siblings. That PRF takes a role and input bytes, so the adversary evaluates BLAKE2b keyed by SK.prf only under the two personalizations of the scheme.

T6-B is not a release theorem: it is an inequality between advantages, not a security level. [`BonsaiProof/Theorems.lean`](BonsaiProof/Theorems.lean) states it for the two key modes (`t6b_custody`, `t6b_regular`), and `Audit.lean` prints its axioms.

## The random-oracle bounds

`BonsaiProof/ROM/` proves the security theorems of the two key modes in [`BonsaiProof/Theorems.lean`](BonsaiProof/Theorems.lean): `custody_release` and `regular_release`, and the same two statements at smaller constants, `custody_release_shared`, `regular_release_shared`, `custody_release_shared_prf` and `regular_release_shared_prf`. All six are release theorems.

**The model.** The experiment is single-key EU-CMA at the byte level, in the classical random-oracle model (`BonsaiSpec/Security/Games.lean`, `BonsaiSpec/Security/Oracle.lean`): every hash query of key generation, of the signing oracle, of the adversary and of the final verification is answered by a lazily sampled uniform function, one for each primitive, key and personalization. The adversary signs and forges pairs of a context and a message. Its cost `q` is the number of its hash queries, including those that verify its output, and `qs` is the number of its signing queries with a context of at most 255 bytes. A signing query with a longer context is refused without a hash query, and is not counted.

**The statements.** For `qs` within the signing budget of the key mode, `2^28` for a custody key and `2^21` for a regular key, the advantage is at most `c · q / 2^160 + η q qs`, and `η q qs ≤ 2^-160` for `q ≤ 2^160`. The lower-order term is the same for the three theorems of a key mode:

- custody: `η q qs = 2 / 2^1496310 + q · qs / 2^512 + (q + qs)² / 2^513`;
- regular: `η q qs = 2 / 2^1496310 + (q + 2^32 qs)² / 2^512 + (q + 2^32 qs)² / 2^513`.

| Theorem | Key mode | Finish | `c` | `160 − log₂ c` |
| --- | --- | --- | --- | --- |
| `custody_release` | custody | direct | `41/8 + 2/2^160` | about 157.64 |
| `regular_release` | regular | direct | `109/16 + 2/2^160` | about 157.23 |
| `custody_release_shared` | custody | shared budget | `25/8 + 2/2^160` | about 158.36 |
| `regular_release_shared` | regular | shared budget | `59/16 + 2/2^160` | about 158.12 |
| `custody_release_shared_prf` | custody | shared budget with the query keyed by SK.prf | `17/8 + 2/2^160` | about 158.91 |
| `regular_release_shared_prf` | regular | shared budget with the query keyed by SK.prf | `45/16 + 2/2^160` | about 158.51 |

A forger that succeeds with probability close to 1 therefore needs about `2^160 / c` hash queries, and `160 − log₂ c` is the security level in bits, against the 160-bit target of the specification. The three theorems of a key mode state one bound at three constants; the smallest constant gives the level of the key mode, about 158.91 bits for a custody key and about 158.51 bits for a regular key.

**The direct finish** proves `custody_release` and `regular_release`: every event of a winning run is bounded on its own, against all `q` hash queries, and the bounds are added. The run computes the honest structure of the key before the adversary starts, so that every honest value is in the cache of the oracle, with the owner of every hash query on record ([`DirectRun.lean`](BonsaiProof/ROM/DirectRun.lean)). By the extraction theorem on the run, a win shows one of six events:

| Event | Bound | File |
| --- | --- | --- |
| a collision with an honest call of F, H or T | `q / 2^160` | `CollisionBound.lean` |
| a second preimage of the accepted digit hash | `q / 2^160` | `DigitTarget.lean` |
| a hash query whose input is a hidden chain value or an unrevealed FORS secret | `q / 2^160 + q / 2^320 + 1 / 2^1496310` | `HiddenBound.lean` |
| an exhausted counter search | `1 / 2^1496310` | `Exhaustion.lean` |
| an output of H equal to a derived sibling | `q / 2^160` for a regular key, 0 for a custody key | `SiblingPreimage.lean` |
| a forged digest covered by the revealed FORS secrets | custody: `17/8 · q / 2^160 + q / 2^320` and the two 512-bit terms of `η`; regular: `45/16 · q / 2^160 + q / 2^320` and the two 512-bit terms of `η` | `CoverageCustodyBound.lean`, `CoverageRegularBound.lean` |

The constant is the sum of the linear terms: `41/8 = 3 + 17/8` for a custody key and `109/16 = 4 + 45/16` for a regular key, and the two terms `q / 2^320` give the summand `2/2^160` of `c` ([`DirectAssembly.lean`](BonsaiProof/ROM/DirectAssembly.lean), with the arithmetic of [`FinishConstants.lean`](BonsaiProof/Numerics/FinishConstants.lean)). Each of the two terms `q / 2^320` is the loss of the hop for the key `K` of the seed derivation: a hash query keyed by `K` has probability at most `q / 2^320`. A hash query keyed by SK.prf, or with the payload SK.seed at the address of a secret, has probability at most `q / 2^160 + q / 2^320` ([`KeyHops.lean`](BonsaiProof/ROM/KeyHops.lean)). In the coverage bound of a custody key, `17/8` is 1 for a query keyed by SK.prf, 1 for a guessed randomizer and `1/8` for the covered digests; for a regular key, whose signer searches for a randomizer with a live position, `45/16` is 1 for SK.prf, `25/16` for an accepted randomizer that the adversary prepared and `1/4` for the covered digests.

**The shared-budget finish** proves the four other theorems from the same events. The sum of the direct finish counts a query once for every class of events, but the one uniform answer to a query hits a target in at most one way. At the end of the phase before the adversary, the state of the oracle fixes at most one target node for every point: the accepted digit hash at a digit-hash point, the derived sibling at a point of H at its address, and otherwise the node of the honest point with the same role and address. So a collision with an honest call of F, H or T, a second preimage of the accepted digit hash and an output of H equal to a derived sibling have probability at most `q / 2^160` together ([`SharedBudget.lean`](BonsaiProof/ROM/SharedBudget.lean)). A point of a randomizer, of the first digest stage or of the digest has no target, and a query at such a point is charged for the randomizers instead: the guessed randomizers of a custody key are on the same budget, and with the accepted randomizers of a regular key the bound is `q / (2^160 − (q + 2^32))` ([`SharedRegular.lean`](BonsaiProof/ROM/SharedRegular.lean)), which is at most `23/16 · q / 2^160` wherever the whole bound is below 1. The hidden inputs, the exhausted searches, the covered digests and the query keyed by SK.prf keep their terms ([`SharedAssembly.lean`](BonsaiProof/ROM/SharedAssembly.lean)):

| Theorem | `c` without `2/2^160` | Shared budget | Hidden inputs | Query keyed by SK.prf | Covered digests |
| --- | --- | --- | --- | --- | --- |
| `custody_release_shared` | `25/8` | 1 | 1 | 1 | `1/8` |
| `regular_release_shared` | `59/16` | `23/16` | 1 | 1 | `1/4` |
| `custody_release_shared_prf` | `17/8` | 1 | 1 | on the shared budget | `1/8` |
| `regular_release_shared_prf` | `45/16` | `25/16` | 1 | on the shared budget | `1/4` |

The last two theorems also charge the query keyed by SK.prf to the shared budget. Its probability comes from the sampling of SK.prf, not from an answer of the oracle, so it is bounded in the run in which the oracle answers independently of SK.prf: there the key is independent of the query log, and the log, with the weight `ε` for every unkeyed entry before its first keyed entry and the weight 1 if that entry is keyed by SK.prf, has expectation at most `q · ε` for `ε ≥ 2^-160` ([`PrfCost.lean`](BonsaiProof/ROM/PrfCost.lean)). The run is stopped at its first query keyed by `K` or by SK.prf, and the charged queries of the other events are counted on the query log before that query ([`SharedPrf.lean`](BonsaiProof/ROM/SharedPrf.lean), [`SharedPrfAssembly.lean`](BonsaiProof/ROM/SharedPrfAssembly.lean)). For a regular key the constant of the shared budget is then `25/16`, the bound of `2^160 / (2^160 − (q + 2^32))` as long as `45 · q < 16 · 2^160`.

The event bounds are stated on the message with its context M', as the standard-model theorem is. The signing log of a run is read over M': a refused signing query has no entry in it, and the pair of a forgery is fresh exactly when its M' is.

## The compression-model bounds

`BonsaiProof/Compression/` proves `custody_releaseC` and `regular_releaseC`, the security theorems of the two key modes in the model of [`BonsaiSpec/Security/Compression.lean`](BonsaiSpec/Security/Compression.lean). There BLAKE2 is composed from two ideal compression functions, one for BLAKE2s and one for BLAKE2b, exactly as RFC 7693 composes it, and the adversary queries the compression functions directly. Its cost `q` is the number of its compression queries, including those that verify its output, and the message with its context of each signing query has fewer than `2^64` bytes. The model keeps the chaining values that the random-oracle model hides: the 256-bit chaining values of BLAKE2s and the 512-bit chaining values of BLAKE2b.

For `qs` within the signing budget, the advantage is at most `63/8 · q / 2^160` for both key modes, with `c₀ = 0` and no lower-order term: about 157.02 bits. The proof runs the game sequence of T6-B at the hash family of a uniform compression table ([`Averaging.lean`](BonsaiProof/Compression/Averaging.lean), [`IcmAssembly.lean`](BonsaiProof/Compression/IcmAssembly.lean)) and bounds each notion against a lazily sampled compression function by `2^-160` times the expected number of compression queries of a class. One compression query serves at most four of the notions: a final compression of F at a chain address serves SM-UD of its step, SM-TCR, and SM-PRE twice. The counts of the classes share the cost `q`, so to first order the notions cost `4 · q / 2^160`. Write `t = q / 2^160`. The other summands of `63/8` are products of `t` with the bounds of hops (SM-UD, the hidden inputs and the hop for SK.seed), which are large only where the whole bound is close to 1; the covered digests, `t/8` for custody and `t/4` for regular keys; and the terms of second order of the digit hash G and the lower-order terms (the 512-bit chaining values of BLAKE2b and the exhausted counter searches), each at most `t/16` ([`Release.lean`](BonsaiProof/Compression/Release.lean), with the arithmetic of [`IcmConstants.lean`](BonsaiProof/Numerics/IcmConstants.lean) and [`IcmTotal.lean`](BonsaiProof/Numerics/IcmTotal.lean)). An adversary of cost zero has advantage zero, since a verification without a compression query rejects.

## Security statements

`BonsaiSpec/Security` states what the development claims, as definitions of type `Prop`.

- `Statements.lean`: EU-CMA bounds for a single custody or regular key in the classical random-oracle model, completeness of the specification for every hash family, and the form of the standard-model statement, a bound by advantages against hash-function notions.
- `Games.lean` and `Oracle.lean`: the EU-CMA experiment over pairs of a context and a message, the adversary's cost, and the random oracles that replace the BLAKE2 primitives, one for each primitive, key and personalization.
- `Notions.lean`: the security notions of tweakable hash functions and keyed hashes that the standard-model statement uses.
- `Compression.lean`: the EU-CMA bounds with BLAKE2 built from two ideal compression functions and the cost counted in compressions.
- `Assumptions.lean`: everything that the security statements assume, with the place where each assumption is stated.

The release theorems are declared in [`BonsaiProof/Theorems.lean`](BonsaiProof/Theorems.lean), each at its full type, with a proof of one line that names the theorem that carries the proof: `completeness`, the six security theorems of the random-oracle model, `custody_release` and `regular_release` with their `_shared` and `_shared_prf` forms, and the two security theorems of the compression model, `custody_releaseC` and `regular_releaseC`. `Audit.lean` defines `#release thm`. It reads the declared type `Statement` of the theorem `thm` and accepts `thm` only if `Statement` is a release statement applied to closed arguments, `thm` has no hypotheses of its own, and `thm` depends on no axiom other than `propext`, `Classical.choice` and `Quot.sound`. `Audit.lean` has one `#release` line for each release theorem. After them come `#print axioms` lines for the generic results, the numerics and the main lemmas about the specification, then the standard-model theorem and the counts of its adversaries, then the bounds of the random-oracle model that the security theorems add up, and then the main results of the compression model; none of these is a release theorem.

## Checks

In `fv/`, `lake build --wfail` builds both libraries and the executable `vectors`, and checks every `#release` line. `lake exe vectors --check ../vectors/kat.json` checks the test vectors. `python3 -I scripts/ci_checks.py` runs the source checks: the files of `BonsaiSpec/` and `BonsaiProof/Theorems.lean` match their hashes in `REVIEWED`, no file contains `sorry`, an `axiom` declaration, `native_decide` or `bv_decide`, and the standard-model modules, which include `BonsaiProof/Generic/`, `BonsaiProof/Numerics/`, `BonsaiProof/Scheme/` and `BonsaiProof/StandardModel/`, do not import the random-oracle declaration. The three files that state the standard-model theorem about the experiment of `BonsaiSpec/Security/Games.lean` import the declaration and nothing else of the random-oracle model ([`BonsaiProof/README.md`](BonsaiProof/README.md)). The workflow [`fv.yml`](../.github/workflows/fv.yml) runs all three.
