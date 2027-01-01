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

| Path | Contents |
| --- | --- |
| [`BonsaiSpec/Scheme/`](BonsaiSpec/Scheme) | The hash-generic specification: parameters, addresses, WOTS+C, FORS, the hypertree, key generation, signing, verification and the signature codec |
| [`BonsaiSpec/Concrete/`](BonsaiSpec/Concrete) | RFC 7693 BLAKE2s and BLAKE2b, and the scheme run with them |
| [`BonsaiSpec/Security/`](BonsaiSpec/Security) | The random-oracle declaration, the EU-CMA experiment, the hash-function notions, the compression model, the assumptions and the security statements |
| [`BonsaiProof/`](BonsaiProof) | The proofs, one folder per layer: `Generic/` and `Numerics/` (no scheme), `Scheme/` (lemmas about the specification), `StandardModel/` (T6), `ROM/` (T8, T9) and `Compression/` (T10) |
| [`BonsaiProof/Theorems.lean`](BonsaiProof/Theorems.lean) | The release theorems, each at its full type with a one-line proof |
| [`Extracted/`](Extracted) | The Lean model of standard Bonsai verification, key generation and signing: `Types.lean` and `Funs.lean`, which Aeneas generates, and `TypesExternal.lean` and `FunsExternal.lean`, which define by hand the items that it leaves opaque |
| [`Refinement/`](Refinement) | The refinement proofs, and `Bytes.lean` and `Readers.lean`, which read Rust bytes and signing keys as values of the specification |
| [`Refinement/Statements.lean`](Refinement/Statements.lean) | The shared key invariant, signing relation and postconditions of serial key generation |
| [`Refinement/Theorems.lean`](Refinement/Theorems.lean) | The refinement statements, each with its release theorem |
| [`Refinement/Extracted/Simd/`](Refinement/Extracted/Simd), [`Refinement/Simd/`](Refinement/Simd) | The verifier with the `simd` feature and its [refinement proofs](#simd-verifier-refinement) |
| [`Audit.lean`](Audit.lean) | The release gate `#release`, the axioms of the main results, and the check that no module in either extraction or its proofs declares an axiom |
| [`Vectors.lean`](Vectors.lean) | Writes `vectors/kat.json` from the specification, or checks the file against it |
| [`scripts/extract.sh`](scripts/extract.sh) | Generates or checks `Types.lean` and `Funs.lean` for either feature set |
| [`scripts/ci_checks.py`](scripts/ci_checks.py), [`REVIEWED`](REVIEWED) | The source checks, and the hashes of the reviewed files |

Each file opens with a docstring that lists its statements. The labels in the docstrings, such as L2, T6 or D14, name items of the roadmap.

## What to review

A reader who wants to trust the development reads four things. If they are right and the build passes, the Lean kernel has checked everything else, up to the trusted parts of the refinement ([below](#refinement-of-the-rust-code)).

1. **The specification and the statements**, every file of `BonsaiSpec/`. `Scheme/` and `Concrete/` must be the scheme of [`docs/spec.md`](../docs/spec.md). In `Security/`, `Statements.lean` gives the form of every claim, `Games.lean` and `Oracle.lean` the EU-CMA experiment and the random oracles, `Compression.lean` the ideal compression model, and `Assumptions.lean` collects what the statements assume.
2. **[`BonsaiProof/Theorems.lean`](BonsaiProof/Theorems.lean)**: each release theorem at its full type. Its proof only names the theorem of `BonsaiProof/` that carries it.
3. **The refinement statements and handwritten models.** Read [`Theorems.lean`](Refinement/Theorems.lean) with [`Statements.lean`](Refinement/Statements.lean), [`Readers.lean`](Refinement/Readers.lean) and [`Bytes.lean`](Refinement/Bytes.lean). Compare [`TypesExternal.lean`](Extracted/TypesExternal.lean) and [`FunsExternal.lean`](Extracted/FunsExternal.lean) against the Rust they model. For the [SIMD verifier](#simd-verifier-refinement), also review the two external files in `Refinement/Extracted/Simd/`. The [scope and assumptions](#refinement-of-the-rust-code) below explain where extraction stops.
4. **[`Audit.lean`](Audit.lean)**: `#release thm` accepts `thm` only if its type is a release statement applied to closed arguments, it has no hypotheses of its own, and it uses no axiom other than `propext`, `Classical.choice` and `Quot.sound`. One `#release` line per release theorem, then `#print axioms` for the main results that are not release theorems. `#no_axiom_declared` checks that no module in either extraction or its proofs declares an axiom.

`REVIEWED` holds the hashes of the files of items 1 to 3 at their last review, and CI fails when one of them changes without a new sign-off.

## Release theorems

The security theorems are single-key EU-CMA bounds of the form `Adv ≤ c · q / 2^160 + η`, where `q` counts the adversary's hash queries (compressions in the compression model), the verification of its output included. The signing budget is `2^28` signatures for a custody key and `2^21` for a regular key. In the random-oracle model `η ≤ 2^-160` for `q ≤ 2^160`; in the compression model `η = 0`.

| Theorem | Model | `c` | `160 − log₂ c` |
| --- | --- | --- | --- |
| `completeness` | every hash family | | |
| `custody_release` | ROM, direct finish (T8) | `33/8 + 2^-160` | 157.96 |
| `regular_release` | ROM, direct finish (T8) | `11/2 + 2^-160` | 157.54 |
| `custody_release_shared` | ROM, shared budget (T9) | `17/8 + 2^-160` | 158.91 |
| `regular_release_shared` | ROM, shared budget (T9) | `9/4 + 2^-160` | 158.83 |
| `custody_releaseC` | ideal compression (T10) | `5/2` | 158.68 |
| `regular_releaseC` | ideal compression (T10) | `41/16` | 158.64 |

`Theorems.lean` also states the standard-model theorem T6 for both key modes (`t6_custody`, `t6_regular`). It bounds the advantage by advantages against hash-function notions, for any hash family. It is not a release theorem, since it gives no security level by itself.

## Refinement of the Rust code

Suppose you create a key, sign the message `b"pay 10"` with context `b"invoice"`, and send someone the signature and the 40 bytes from `key.public_key()`. If they pass those bytes, the same message and the same context to `verify`, will it return `true`?

**The serial model guarantees acceptance whenever signing succeeds.** That holds for every message and context. So when might you get no signature? Try a 256-byte context and the signer returns `ContextTooLong`. If a counter search tries all 2³² candidates without finding a match, the signer panics. The proof tells us what happens in each case. It says nothing about how likely exhaustion is.

### Following a key from creation to verification

Start in [`SigningKey::from_seed`](../src/common/sign.rs). Its one line calls `SigningKey::build` with two callbacks, one to choose the worker count and one to start a clock. **The proof starts inside `build`**, assumes both callbacks return, and covers the serial path for standard Bonsai in both regular and custody modes. A reviewer still needs to check the wrapper and its choice of callbacks.

Why prove anything about the inside of a key? The signer saves work by reusing a tree built during setup. Checking the root returned by `public_key()` alone would miss a wrong node in that cache. [`KeyBuilt`](Refinement/Statements.lean) describes the cached tree, prepared hash state and public seed the signer needs. The standalone signing proof assumes these agree. The key generation proof establishes that agreement from the original 40-byte secret, 20-byte public seed and mode.

Here is how to read the [released theorems](Refinement/Theorems.lean). Each row refers to the Lean model of the Rust calls in the middle column. The verifier results cover both extractions. The signing and key generation results cover the serial build.

| Released theorem | Rust | What Lean checks |
| --- | --- | --- |
| `key_gen_refines` | `SigningKey::build` → `key.public_key()` | The mode, derived seeds and root match the specification. The key satisfies `KeyBuilt`. The accessor returns the 20-byte public seed `S` followed by the 20-byte root `PK.root`. |
| `sign_refines` | `key.sign(message, context)` | Given `KeyBuilt`, all 7,812 signature bytes match the specification on success. An overlong context gives an error and counter exhaustion gives a panic. |
| `verify_refines` | [`verify(pk, message, context, signature)`](../src/common/verify.rs) | For any four byte slices, including malformed inputs, verification returns the specification's verdict without a modeled panic or divergence. |
| `verify_simd_eq` | `verify(…)` with and without `simd` | The two extracted functions return the same result on every input for either CPU dispatch outcome. |
| `verify_simd_refines` | `verify(…)` with `simd` | The SIMD build returns the specification's verdict without a modeled panic or divergence. |
| `key_gen_sign_refines` | `SigningKey::build` → `key.sign(…)` | The signing result agrees with the specification starting from the original inputs. The caller no longer has to assume `KeyBuilt`. |
| `key_gen_sign_verify` | `SigningKey::build` → `key.public_key()`, `key.sign(…)` → `verify(…)` | Whenever signing succeeds, verification accepts those signature and public key bytes for the same message and context. |

Why keep the individual results if we have the last row? Imagine a verifier that always returns `true`. It would pass the round trip. It would fail `verify_refines` as soon as the specification rejects an input. The last row uses [functional completeness](BonsaiProof/Scheme/Functional.lean) to connect the operations. The separate [security theorems](#release-theorems) address how hard it is to forge a signature.

### SIMD verifier refinement

[`verify_simd_eq`](Refinement/Theorems.lean) compares the two verifier models directly. It quantifies over the dispatch decision and all four input slices, including correctly sized but malformed signatures. Composing it with the scalar theorem `verify_refines` gives `verify_simd_refines`.

Run `scripts/extract.sh --simd` to translate the standard verifier with `--no-default-features --features simd`. Cargo enables `std` and `sign` transitively, but the sole extraction root is `verify::verify`. The resulting [model](Refinement/Extracted/Simd/Funs.lean) contains both the batched code and the scalar fallback. The extraction script qualifies `Prefix::absorb` where a local variable shadows the module. It also introduces a Lean `Dispatch` parameter so that every call to `lanes::available` sees the same arbitrary Boolean, as in the Rust `OnceLock`.

[The sharing script](scripts/share_simd.py) checks each shared declaration against the scalar extraction byte for byte before reusing it from the parent namespace. This lets the two proofs use the same address, context and truncation lemmas. The SIMD model keeps its own `Hashes` type and all functions that depend on it, including callers whose text is identical but whose callees differ.

The pinned extractor cannot translate the nested borrows in the original lane packing and FORS paths or the iterator borrows in the gather loops. The SIMD Rust code spells out one- and two-node copies, reads the FORS region as one slice and indexes the gather loops. The scalar extraction is unchanged.

Review [the external types](Refinement/Extracted/Simd/TypesExternal.lean) and [functions](Refinement/Extracted/Simd/FunsExternal.lean) against [`lanes.rs`](../src/lanes.rs). We assume detection returns normally and each selected kernel computes BLAKE2s for each input in order, including the last partial group. The model checks the final block length and the output count. It trusts the internal splitting into groups of 16, transposition and native instructions. The caller's choice of which chains to batch and where to put their digests is part of the extracted Rust.

| Step | What Lean checks today |
| --- | --- |
| [Hash inputs](Refinement/Simd/Hash.lean) | The seed prefix, address and node bytes, 42-byte F and 62-byte H lengths, and 20-byte truncation agree with the specification under the kernel assumption. |
| [WOTS](Refinement/Simd/Wots.lean) | `chain_ends_in_lanes_spec` proves all 53 endpoints, including empty batches. `wots_eq` checks the signature reads, compression, digit checks and reader position against the scalar call. |
| [FORS](Refinement/Simd/Fors.lean) | `Fors.fors_eq` proves recovery of the same key and consumption of 3,960 bytes. At each height, finishing each lane with its remaining siblings gives the corresponding scalar root. |
| [Verifier](Refinement/Simd/Verify.lean) | `layer_eq` lets both builds use the same [hypertree proof](Refinement/Verify.lean). `sized_eq` compares the fixed-size verifiers and `verify_eq` includes the public length checks. |

### Where the proof stops

**Which Rust do the release theorems cover?** [The extraction script](scripts/extract.sh) selects `--no-default-features --features sign` for serial standard Bonsai and `--no-default-features --features simd` for the second verifier. The proofs cover both 32-bit and 64-bit `usize`. Even if the worker callback returns three, the extracted code fills the leaves on one thread. The default `std` custody path can share that work across threads. To see the difference, the Rust test `uneven_parallel_chunks_match_serial_leaves` gives three workers eight leaves. They should start at leaves 0, 3 and 6 and handle three, three and two leaves respectively. Starting every worker at zero breaks the test while leaving the serial proof untouched. A passing test covers one split. It leaves other offsets, worker counts and schedules to check.

**What if the hash implementation changes?** Lean checks which bytes Rust feeds to BLAKE2. For example, [`parameter_block_spec`](Refinement/KeyGen.lean) checks the 171-byte [published Rust literal](../src/params.rs) against the specification and the model of the computed block. A [Rust compile-time assertion](../src/common/layout.rs) connects that literal to the actual computed block. The proof assumes that [the hash backend](../src/blake2_core.rs) computes the modeled BLAKE2 operations. Replacing its internals with AVX2 could leave every proof unchanged.

**How far is that from the executable?** [Charon](https://github.com/AeneasVerif/charon) reads Rust's intermediate representation (MIR) and [Aeneas](https://github.com/AeneasVerif/aeneas) translates it to Lean. The extraction script qualifies two names in `build` so Lean can tell the `mode` module apart from the argument of the same name. We rely on that translation, the [handwritten library models](Extracted/FunsExternal.lean), the [byte conversions](Refinement/Bytes.lean) and the Lean kernel.

Explicit SIMD in an extracted function can change the translation or prevent it from succeeding. A target-specific path disabled during extraction stays invisible. LLVM can also vectorize code later. Applying the result to a binary requires trusting the compiler. We have no comparison of the machine code before and after optimization.

**What happens to the secret?** The model assumes `drop(input)` returns normally. The theorem places no condition on the caller's buffer afterwards. A build that left the secret in memory could still satisfy the stated result. [Rust tests](../tests/zeroize.rs) check selected wipes. Neither explicit nor implicit erasure is proved.

**What about a restored key?** The combined results start from fresh key generation. Exporting leaves with `top_leaves` and restoring a key with `from_seed_and_top_leaves` require separate checks. Bonsai Lite, `trace`, `is_canonical`, seed generation, resource exhaustion, timing and side channels are also outside these statements.

## Checks

In `fv/`:

- `lake build --wfail` builds the three libraries and the executable `vectors`, and checks every `#release` line and the `#no_axiom_declared` line.
- `lake exe vectors --check ../vectors/kat.json` recomputes [`vectors/kat.json`](../vectors/kat.json) from the specification with BLAKE2 and compares it byte for byte. The Rust tests write the same file from the Rust signer, so the two agree on its 36 cases: the keys, the intermediate values, ten honest signatures, and the verdict of `verify` on all 36, most of them altered signatures, messages or contexts. This is evidence for these fixtures only, not a proof that the Rust code is the specification.
- `python3 -I scripts/ci_checks.py` checks the hashes in `REVIEWED` and rejects `sorry`, `axiom` declarations, `native_decide` and `bv_decide`. It also checks the *ROM line*: `Generic/`, `Numerics/`, `Scheme/`, `StandardModel/`, both extractions and their refinement proofs never import the random-oracle declaration, so T6 holds for any hash function. The three files of `StandardModel/` that state T6 about the oracle experiment are listed as the only exception.
- `scripts/extract.sh --check` generates the model from `src/` with the Aeneas release that it pins and fails if it differs from `Extracted/`. A change to the Rust code that changes the model fails this check until the model and the proofs follow it.
- `scripts/extract.sh --simd --check` checks `Refinement/Extracted/Simd/` the same way. Its external templates go to `target/aeneas/simd/`.

The workflow [`fv.yml`](../.github/workflows/fv.yml) runs all five.
