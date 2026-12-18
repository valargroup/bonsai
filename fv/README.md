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
| [`Extracted/`](Extracted) | The Lean model of the Rust verifier, signer and key generation: `Types.lean` and `Funs.lean`, which Aeneas generates, and `TypesExternal.lean` and `FunsExternal.lean`, which define by hand the items that it leaves opaque |
| [`Refinement/`](Refinement) | The refinement proofs, and `Bytes.lean` and `Readers.lean`, which read Rust bytes and signing keys as values of the specification |
| [`Refinement/Theorems.lean`](Refinement/Theorems.lean) | The refinement statements, each with its release theorem |
| [`Audit.lean`](Audit.lean) | The release gate `#release`, the axioms of the main results, and the check that no file of `Extracted/` or `Refinement/` declares an axiom |
| [`Vectors.lean`](Vectors.lean) | Writes `vectors/kat.json` from the specification, or checks the file against it |
| [`scripts/extract.sh`](scripts/extract.sh) | Generates `Extracted/Types.lean` and `Extracted/Funs.lean` from `src/` with Charon and Aeneas, or checks them |
| [`scripts/ci_checks.py`](scripts/ci_checks.py), [`REVIEWED`](REVIEWED) | The source checks, and the hashes of the reviewed files |

Each file opens with a docstring that lists its statements. The labels in the docstrings, such as L2, T6 or D14, name items of the roadmap.

## What to review

A reader who wants to trust the development reads four things. If they are right and the build passes, the Lean kernel has checked everything else, up to the trusted parts of the refinement ([below](#refinement-of-the-rust-code)).

1. **The specification and the statements**, every file of `BonsaiSpec/`. `Scheme/` and `Concrete/` must be the scheme of [`docs/spec.md`](../docs/spec.md). In `Security/`, `Statements.lean` gives the form of every claim, `Games.lean` and `Oracle.lean` the EU-CMA experiment and the random oracles, `Compression.lean` the ideal compression model, and `Assumptions.lean` collects what the statements assume.
2. **[`BonsaiProof/Theorems.lean`](BonsaiProof/Theorems.lean)**: each release theorem at its full type. Its proof only names the theorem of `BonsaiProof/` that carries it.
3. **[`Refinement/Theorems.lean`](Refinement/Theorems.lean)**: each refinement statement, with the Lean model of a Rust function on one side and the specification with BLAKE2 on the other, and [`Refinement/Readers.lean`](Refinement/Readers.lean), which gives the key of the specification that a Rust signing key holds.
4. **[`Audit.lean`](Audit.lean)**: `#release thm` accepts `thm` only if its type is a release statement applied to closed arguments, it has no hypotheses of its own, and it uses no axiom other than `propext`, `Classical.choice` and `Quot.sound`. One `#release` line per release theorem, then `#print axioms` for the main results that are not release theorems. `#no_axiom_declared` checks that no file of `Extracted/` or `Refinement/` declares an axiom.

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

[`Refinement/Theorems.lean`](Refinement/Theorems.lean) relates the Rust code to the specification with BLAKE2. Each statement is about the Lean model of the Rust code that Aeneas generates from the crate with the feature `sign` alone, for 32-bit and 64-bit `usize`. The model of a function returns `ok v`, fails where the Rust code panics, or diverges, so a theorem that gives the result `ok v` rules out a panic and divergence.

| Theorem | Rust | Statement |
| --- | --- | --- |
| `verify_refines` | `verify` | For all four byte slices, `verify` returns the verdict of the specification's `verify`, without a panic. |
| `sign_refines` | `SigningKey::sign` | For every key that satisfies `KeyBuilt`, every message and every context, `sign` returns `Ok` with the encoding of the specification's signature under `secretKeyOf key`, `Err(ContextTooLong)` for a context of more than 255 bytes, and panics when a counter search exhausts its 2^32 counters, where the specification fails with `counterExhausted`. |
| `key_gen_refines` | `SigningKey::build` | For every mode, 40-byte secret and public seed, `build` returns a key without a panic. The key satisfies `KeyBuilt`, `secretKeyOf key` is `keyGen` of the same inputs, its public key is the encoding of the public key of `keyGen`, and the secret holds 40 zero bytes afterwards. |
| `key_gen_sign_refines` | `build`, then `sign` | The key that `build` returns signs as the key of `keyGen`, with no premise. |
| `leaf_chunks_refine` | `fill` of `SigningKey::leaves` | With `std`, the call of `fill` on chunk `i` writes chunk `i` of the leaves of the model. |

So the Rust verifier accepts exactly the signatures that the specification accepts. With `completeness`, the theorems also give one about the Rust code alone: the Rust verifier accepts every signature that the Rust signer makes with a key of `build`, for a context of at most 255 bytes.

The code that builds the bytes each BLAKE2 call takes is in the model, so these bytes are proven, not trusted. The theorems speak about the Rust code if these trusted parts are correct:

- Charon and Aeneas translate the Rust code faithfully, including the items of `core` and `zeroize` that `scripts/extract.sh` translates from their source, and the Aeneas Lean library models the functions of `core` and `alloc` that the model calls.
- `Extracted/TypesExternal.lean` and `Extracted/FunsExternal.lean` define the items that the translation leaves opaque: the BLAKE2 states of [`src/blake2_core.rs`](../src/blake2_core.rs), the only module that calls the `blake2` crate, and the functions of `core` and `alloc` that the Aeneas library lacks. For key generation they also define `PARAMETER_BLOCK`, the 171 bytes of `PUBLISHED_PARAMETER_BLOCK` (a compile-time `assert!` checks that the two are equal), and `drop(input)` of `build`, which wipes the secret. `Refinement/Bytes.lean` reads Rust byte slices and arrays as bytes. These files are not in `REVIEWED`: to check one is to compare it with the Rust code that it stands for.
- The `blake2` crate computes RFC 7693 BLAKE2, `zeroize` writes zeros, and `std::thread::scope` runs each call of `fill` once and returns after all of them. The Rust compiler and the Lean kernel are correct.

Not covered:

- The wipes that implicit drops run, such as those of `Zeroizing` and of the BLAKE2 states: the model has no implicit drops.
- `is_canonical` and the feature `trace`.
- The threads of a custody build with `std`, beyond `leaf_chunks_refine`.
- The code of the `blake2` crate, time, memory use and side channels.

## Checks

In `fv/`:

- `lake build --wfail` builds the three libraries and the executable `vectors`, and checks every `#release` line and the `#no_axiom_declared` line.
- `lake exe vectors --check ../vectors/kat.json` recomputes [`vectors/kat.json`](../vectors/kat.json) from the specification with BLAKE2 and compares it byte for byte. The Rust tests write the same file from the Rust signer, so the two agree on its 36 cases: the keys, the intermediate values, ten honest signatures, and the verdict of `verify` on all 36, most of them altered signatures, messages or contexts. This is evidence for these fixtures only, not a proof that the Rust code is the specification.
- `python3 -I scripts/ci_checks.py` checks the hashes in `REVIEWED` and rejects `sorry`, `axiom` declarations, `native_decide` and `bv_decide`. It also checks the *ROM line*: `Generic/`, `Numerics/`, `Scheme/`, `StandardModel/`, `Extracted/` and `Refinement/` never import the random-oracle declaration, so T6 holds for any hash function. The three files of `StandardModel/` that state T6 about the oracle experiment are listed as the only exception.
- `scripts/extract.sh --check` generates the model from `src/` with the Aeneas release that it pins and fails if it differs from `Extracted/`. A change to the Rust code that changes the model fails this check until the model and the proofs follow it.

The workflow [`fv.yml`](../.github/workflows/fv.yml) runs all four.
