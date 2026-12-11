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
| [`BonsaiProof/Generic/`](BonsaiProof/Generic) | `BonsaiProof` | Lemmas for any hash and any tree: chain composition, Merkle path extraction, and extraction on a pruned tree |
| [`BonsaiProof/Scheme/`](BonsaiProof/Scheme) | `BonsaiProof` | Lemmas about the specification: bits and digits, positions, sizes and layout, the codec, the parts of the signer and of the verifier, one-time use of the one-time keys, and completeness |
| [`BonsaiProof/Theorems.lean`](BonsaiProof/Theorems.lean) | `BonsaiProof` | The released theorems, each at its full type with a one-line proof |
| [`Audit.lean`](Audit.lean) | `BonsaiProof` | Internal audit: the release gate `#release`, one `#release` line for each release theorem, and the check that the refinement declares no axiom |
| [`Extracted/`](Extracted) | `Refinement` | Lean model of the Rust verifier and of the Rust signer: the files that Aeneas generates, and the hand-written definitions of the items that the extraction leaves opaque |
| [`Refinement/`](Refinement) | `Refinement` | Refinement of the Rust verifier and of the Rust signer: byte conversions, the proofs, and in `Theorems.lean` the statements `VerifyRefines` and `SignRefines` with the released theorems `verify_refines` and `sign_refines` ([`Refinement/README.md`](Refinement/README.md)) |
| [`scripts/extract.sh`](scripts/extract.sh) | | Generates the files of `Extracted/` from the crate with Charon and Aeneas, or checks them against it |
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

## Security statements

`BonsaiSpec/Security` states what the development claims, as definitions of type `Prop`.

- `Statements.lean`: EU-CMA bounds for a single custody or regular key in the classical random-oracle model, completeness of the specification for every hash family, and the form of the standard-model statement, a bound by advantages against hash-function notions.
- `Games.lean` and `Oracle.lean`: the EU-CMA experiment over pairs of a context and a message, the adversary's cost, and the random oracles that replace the BLAKE2 primitives, one for each primitive, key and personalization.
- `Notions.lean`: the security notions of tweakable hash functions and keyed hashes that the standard-model statement uses.
- `Compression.lean`: the same bounds with BLAKE2 built from two ideal compression functions and the cost counted in compressions.
- `Assumptions.lean`: everything that the security statements assume, with the place where each assumption is stated.

The release theorems are declared in [`BonsaiProof/Theorems.lean`](BonsaiProof/Theorems.lean), each at its full type, with a proof of one line that names the theorem that carries the proof; the first is `completeness`. `Audit.lean` defines `#release thm`. It reads the declared type `Statement` of the theorem `thm` and accepts `thm` only if `Statement` is a release statement applied to closed arguments, `thm` has no hypotheses of its own, and `thm` depends on no axiom other than `propext`, `Classical.choice` and `Quot.sound`. `Audit.lean` has one `#release` line for each release theorem.

## The Rust verifier

### Theorem

`verify_refines` in [`Refinement/Theorems.lean`](Refinement/Theorems.lean) states `VerifyRefines` of the same file, and its proof is `verify_eq` in [`Refinement/Verify.lean`](Refinement/Verify.lean):

```lean
∀ pk m ctx sig : Slice U8,
  zpq_blake2_160.verify.verify pk m ctx sig =
    Result.ok (BonsaiSpec.Concrete.verify (ofSlice pk) (ofSlice ctx) (ofSlice m) (ofSlice sig))
```

- The left side is the Lean model of `verify` in [`src/verify.rs`](../src/verify.rs). Aeneas generates the model from the Rust code.
- The right side is the verifier of the specification with BLAKE2.
- `pk`, `m`, `ctx` and `sig` are the public key, the message, the context and the signature. Each is a byte slice of any length. `ofSlice` gives the bytes of a slice.
- A model returns `ok v`, fails, or diverges. A model fails where the Rust code panics.

### Guarantees

For every public key, message, context and signature:

1. The Rust verifier returns a result. It does not panic. No index is out of bounds, no integer operation overflows, no `expect` fails and no `debug_assert!` fails. It does not run forever.
2. The result is the result of the specification's `verify` on the same bytes.

Thus the Rust verifier accepts a signature if and only if the specification accepts it. Each theorem about the specification's `verify` with BLAKE2 is also a theorem about the Rust verifier. One such theorem is `completeness`: for a context of at most 255 bytes, the Rust verifier accepts every signature that the specification's signer makes.

### Scope of the proof

The model contains `verify` and every function of the crate that `verify` calls. They are in `src/verify.rs`, `src/hash.rs`, `src/wots.rs`, `src/fors.rs` and `src/params.rs`. The model keeps their loops, iterators, closures, slice operations and integer operations.

The extraction gives no body to the nine methods that call the `blake2` crate: `Hashes::{new, f, h, t}`, `PersonalizedBlake2b512::{new, chain_update, finalize}` and `DigitSearch::{new, digest}`. [`Extracted/FunsExternal.lean`](Extracted/FunsExternal.lean) defines each of them as BLAKE2 of [`BonsaiSpec/Concrete/Blake2.lean`](BonsaiSpec/Concrete/Blake2.lean) on the bytes that the method hashes. The proof shows that the verifier calls them on the bytes, the key and the personalization that the specification hashes.

The model does not fix the width of `usize`: it is 32 or 64 bits. The proof holds for both widths.

### Trusted parts

The theorem is a statement about the model. It is a statement about the Rust code if these parts are correct:

| Part | What is trusted |
| --- | --- |
| Charon and Aeneas | The generated model has the behaviour of the Rust functions. |
| Aeneas Lean library | Its definitions of the functions of `core` that the model calls are correct: slices, arrays, integers, ranges and iterators. |
| [`Extracted/TypesExternal.lean`](Extracted/TypesExternal.lean), [`Extracted/FunsExternal.lean`](Extracted/FunsExternal.lean) | The hand-written definitions are correct for the Rust items that they replace. They are the nine BLAKE2 methods, the constructors `Position::new` and `MessageWithContext::new`, and six functions of `core` that the Aeneas library does not define. Each file states what its definitions mean. |
| [`Refinement/Bytes.lean`](Refinement/Bytes.lean) | `ofSlice` gives the bytes of a Rust slice. |
| [`Refinement/Theorems.lean`](Refinement/Theorems.lean) | The statement is the property that this section describes. |
| `blake2` crate | It computes RFC 7693 BLAKE2. |
| Rust compiler, Lean kernel | The compiled code has the behaviour of the Rust source. The kernel checks the proof. |

`Position::new` and `MessageWithContext::new` call no hash. They are opaque because Charon cannot name the two hash constructors of `src/hash.rs` without them (`scripts/extract.sh`).

`REVIEWED` records the hash of one hand-written file of this table, `Refinement/Theorems.lean`: a reviewer reads the statement and signs it off. The other three, `Extracted/TypesExternal.lean`, `Extracted/FunsExternal.lean` and `Refinement/Bytes.lean`, are trusted and are not in `REVIEWED`. They are the boundary between the model and the Rust code. The extraction gives no Lean body to the items that the first two define, and the statement reads every Rust byte slice through `ofSlice` of the third. A definition there is correct if it has the behaviour of the Rust item, the `blake2` crate or the Aeneas library that it stands for. To check this is to compare it with that code, not to read the Lean text alone, so a hash of the text does not record that check.

[`Audit.lean`](Audit.lean) checks `verify_refines` with `#release`: its type is `VerifyRefines`, a release statement, and it depends on no axiom other than `propext`, `Classical.choice` and `Quot.sound`. `#no_axiom_declared` checks that no file of `Extracted/` or `Refinement/` in the build declares an axiom.

### Not covered

- `is_canonical` and key generation. Signing is the subject of the section "The Rust signer".
- The feature `trace`. The model is the crate with the feature `sign` alone. The features `sign` and `std` do not change the functions of the verifier. The feature `trace` adds counter calls to them.
- The code of the `blake2` crate.
- Time, memory use and side channels.

### Rust constructs that Aeneas does not translate

The functions of the model do not use these constructs. If one of them uses such a construct, `scripts/extract.sh` fails or the generated model does not build.

- A mutable borrow that passes through generic code of `core`: `iter_mut().enumerate()`, `chunks_exact_mut(..).zip(..)`, and `bool::then` with a closure that holds a mutable borrow.
- Two borrows from one call, such as `split_at`, that are in use across a loop with an early `return`.

### Generated files

`scripts/extract.sh` writes `Extracted/Types.lean`, `Extracted/Funs.lean` and the two files named `_Template`. The templates list the opaque items as axioms. No library builds them, and no file imports them.

The script uses the Aeneas release `nightly-2026.12.08-0a8562f` (Charon 0.1.338) and the Rust toolchain `nightly-2026-11-25`. `lakefile.toml` requires the Aeneas Lean library at the commit of that release.

```sh
rustup toolchain install nightly-2026-11-25 --profile minimal -c rustc-dev,llvm-tools,rust-src
AENEAS_BIN=/path/to/aeneas-bin scripts/extract.sh           # write the generated files
AENEAS_BIN=/path/to/aeneas-bin scripts/extract.sh --check   # fail if they differ from src/
```

`AENEAS_BIN` is the directory of the unpacked release archive `aeneas-linux-x86_64.tar.gz`.

## The Rust signer

### Theorem

`sign_refines` in [`Refinement/Theorems.lean`](Refinement/Theorems.lean) states `SignRefines` of the same file, and its proof is `signingKey_sign_eq` in [`Refinement/Sign.lean`](Refinement/Sign.lean):

```lean
∀ (key : sign.SigningKey) (message context : Slice U8),
  KeyBuilt key →
  match BonsaiSpec.Concrete.sign (secretKeyOf key) (ofSlice context) (ofSlice message) with
  | .ok σ =>
    ∃ signature,
      sign.SigningKey.sign key message context = Result.ok (.Ok signature) ∧
      ofArray signature = σ.encode
  | .error .contextTooLong =>
    sign.SigningKey.sign key message context = Result.ok (.Err sign.Error.ContextTooLong)
  | .error .counterExhausted =>
    sign.SigningKey.sign key message context = Result.fail Error.panic
```

- `sign.SigningKey.sign` is the Lean model of `SigningKey::sign` in [`src/sign.rs`](../src/sign.rs). Aeneas generates the model from the Rust code. `sign` checks the context with `MessageWithContext::new` and calls `sign_choosing` with a closure that calls `honest_counter`, the counter rule of an honest signer: the leading bit of the digit hash is zero and the 53 digits sum to 232.
- `KeyBuilt key` is what the theorem assumes about the signing key: the hashes of the key are `Hashes::new` of its public seed, the first 20 bytes of its public key are that seed, and its field `top` holds the levels of the top tree that `SigningKey::tree` builds. `SigningKey::build` makes a key with these properties.
- `secretKeyOf key` ([`Refinement/Readers.lean`](Refinement/Readers.lean)) is the key in the specification: the mode, the public seed, SK.seed and SK.prf of the Rust key, and PK.root from the last 20 bytes of its public key.
- `BonsaiSpec.Concrete.sign` is the signer of the specification with BLAKE2. It returns a signature `σ`, whose encoding `σ.encode` has 7,812 bytes, or an error. `ofArray` gives the bytes of a Rust array.

### Guarantees

For every key that satisfies `KeyBuilt`, every message and every context:

1. If the specification returns a signature, `sign` returns `Ok`, and the bytes it returns are the encoding of that signature. It does not panic: no index is out of bounds, no integer operation overflows, no `expect`, `unwrap` or `assert!` fails. It does not run forever.
2. If the specification returns `contextTooLong`, for a context of more than 255 bytes, `sign` returns `Err(Error::ContextTooLong)`.
3. If the specification returns `counterExhausted`, when the randomizer search or one of the three one-time counter searches tried all 2^32 counters, `sign` panics, at the `unreachable!` after the randomizer loop or at the `expect` after the counter search of `wots_sign`.

### Scope of the proof

The model is the crate with the feature `sign` alone (`CARGO_ARGS` of [`scripts/extract.sh`](scripts/extract.sh)). It contains `SigningKey::sign` and every function of the crate that it calls, in `src/sign.rs`, `src/hash.rs`, `src/wots.rs`, `src/fors.rs` and `src/params.rs`. The model keeps their loops, the two nested `find_map` of the one-time counter search, closures, slice operations and integer operations.

- **Timing.** Without the feature `trace` the signer has no clock. Its stopwatch is `trace::NoClock`, a unit struct, and a lap returns `trace::Nanos`, also a unit struct. Aeneas translates both to `Unit`, so the times in the model are unit values, and nothing about timing is written by hand.
- **Threads.** Without the feature `std`, `SigningKey::leaves` fills the leaves of a tree on one thread. `sign_choosing` calls `SigningKey::tree` with one worker, so a build with `std` runs the same code when it signs.
- **Keyed BLAKE2b.** The signer computes the randomizer and the derived siblings of a regular key with `KeyedBlake2b` of [`src/backend.rs`](../src/backend.rs), keyed BLAKE2b-512. The extraction leaves `src/backend.rs` opaque, and [`Extracted/FunsExternal.lean`](Extracted/FunsExternal.lean) defines its four methods as keyed BLAKE2b of [`BonsaiSpec/Concrete/Blake2.lean`](BonsaiSpec/Concrete/Blake2.lean) on the bytes written. The signer also calls the nine BLAKE2 methods of the verifier. The proof shows that the signer calls each of them on the bytes, the key and the personalization that the specification hashes.

The model does not fix the width of `usize`: it is 32 or 64 bits. The proof holds for both widths.

### Trusted parts

The theorem is a statement about the model. It is a statement about the Rust code if these parts are correct:

| Part | What is trusted |
| --- | --- |
| Charon and Aeneas | The generated model has the behaviour of the Rust functions. This includes the items of other crates that `scripts/extract.sh` translates from their source (`INCLUDE`): `Zeroizing` with `new`, `deref` and `deref_mut`, `bool::then_some`, `Option::as_ref`, `&u32 & u32` and the bounds of `RangeTo`. |
| Aeneas Lean library | Its definitions of the functions of `core` and `alloc` that the model calls are correct: slices, arrays, vectors, integers, ranges and iterators. |
| [`Extracted/TypesExternal.lean`](Extracted/TypesExternal.lean), [`Extracted/FunsExternal.lean`](Extracted/FunsExternal.lean) | The hand-written definitions are correct for the Rust items that they replace. The signer relies on four groups. BLAKE2: the nine BLAKE2 methods of the verifier, and the type `KeyedBlake2b` with `personalized`, `update`, `finalize_into` and the derived `clone`. The constructors `Position::new` and `MessageWithContext::new`. Functions of `core` and `alloc`: the six of the verifier, and the default `Iterator::find_map`, `u32::count_ones`, `split_off_mut`, `as_flattened`, `Vec::as_slice` and `Vec::as_mut_slice`. The three `zeroize` functions, which fill fields of trait instances and which no function of the model calls. |
| [`Refinement/Theorems.lean`](Refinement/Theorems.lean), [`Refinement/Readers.lean`](Refinement/Readers.lean) | The statement is the property that this section describes. `KeyBuilt` states the premise on the key. `secretKeyOf` of `Readers.lean`, with `seedsOf`, `modeOf` and `node`, gives the key of the specification that the Rust key holds. |
| [`Refinement/Bytes.lean`](Refinement/Bytes.lean) | `ofSlice` and `ofArray` give the bytes of a Rust slice and of a Rust array. |
| `blake2` crate | It computes RFC 7693 BLAKE2, keyed and unkeyed. |
| Rust compiler, Lean kernel | The compiled code has the behaviour of the Rust source. The kernel checks the proof. |

`REVIEWED` records `Refinement/Theorems.lean`, and with it `KeyBuilt`, and `Refinement/Readers.lean`. `Readers.lean` is a file of its own because the proof files, which `Theorems.lean` imports, use its definitions too. The other hand-written files of the table are not in `REVIEWED`, for the reason that the section "The Rust verifier" gives.

[`Audit.lean`](Audit.lean) checks `sign_refines` with `#release`: its type is `SignRefines`, a release statement, and it depends on no axiom other than `propext`, `Classical.choice` and `Quot.sound`.

### Not covered

- Key generation: `SigningKey::build` and `SigningKey::from_seed`, the derivation of the seeds, the public key and the top tree. The theorem takes the key as given, and `KeyBuilt` states what it assumes. `KeyBuilt` does not relate PK.root, the last 20 bytes of the public key, to the top tree: the specification reads PK.root from `secretKeyOf key`, as the Rust signer reads it from the key.
- Wiping. The model has no drops, so the wipes that `Zeroizing`, `KeyedBlake2b` and `SigningKey` run when they are dropped are not in it, and the theorem says nothing about the secrets left in memory.
- Threads: the fill of the leaves on several threads, which a build with `std` runs when `SigningKey::tree` has more than one worker, as in key generation.
- The feature `trace`: the stopwatch with a clock, `SigningKey::sign_traced` and the counts of hash calls.
- The code of the `blake2` crate, and the code of the `zeroize` crate other than the items that `scripts/extract.sh` translates.
- Time, memory use and side channels.

## Checks

In `fv/`, `lake build --wfail` builds the three libraries and the executable `vectors`, and checks every `#release` line and the `#no_axiom_declared` line. `lake exe vectors --check ../vectors/kat.json` checks the test vectors. `python3 -I scripts/ci_checks.py` runs the source checks: the files of `BonsaiSpec/`, `BonsaiProof/Theorems.lean`, `Refinement/Readers.lean` and `Refinement/Theorems.lean` match their hashes in `REVIEWED`, no file contains `sorry`, `native_decide` or `bv_decide`, no file but the two generated templates contains an `axiom` declaration, no file imports a template, and the standard-model modules, which include `BonsaiProof/Generic/`, `BonsaiProof/Scheme/` and the refinement, do not import the random-oracle declaration. `scripts/extract.sh --check` checks that the generated files of `Extracted/` are the ones that Aeneas writes for the crate. The workflow [`fv.yml`](../.github/workflows/fv.yml) runs all four.
