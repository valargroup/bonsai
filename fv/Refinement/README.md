# Refinement of the Rust verifier

The files of `Refinement/` prove that the Rust function `verify` of [`src/verify.rs`](../../src/verify.rs) computes the verifier of the specification, [`BonsaiSpec.Concrete.verify`](../BonsaiSpec/Concrete/Scheme.lean). The proof is about the Lean model of the Rust code in [`Extracted/`](../Extracted), which [`scripts/extract.sh`](../scripts/extract.sh) generates with Charon and Aeneas. The section "The Rust verifier" of [`fv/README.md`](../README.md) says what the theorem guarantees and what it trusts.

## Import order

`Bytes.lean` imports only the Aeneas library, and `Extracted/FunsExternal.lean` imports it. Every other file imports the model `Extracted/Funs.lean` and the specification. The proof files form a chain: `Convert`, `Core`, `Hash`, `Wots`, `Fors`, `Verify`. `Theorems.lean` imports `Verify.lean`, and no file of `Refinement/` imports it: it holds the statements and the released theorems, so the theorem of a proof file states the equation of its statement written out. No file imports `BonsaiSpec/Security` or `BonsaiProof/`.

The definitions of the model are in the namespace `zpq_blake2_160`, the name of the crate. The files of `Refinement/` declare in `Refinement`, and `Bytes.lean` in `Refinement.Bytes`.

A lemma named `f_spec` is about the function `f` of the model. It has the form `f args ⦃ r => P r ⦄`: the model returns a value `r`, and `P r` holds. The tactics `step` and `step*` of the Aeneas library apply these lemmas to the calls of a function body.

## Files

```
Extracted/
  Types.lean                    -- generated: the types of the model
  Funs.lean                     -- generated: `verify` and the functions it calls
  TypesExternal_Template.lean   -- generated, not built: the opaque types as axioms
  FunsExternal_Template.lean    -- generated, not built: the opaque functions as axioms
  TypesExternal.lean            -- trusted: the BLAKE2 states and the array iterator
  FunsExternal.lean             -- trusted: the nine BLAKE2 methods, `Position::new`, `MessageWithContext::new`, and six functions of `core`
Refinement/
  Bytes.lean       -- trusted: `byte`, `ofSlice`, `ofArray`, `toArray` between the byte types of the model and of the specification
  Convert.lean     -- the values of the model as values of the specification (`node`, `u32`, `PosRel`, `HashesRel`, `pkOf`); lemmas about bytes, bits, big-endian words, `rootFromPath` and `chain`
  Core.lean        -- the functions of `core` that `FunsExternal.lean` defines: `fold` over a range, the sum of a slice, `next` of `RangeFrom`, array and slice equality
  Hash.lean        -- `src/hash.rs`: the reader, `bits`, positions and addresses, F, H and T, `fold_path`, the message digest
  Wots.lean        -- `src/wots.rs`: chains, the digit hash, the digit sum, the one-time public key from a signature
  Fors.lean        -- `src/fors.rs`: the FORS public key from a signature
  Verify.lean      -- `src/verify.rs`: one layer, the layer loop, `verify_sized`, and `verify_eq`, the proof of `VerifyRefines`
  Theorems.lean    -- reviewed: the statement `VerifyRefines` and the released theorem `verify_refines`
```

## Trusted files

The theorem is about the model in `Extracted/`. Three hand-written files connect the model and the statement to the Rust code, and the theorem says what the Rust code does only if they are correct:

- `Extracted/TypesExternal.lean` defines the types that the extraction leaves opaque: the BLAKE2 states and the array iterator.
- `Extracted/FunsExternal.lean` defines the functions that the extraction leaves opaque: the nine BLAKE2 methods, with BLAKE2 of [`BonsaiSpec/Concrete/Blake2.lean`](../BonsaiSpec/Concrete/Blake2.lean), the constructors `Position::new` and `MessageWithContext::new`, and six functions of `core` that the Aeneas library does not define. A definition returns `ok v` only where the Rust function returns `v`, and it fails where the Rust function panics.
- `Bytes.lean` defines `ofSlice` and the other conversions between the byte types of the model and of the specification. The statement reads its four arguments through `ofSlice`.

These files are trusted, not proven. A definition in them is correct if it has the behaviour of the Rust item, the `blake2` crate or the Aeneas library that it stands for, and that is a comparison with code outside the Lean development. They are not in [`fv/REVIEWED`](../REVIEWED). `REVIEWED` records `Theorems.lean`, whose statement a reviewer reads. The section "The Rust verifier" of [`fv/README.md`](../README.md) lists the other trusted parts: Charon and Aeneas, the Aeneas Lean library, the `blake2` crate, the Rust compiler and the Lean kernel.

## How the proof follows the Rust code

- **Loops.** Aeneas translates each `for` loop to a function `loop body state`. The lemma of a loop gives an invariant and a measure (`loop.spec_decr_nat`). The lemma of the function then follows from the lemma of its loop.
- **Iterators.** The Rust code keeps its iterators, and the model has them. `bits` is a `fold` over a range with a closure. `digit_sum` is `iter().sum()`. `fold_path` loops over `(1..).zip(path.chunks_exact(N))`. The layer loop of `verify_sized` loops over `HEIGHTS.into_iter().enumerate()`. `Core.lean` and the lemmas `zip_next_spec` and `heights_next_spec` give the behaviour of each.
- **The signature reader.** `Reader` holds the part of the signature that is not read yet. Each lemma states the remaining bytes as `List.drop` of the signature, so a field that the Rust code reads in order is the field that the specification reads at a fixed offset.
- **BLAKE2.** `HashesRel` says that the two states of `Hashes` have the default personalization and have compressed the seed block. With it, `Hashes.f_spec`, `Hashes.h_spec` and `Hashes.t_spec` give F, H and T of the specification. The message digest goes through the bytes written to a `PersonalizedBlake2b512` (`written`). The digit hash goes through `DigitSearch.new_spec` and `DigitSearch.digest_spec`: the two calls hash the four counter bytes in two parts.
- **The digit hash address.** `FunsExternal.lean` writes the address in the first block of the digit hash with the address encoding of the specification. `digitSearch_address` proves that it is the address that the model of `Position::address` returns, for every position.
- **Layers.** `layersFrom` is the three layers of `verifySignature` as a recursive function. `verify_sized_loop_spec` relates the loop from layer `l` to `layersFrom` for the remaining layers. After layer 2 the reader is empty, so the `debug_assert!` holds.
