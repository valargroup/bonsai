# Proofs

The files of `BonsaiProof/` prove theorems about the definitions of [`BonsaiSpec/`](../BonsaiSpec): the hash-generic specification in `BonsaiSpec/Scheme` and the games, notions and security statements in `BonsaiSpec/Security`. They are organized in one folder per layer: first `Generic/` and `Numerics/`, then `Scheme/`, then `StandardModel/`, `ROM/` and `Compression/`. The theorems that the development claims are declared in [`Theorems.lean`](Theorems.lean), each at its full type, with a proof of one line that names the theorem of these folders that carries the proof; a `#release` line of [`fv/Audit.lean`](../Audit.lean) checks the statement and the axioms of each release theorem. The labels in the docstrings, such as L2 or L3, name items of the roadmap [`fv/sphincs-roadmap.typ`](../sphincs-roadmap.typ), and "spec section" refers to [`docs/spec.md`](../../docs/spec.md).

## Import order

A file imports the specification, Mathlib, VCVio, the files of its own layer and the files of earlier layers, never a file of a later layer. So `Scheme/` uses `Generic/`, and `Generic/` imports neither `Scheme/` nor the specification.

The modules of `Generic/`, `Numerics/` and `Scheme/` are below the ROM line: they do not import, even transitively, the random-oracle declaration `BonsaiSpec/Security/Oracle.lean`, `ROM/` or `Compression/`. [`scripts/ci_checks.py`](../scripts/ci_checks.py) checks this (`STANDARD_MODEL` and `ORACLE_MODULES`).

The namespaces follow the folders: a file `Generic/X.lean` declares in `BonsaiProof.Generic.X`, and a file of `Scheme/` in `BonsaiProof.Scheme` or a namespace below it. `Codec.lean` declares in `BonsaiProof.Scheme.SpecLemmas`, the namespace of `SpecLemmas.lean`, which imports it.

## Files

```
BonsaiProof/
  Generic/                 -- lemmas for any step function, any tree and any hash; imports only Mathlib
    ChainComposition.lean  -- L2: `chain` for an arbitrary step function, and its composition `chain_chain`
    MerkleExtraction.lean  -- L3: the full tree `node`, the path fold `fold` and the event `PathCollision`; `fold_cases_above`, `fold_eq_node_cases`, `fold_eq_fold_cases`
    PrunedExtraction.lean  -- L3P: the leftmost nodes `spine` and the virtual tree `prunedNode` of a pruned tree; `pruned_fold_cases`, and `pruned_fold_cases_of_le`, L3 for a custody key
  Scheme/                  -- lemmas about `BonsaiSpec/Scheme` with any deterministic hash family (`Hashes Id`), and completeness
    Bits.lean              -- `bit`, `bits`, `digit`, `digits` and the FORS indices; a node is determined by its bits (`node_eq_of_bits`), or by its leading bit and its 53 digits (`eq_of_bit0_digits`); qualifying digit hashes
    Positions.lean         -- `position`, the path of positions `pathPos`, the layers `sigLayer` of a signature, the live positions `Live`, the mask `0xFE008080` (`isLive_iff`) and `live_of_acceptsPosition`
    Sizes.lean             -- the sizes (`signatureBytes_eq` and the lemmas named `_val`), the offset table of spec section 7 (`offset_table`) with its tiling equations, and the 2^23 live positions (`card_isLive`)
    Codec.lean             -- the codec of signatures and public keys: `ReadsAt`, the fields at their offsets, `Signature.decode_encode`, `PublicKey.decode_encode`, `messageWithContext_inj`, `verify_eq_true_iff`
    SpecLemmas.lean        -- the counter search, the Merkle trees (`subtree_fst`, `rootFromPath_run`, `prunedSubtree_fst`), the chains (`chain_run`), and the components of the signer and of the verifier
    OneTimeUse.lean        -- OTS1 and OTS2: a one-time key signs one node (`signMessageWithContext_signedAt`) and releases one counter and one set of chain values (`otsCounter_eq_some`, `signDetail_release_unique`)
    Functional.lean        -- completeness (`sign_complete`, `verify_sign`), determinism of signing (`sign_deterministic`), the verifier's independence of the key mode (`verify_mode_independent`), the sizes of a signature and a public key
  Theorems.lean            -- the released theorems, each at its full type, with a proof of one line that names the theorem that carries the proof
```
