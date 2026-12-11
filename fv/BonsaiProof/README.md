# Proofs

The files of `BonsaiProof/` prove theorems about the definitions of [`BonsaiSpec/`](../BonsaiSpec): the hash-generic specification in `BonsaiSpec/Scheme` and the games, notions and security statements in `BonsaiSpec/Security`. They are organized in one folder per layer: first `Generic/` and `Numerics/`, then `Scheme/`, then `StandardModel/`, `ROM/` and `Compression/`. The theorems that the development claims are declared in [`Theorems.lean`](Theorems.lean), each at its full type, with a proof of one line that names the theorem of these folders that carries the proof; a `#release` line of [`fv/Audit.lean`](../Audit.lean) checks the statement and the axioms of each release theorem. The labels in the docstrings, such as L2, T8 or D14, name items of the roadmap [`fv/sphincs-roadmap.typ`](../sphincs-roadmap.typ), which the docstrings also call the notes; the keys in brackets, such as [HK22], are the sources in its table of sources; and "spec section" refers to [`docs/spec.md`](../../docs/spec.md). The labels NUM1, NUM2 and NUM3 name the numerical results, and the files of `Numerics/` define them.

## Import order

A file imports the specification, Mathlib, VCVio, the files of its own layer and the files of earlier layers, never a file of a later layer. So `Scheme/` uses `Generic/`, and `Generic/` and `Numerics/` import no file of `Scheme/`.

The files of `Generic/` on extraction and on the target counts, and the files of `Numerics/`, import only Mathlib. The files of `Generic/` that bound an advantage (WOTS-TW, WOTS+C, L6 and L7) also import VCVio and one file of the specification, `BonsaiSpec/Security/Notions.lean`. They use its generic part only: collections and members of tweakable hash functions and the experiments and advantages of the notions. No file of `Generic/` or `Numerics/` uses a definition of the scheme.

The modules of `Generic/`, `Numerics/` and `Scheme/` are below the ROM line: they do not import, even transitively, the random-oracle declaration `BonsaiSpec/Security/Oracle.lean`, `ROM/` or `Compression/`. [`scripts/ci_checks.py`](../scripts/ci_checks.py) checks this (`STANDARD_MODEL` and `ORACLE_MODULES`).

The namespaces follow the folders: a file `Generic/X.lean` declares in `BonsaiProof.Generic.X`, a file `Numerics/X.lean` in `BonsaiProof.Numerics.X`, and a file of `Scheme/` in `BonsaiProof.Scheme` or a namespace below it. The eight files of `Generic/` on WOTS-TW and WOTS+C, whose names begin with `Wots`, declare in one namespace, `BonsaiProof.Generic.Wots`: the structures `WotsTw` and `WotsC` and the declarations `WotsTw.…` and `WotsC.…` about them are spread over these files. `Codec.lean` declares in `BonsaiProof.Scheme.SpecLemmas`, the namespace of `SpecLemmas.lean`, which imports it.

## Files

```
BonsaiProof/
  Generic/                      -- results for any step function, any tree, any encoding and any collection of tweakable hash functions
    EncodingAntichain.lean      -- L1: `L1Property`; it holds for an injective encoding whose image is an antichain (`l1_of_antichain`, `l1_iff`) and for a fixed digit sum (`exists_lt_of_sum_eq`, `l1_of_sum_eq_fin`, `Vector.exists_lt_of_sum_eq`)
    ChainComposition.lean       -- L2: `chain` for an arbitrary step function, and its composition `chain_chain`
    ChainExtraction.lean        -- two chains with one end have one start or collide at a step (`chain_eq_cases`, `chain_extraction`)
    MerkleExtraction.lean       -- L3: the full tree `node`, the path fold `fold` and the event `PathCollision`; `fold_cases_above`, `fold_eq_node_cases`, `fold_eq_fold_cases`
    PrunedExtraction.lean       -- L3P: the leftmost nodes `spine` and the virtual tree `prunedNode` of a pruned tree; `pruned_fold_cases`, and `pruned_fold_cases_of_le`, L3 for a custody key
    HypertreeExtraction.lean    -- L4: an abstract layer `Layer` with `Layer.Sound`, verification `climb` through a list of layers, and `hypertree_extraction`
    ForsExtraction.lean         -- L5: `honestRoot`, `forgedRoot` and the four cases of `fors_extraction`
    TargetCounts.lean           -- the target counts `q1` to `q8` of Table 2 for parameters `Params`, with closed forms and bounds (`q5_eq`, `q1_lt`, `q8_le`); the values for Bonsai (`bonsai_counts`) and Bonsai's own counts `qK`, `qG`, `qSib` and `candidates`
    OpenPreFromDspr.lean        -- L7: the reductions `toTcr` and `toDspr`, and `openPreAdvantage_le`, T-openPRE ≤ SM-DSPR + 3 · SM-TCR
    PreFromDspr.lean            -- L6: `preAdvantage_le`, SM-PRE ≤ SM-DSPR + 3 · SM-TCR, from L7 for an adversary that opens nothing (`ofPre`, `openPre_ofPre`)
    WotsTw.lean                 -- T1: WOTS-TW over a collection (`WotsTw`, `WotsTw.Lawful`, `WotsTw.recover`) and what a forgery for one instance shows (`forgery_cases`, `preimage_of_reach`)
    WotsGames.lean              -- the game of D2 for `d` instances (`WotsTw.game`, `WotsTw.wots`, `WotsTw.advantage`), its hybrids `startAt`, and the adversaries `WotsTw.udRed`, `WotsTw.tcrRed`, `WotsTw.preRed`
    WotsHybrids.lean            -- the hybrid argument of T2: `prEvent_smUd_udRed`, `game_zero_le`
    WotsLastHybrid.lean         -- the last hybrid of T2: `game_last_le`, a win is a collision of SM-TCR or a preimage of SM-PRE
    WotsTwBound.lean            -- T2: `WotsTw.advantage_le`, `d` instances of WOTS-TW ≤ Σ SM-UD + SM-TCR + SM-PRE
    WotsC.lean                  -- the WOTS+C layer over WOTS-TW (`WotsC`, `WotsC.Lawful`), its game (`WotsC.game`, `WotsC.advantage`) and the adversaries `WotsC.stcrRed` and `WotsC.wotsRed`
    WotsCBound.lean             -- T8: `WotsC.advantage_le`, `d` instances of WOTS+C ≤ S-TCR(Prop) of the digit hash + WOTS-TW
    WotsQueryBounds.lean        -- the challenge queries of the reductions of T8 and T2 for each signing query (`WotsC.isQueryBoundP_stcrRed`, `WotsC.isQueryBoundP_wotsRed`, `WotsTw.isQueryBoundP_udRed`, `WotsTw.isQueryBoundP_tcrRed`, `WotsTw.isQueryBoundP_preRed`), and one target per challenge (`RecordsOne`, `length_le_of_isQueryBoundP`)
  Numerics/                     -- arithmetic of the bounds, evaluated at Bonsai's parameters; imports only Mathlib
    WotsCAcceptance.lean        -- NUM1: the fixed-sum slice `slice` and its size (`card_slice`, `card_slice_bonsai`), the acceptance probability of the counter search (`acceptProb_eq`, `acceptProb_bonsai`) and the expected trials (`trials_bonsai`)
    ForsCoverage.lean           -- NUM2: the covered fraction of the digests (`coveredFraction_le`), its average over the signing experiment (`avgCoveredFraction_le`), and `avgCoveredFraction_custody_le` and `avgCoveredFraction_regular_le`, at most 2^-160 at the signing budgets
    FinishConstants.lean        -- NUM3: the exhausted counter searches (`otsMiss_pow_le`, `randomizerMiss_pow_le`, `ots_union_le`) and the constants of the bounds in the random-oracle model (`custody_linear_eq`, `regular_linear_eq`, `custody_eta_le`, `regular_eta_le`, and those named `shared_` and `prf_`)
    CompositionalConstants.lean -- NUM3 for the standard-model bound with classical generic bounds for the notions: `custody_eq`, `regular_eq`, `custody_bits`, `regular_bits`, `direct_lt`
  Scheme/                       -- lemmas about `BonsaiSpec/Scheme` with any deterministic hash family (`Hashes Id`), and completeness
    Bits.lean                   -- `bit`, `bits`, `digit`, `digits` and the FORS indices; a node is determined by its bits (`node_eq_of_bits`), or by its leading bit and its 53 digits (`eq_of_bit0_digits`); qualifying digit hashes
    Positions.lean              -- `position`, the path of positions `pathPos`, the layers `sigLayer` of a signature, the live positions `Live`, the mask `0xFE008080` (`isLive_iff`) and `live_of_acceptsPosition`
    Sizes.lean                  -- the sizes (`signatureBytes_eq` and the lemmas named `_val`), the offset table of spec section 7 (`offset_table`) with its tiling equations, and the 2^23 live positions (`card_isLive`)
    Codec.lean                  -- the codec of signatures and public keys: `ReadsAt`, the fields at their offsets, `Signature.decode_encode`, `PublicKey.decode_encode`, `messageWithContext_inj`, `verify_eq_true_iff`
    SpecLemmas.lean             -- the counter search, the Merkle trees (`subtree_fst`, `rootFromPath_run`, `prunedSubtree_fst`), the chains (`chain_run`), and the components of the signer and of the verifier
    OneTimeUse.lean             -- OTS1 and OTS2: a one-time key signs one node (`signMessageWithContext_signedAt`) and releases one counter and one set of chain values (`otsCounter_eq_some`, `signDetail_release_unique`)
    Functional.lean             -- completeness (`sign_complete`, `verify_sign`), determinism of signing (`sign_deterministic`), the verifier's independence of the key mode (`verify_mode_independent`), the sizes of a signature and a public key
  Theorems.lean                 -- the released theorems, each at its full type, with a proof of one line that names the theorem that carries the proof
```
