# Changelog

## Unreleased

### Breaking changes

- New parameter set: hypertree heights 16, 9 and 9 (34 levels), fifteen FORS trees of height 11,
  and the same one-time signatures (53 chains, digit sum 232, no grinding). Signatures shrink
  from 7,812 to 7,492 bytes, and verifying a 32-byte message takes 638 BLAKE2s compressions
  instead of 654 (BLAKE2b stays at 33). A key that prunes now
  builds 2^7 leaves of each bottom tree and 2^8 of each middle tree, so a regular key signs at
  2^24 positions and keeps its budget of 2^21 signatures; a high-volume key keeps 2^28. The
  parameter block, and with it every key, public key and signature, changes. Positions are 34
  bits, so `PruningSize::position_mask` returns `u64`. The Ledger fixture app is renamed
  `ZPQ 7492 Test` and returns 180-byte lower paths and up to 22 leaf pages per lower tree.
- Keys declare a pruning size instead of a mode. `PruningSize` replaces `KeyMode`: pass
  `PruningSize::REGULAR` (9) where you passed `KeyMode::Regular` and
  `PruningSize::HIGH_VOLUME` (16) where you passed `KeyMode::Custody`. `PruningSize::new`
  accepts any size from 9 to 16, the height of the slice of the top tree a key builds; sizes
  between the two give larger signing budgets than a regular key without building the full top
  tree. Key derivation hashes the size (9 or 16) where it hashed the mode byte (0 or 1), so
  every key, public key and signature changes. The parameter block and its hash are unchanged.
- The public `params::LIVE_HEIGHTS` and `params::LIVE_HEIGHT` are removed. Use
  `PruningSize::live_heights`.
- In `vectors/kat.json`, honest cases carry `pruning_size` (9, 12 or 16) instead of `mode`.
  The custody case is renamed `high-volume-high-position`, and a pruning-size-12 case is added.
- The `custody_timing` example is renamed `high_volume_timing`.

### Other changes

- The reference signer wipes its secret inputs even when key generation unwinds, and clears derived secrets and temporary signature buffers on drop.

## 0.4.0-rc.1 (2026-12-07)

The BLAKE2s parent hash and revised parameter block still require security review.

### Breaking changes

- Replace `SigningKey::from_seeds` and `from_seeds_traced` with `from_seed` and
  `from_seed_traced`. For new keys, pass one 40-byte secret. If migrating from
  the unreleased BLAKE2s parent implementation, concatenate the two 20-byte
  secrets in argument order and keep the same mode and public seed. This
  preserves keys and signatures only within that implementation.
- In `vectors/kat.json`, `secret` replaces `sk_seed` and `sk_prf` with their
  concatenated hex strings in that order.
- FORS and XMSS parents use BLAKE2s-256. The scheme labels remain at v1. Key derivation now commits to the parent hash, changing public roots and signatures. Restore 0.3.0 keys with the original implementation and verify existing signatures with it. For new keys, generate a fresh public seed or derive it on a path unique to the revision, mode and key index. Key and signature sizes are unchanged.
- Trace counts now report binary parents under `h`. Only FORS roots and WOTS chain ends contribute to `t` and `t_blocks`.
- The separate Ledger benchmark app now returns 80 bytes instead of 76 for its information request. Update the benchmark host and app together. The streaming signature layout is unchanged.

### Performance

- Median signing time on a physical Ledger Nano S Plus fell from 11.253 s to 8.380 s across the same ten messages. Verification of a 32-byte message uses 654 BLAKE2s and 33 BLAKE2b compressions. See the [measurements](docs/measurements.md#blake2s-parents-in-fors-and-xmss).

## 0.3.0 (2026-12-06)

This is the first release under the `zpq-blake2-160` name. The previous Bonsai
release was `zpq-sha2-160` 0.2.0.

### Breaking changes

- Change the Cargo dependency to `zpq-blake2-160` and Rust imports to
  `zpq_blake2_160`. Remove the `ring-verifier` and `sha512-m4-asm` features.
  The trace module no longer exposes `time_sha512_core`. Verification still
  works with default features disabled.
- The new suite uses BLAKE2s-256 and BLAKE2b-512, including native keyed
  BLAKE2 for seed derivation. The same secret inputs produce a different
  public key. Keep the SHA-2 implementation for existing SHA-2 keys and
  signatures. Never reuse cached paths across suites.

### Compatibility

Bonsai retains WOTS+C, 40-byte public keys and 7,812-byte signatures.
Lengths alone cannot identify the suite. The [specification](docs/spec.md)
and [test vectors](vectors/) describe the BLAKE2 version.
