# Changelog

## Unreleased

### Breaking changes

- FORS and XMSS parents use BLAKE2s-256. The scheme labels remain at v1. Key derivation now commits to the parent hash, changing public roots and signatures. Keep existing 0.3.0 keys and signatures with the 0.3.0 verifier. Key and signature sizes are unchanged.
- Trace counts now report binary parents under `h`. Only FORS roots and WOTS chain ends contribute to `t` and `t_blocks`.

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
