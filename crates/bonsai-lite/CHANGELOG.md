# Bonsai Lite changelog

This file tracks `zpq-blake2-144`. Earlier Lite changes appear in the
[`zpq-blake2-160` changelog](../bonsai/CHANGELOG.md).

## Unreleased

### Other changes

- The [Lean security proof](../../fv/lite-icm.md) for the Bonsai Lite
  specification gives about 141.33 bits at 100,000 signing requests per regular
  key and 141.35 bits at 1,000,000 per custody key in the ideal compression model.

## 0.1.0-alpha.1 (2026-12-27)

### Added

- The first Bonsai Lite crate exposes `SigningKey`, `verify` and `is_canonical`
  at the crate root. It depends directly on `zpq-blake2-core` and can be
  adopt compatible core updates independently of `zpq-blake2-160`.
- Both regular and custody modes use 36-byte public keys and 8,954-byte signatures.
  The layout uses 17 FORS trees of height 10, five forced zero bits and
  hypertree layers of heights 9 and 12.
- Verification works without an allocator. The `sign` feature enables signing
  with an allocator. The optional `simd` feature accelerates key setup and
  signing on supported CPUs and requires Rust 1.95.

### Compatibility

Lite keys and signatures from `zpq-blake2-160` 0.5.0-alpha.1 use the earlier
18-tree layout. Regenerate them before switching to this crate. Moving from
the 17-tree Lite module in 0.5.0-alpha.2 preserves keys and signatures.
