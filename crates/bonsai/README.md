# Standard Bonsai

`zpq-blake2-160` implements [standard Bonsai](https://github.com/valargroup/bonsai/blob/main/docs/spec.md),
a hash-based signature scheme proposed for Zcash transparent outputs. Public
keys are 40 bytes and signatures are 7,812 bytes. Regular and custody modes
use the same verifier.

Disable default features for allocation-free verification. Enable `sign` for
signing with an allocator. The default `std` feature includes signing.
The `verify` command always uses standard Bonsai.

See the [changelog](CHANGELOG.md) for compatibility and the
[security notes](https://github.com/valargroup/bonsai/blob/main/docs/security.md)
for signing budgets and review assumptions.
