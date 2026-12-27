# Bonsai shared implementation

Use `zpq-blake2-160` for standard Bonsai or `zpq-blake2-144` for Bonsai Lite.
Each public crate pins a version of this implementation and selects its own
profile (`standard` or `lite`). The core has no default features.

The profiles specialize the same Rust modules with separate parameter sets,
key types and signature sizes. Cargo combines features when a program uses
both profiles at the same core version.

See the [core changelog](CHANGELOG.md) for release history.
