# Bonsai shared implementation

Use `zpq-blake2-160` for standard Bonsai or `zpq-blake2-144` for Bonsai Lite.
Each public crate selects its own profile (`standard` or `lite`) and declares
the earliest compatible core it needs. The core has no default features.

For example, both public crates can start with a requirement of `0.1.0-alpha.1`.
If Lite needs a fix in `0.1.0-alpha.2`, release the core first, then raise the
Lite minimum. An application using both profiles can resolve them to that
same core without a new standard Bonsai release.

Keep key derivation, signature encoding and verification behavior stable
within a compatible line. A change that breaks these guarantees requires
a Cargo-incompatible version (for example, from 0.1 to 0.2) and explicit
adoption by affected callers.

The profiles specialize the same Rust modules with separate parameter sets,
key types and signature sizes. Cargo combines features when a program uses
both profiles at the same core version.

See the [core changelog](CHANGELOG.md) for release history.
