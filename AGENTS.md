# Agent Instructions

## Crate releases

- Keep separate versions, tags and changelogs for standard Bonsai (`zpq-blake2-160`, `crates/bonsai/CHANGELOG.md`), Bonsai Lite (`zpq-blake2-144`, `crates/bonsai-lite/CHANGELOG.md`) and their shared implementation (`zpq-blake2-core`, `crates/core/CHANGELOG.md`). Keep past entries with the crate that shipped them.
- Keep both public crates dependent directly on the shared core and independent of each other. Release a new core version before any crate that requires it. Use a compatible minimum core version in each public manifest. Raise only the minimum of the crate that needs a newer core and update its changelog.
- Preserve key derivation, signature encoding and verification behavior within a compatible core release line. Give incompatible changes a Cargo-incompatible core version and require explicit adoption by each affected public crate.
