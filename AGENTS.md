# Agent Instructions

## Crate releases

- Keep separate versions, tags and changelogs for standard Bonsai (`zpq-blake2-160`, `CHANGELOG.md`), Bonsai Lite (`zpq-blake2-144`, `lite/CHANGELOG.md`) and their shared implementation (`zpq-blake2-core`, `core/CHANGELOG.md`). Keep past entries with the crate that shipped them.
- Keep both public crates dependent directly on the shared core and independent of each other. Release a new core version before any crate that requires it. Update each public crate’s pin and changelog when it adopts a core change that affects its users.
