# Bonsai core changelog

## 0.1.0-alpha.1 (2026-12-27)

### Added

- Extract the shared signer, verifier and hash implementations into
  `zpq-blake2-core`. The `standard` and `lite` features select the profiles
  independently or together. The split preserves both profiles’ test vectors.
- The packaged core checks regenerated vectors against bundled SHA-256
  checksums, so the signer tests also run outside the repository.
