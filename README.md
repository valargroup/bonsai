# Bonsai

<img src="docs/bonsai.svg" alt="Bonsai tree" width="96">

This workspace contains standard Bonsai and Bonsai Lite. Both profiles share the same implementation.

Standard Bonsai (`ZPQ-B2SB-160`) is a hash-based post-quantum signature scheme proposed for Zcash transparent outputs. Public keys are **40 bytes** and signatures are **7,812 bytes**. A regular signer prepares 512 one-time keys. A custody signer prepares 65,536 for a longer signing lifetime. Both modes use the same verifier.

**Security status.** The BLAKE2s parent hash, personalized message digest, randomizer, derived siblings and WOTS digit hash, and revised parameter block require review.

## Selecting a profile

See the [standard Bonsai changelog](crates/bonsai/CHANGELOG.md) and the [Bonsai Lite changelog](crates/bonsai-lite/CHANGELOG.md) for each crate’s release history.

Use [`zpq-blake2-160`](crates/bonsai/README.md) for standard Bonsai and [`zpq-blake2-144`](crates/bonsai-lite/README.md) for Bonsai Lite.
Both crates depend directly on [`zpq-blake2-core`](crates/core/README.md) and can be released independently.
The optional `zpq_blake2_160::lite` module remains available for existing callers.
The `verify` command continues to use standard Bonsai.

| Profile | Public key | Signature | Signing modes |
| --- | ---: | ---: | --- |
| [Bonsai](docs/spec.md) | 40 bytes | 7,812 bytes | Regular and custody |
| [Bonsai Lite](docs/lite.md) | 36 bytes | 8,954 bytes | Regular and custody |

Keep the profile, derivation revision and signing mode with the wallet's recovery
information. The security notes and signing budgets for standard Bonsai apply
only to that profile. Use public test inputs for Bonsai Lite.

## Use

Verify a checked-in signature from the repository root with Rust 1.87 or later:

```sh
cargo run --quiet --locked --bin verify -- vectors/pk.bin vectors/130.msg vectors/130.sig
```

The command prints `Signature verified.` The library verifier takes byte slices and needs no allocator or standard library. Disable default features for a verifier-only build. Pin the alpha in the `[dependencies]` section of Cargo.toml.

```toml
zpq-blake2-160 = "=0.5.0-alpha.2"
```

To try Bonsai Lite from this checkout, depend on the `crates/bonsai-lite` directory. Regenerate any Lite keys and signatures from 0.5.0-alpha.1 because the parameters changed.

```toml
zpq-blake2-144 = { path = "crates/bonsai-lite" }
```

The following example signs with a public test key using standard Bonsai in either build.

```rust
use zpq_blake2_160::{KeyMode, SigningKey};

let (mut secret, pk_seed) = ([1; 40], [3; 20]); // Public example only.
let key = SigningKey::from_seed(KeyMode::Regular, &mut secret, pk_seed);
// The context separates uses of one key, as in FIPS 205. It may be empty.
let signature = key.sign(b"message", b"example context").unwrap();
assert!(zpq_blake2_160::verify(&key.public_key(), b"message", b"example context", &signature));
```

`zpq_blake2_160::is_canonical` checks that a signature verifies and that each of its one-time signatures uses the smallest qualifying counter. It is a check for signers and wallets, not a consensus rule.

## Compatibility

Standard Bonsai in 0.5.0-alpha.2 can restore keys and verify signatures from 0.4.0, 0.4.0-rc.2 and 0.4.0-rc.3. For a key created with 0.4.0-rc.1, pin `zpq-blake2-160 = "=0.4.0-rc.1"`. For a 0.3.0 key, pin `zpq-blake2-160 = "=0.3.0"`. The wire format carries no revision, so retain it with the key’s recovery information. Passing an empty context still uses the revised signature construction. For a new key on this revision, choose a fresh public seed or derive it on a path unique to the revision, mode and key index. [Key generation](docs/spec.md#4-key-generation)

## Tests

```sh
cargo test --locked
cargo test --locked --workspace --features lite
python3 -m unittest discover -s host
```

To test the release archives locally, run `cargo fetch --locked` and then
`python3 tests/release.py` with Python 3.12 or newer and stable Cargo. The
checks run offline and simulate each profile adopting a newer core first.

## Documentation

- [Specification](docs/spec.md) for parameters, algorithms, and signature layout.
- [Security notes](docs/security.md) for signing budgets, proof assumptions, and device risks.
- [HSM integration](docs/hsm.md) for what a hardware security module must implement to sign, and the vectors it must reproduce.
- [Measurements](docs/measurements.md) for the recorded Ledger timings and raw data.
- [Sources and licenses](docs/credits.md) for upstream attribution.
- [Parameter study](https://bonsai.valargroup.dev/) for the design tradeoffs.
