# Bonsai

<img src="docs/bonsai.svg" alt="Bonsai tree" width="96">

Bonsai (`ZPQ-B2SB-160`) is a hash-based post-quantum signature scheme proposed for Zcash transparent outputs. Public keys are **40 bytes** and signatures are **7,812 bytes**. A regular signer prepares 512 one-time keys. A custody signer prepares 65,536 for a longer signing lifetime. Both modes use the same verifier.

**Security status.** The BLAKE2s parent hash and revised parameter block require review.

## Use

Verify a checked-in signature from the repository root with Rust 1.87 or later:

```sh
cargo run --quiet --locked --bin verify -- vectors/pk.bin vectors/130.msg vectors/130.sig
```

The command prints `Signature verified.` The library verifier takes byte slices and needs no allocator or standard library. Disable default features for a verifier-only build. The following example signs with a public test key:

```rust
use zpq_blake2_160::{KeyMode, SignError, SigningKey};

fn main() -> Result<(), SignError> {
    let (secret, pk_seed) = ([1; 40], [3; 20]); // Public example only.
    let key = SigningKey::from_seed(KeyMode::Regular, secret, pk_seed)?;
    let signature = key.sign(b"message")?;
    assert!(zpq_blake2_160::verify(&key.public_key(), b"message", &signature));
    Ok(())
}
```

`SigningKey::from_seed` builds the key twice and returns it only if both builds agree. `SigningKey::sign` computes a signature twice and returns it only after the two computations agree, the signature verifies, every one-time signature uses the smallest qualifying counter, and the key material matches its digest from key generation. On any failed check, either returns a `SignError` and no key or signature byte. The crate has no public call that skips these checks. `zpq_blake2_160::is_canonical` checks that a signature verifies and that each of its one-time signatures uses the smallest qualifying counter. It is a check for signers and wallets, not a consensus rule.

## Compatibility

For this prerelease, use `zpq-blake2-160 = "=0.4.0-rc.1"`. Restore 0.3.0 keys and verify their signatures with the original implementation. The wire format carries no revision. Follow the public seed guidance when creating new keys. [Changelog](CHANGELOG.md#040-rc1-2026-12-07)

## Tests

```sh
cargo test --locked
(cd host && python3 -m unittest test_vectors test_transport test_fors_keys)
```

## Documentation

- [Specification](docs/spec.md) for parameters, algorithms, and signature layout.
- [Security notes](docs/security.md) for signing budgets, proof assumptions, and device risks.
- [Ledger test signer](docs/ledger.md) for firmware builds and emulator checks.
- [Measurements](docs/measurements.md) for the current Ledger comparison and raw timings.
- [Sources and licenses](docs/credits.md) for upstream attribution.
- [Parameter study](https://bonsai.valargroup.dev/) for the design tradeoffs.
