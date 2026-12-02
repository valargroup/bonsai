# ZPQ-SHA2-160

**Local 7,860-byte timing trial.** This checkout tests 16,8,8 layers, 18 height-ten FORS trees and 53 chains. A counter is accepted when the leading bit of the 20-byte digit hash is zero and its remaining 53 base-eight digits sum to 232. Regular keys prune 7,1,1 bits from the top down and derive every omitted right sibling using its layer, tree, height and index. The fixture uses the trial-specific key label `ZPQ-SHA2-160/7860/key/v1`. The reference profile documented below is the 8,100-byte comparison build.

An experimental post-quantum signature scheme proposed for Zcash transparent outputs. The name stands for Zcash post-quantum, SHA-2, 160-bit hashes.

A public key is **40 bytes** and a signature is **8,100 bytes**, including a 48-byte SHA-384 binding between the public key and the message. A hardware wallet prepares 512 one-time keys. A custody signer prepares 65,536 to support a longer signing lifetime. Both produce signatures for the same verifier.

**Status: research.** There is no security proof for this parameter set and no outside review. The only keys in this repository are public test keys. Do not protect anything of value with it.

## Use

Verify a signature from the repository root with Rust 1.87 or later:

```sh
cargo run --quiet --locked --bin verify -- vectors/pk.bin vectors/130.msg vectors/130.sig
```

Expected output: `Signature verified.`

As a library, `zpq_sha2_160::verify(public_key, message, signature) -> bool` takes byte slices and needs no allocator or standard library. `zpq_sha2_160::SigningKey` is the reference signer:

```rust
use zpq_sha2_160::{KeyMode, SigningKey};

let (sk_seed, sk_prf, pk_seed) = ([1; 20], [2; 20], [3; 20]); // Public example only.
let key = SigningKey::from_seeds(KeyMode::Regular, sk_seed, sk_prf, pk_seed);
let signature = key.sign(b"message");
assert!(zpq_sha2_160::verify(&key.public_key(), b"message", &signature));
```

## Parameters

| | |
| --- | --- |
| Hash width | 160 bits, SHA-256 and SHA-512 truncated |
| FORS | 19 trees of height 10, zero grinding bits |
| Hypertree | 3 layers of heights 16, 7, 7 from the top |
| One-time signatures | 54 chains of 7 steps, digits adding up to 236, no checksum chains |
| Signature binding | SHA-384 over a scheme label, public key and message |
| Modeled FORS lifetime at 160 classical bits | About 2^22.29 signatures for a regular key and 2^28.21 for a custody key |

## Tests

```sh
cargo test --locked
(cd host && python3 -m unittest test_vectors test_transport)
```

The Rust tests check that the files under `vectors/` are exactly what the reference signer produces, that a second verifier written in Python agrees on every labelled case, and that changing any single byte of a signature, key or message is rejected.

## Documents

- [Specification](docs/spec.md): parameters, key generation, signing, verification, signature layout, and every difference from FIPS 205.
- [Security notes](docs/security.md): what is claimed, the signature budget, what is not proven, and what a signing device must still defend against.
- [Ledger research signer](docs/ledger.md): build the firmware and reproduce a vector in the emulator.
- [Measurements](docs/measurements.md): what was timed on a device, and on which version of the scheme.
- [Sources and licences](docs/credits.md).
- [Parameter study](https://pq-transparent.valargroup.dev/): why these parameters.
