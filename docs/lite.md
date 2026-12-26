# Bonsai Lite

Bonsai Lite is a two-layer profile. It starts from the profile
benchmarked as W375 and uses one fewer FORS tree, one fewer forced zero bit and
a top tree one level taller. It is opt-in and pending independent review.

The [Lean security theorems](../fv/BonsaiProof/Theorems.lean) for this profile
give single-key bounds in the ideal compression model. At 100,000 signing
requests per regular key the bound is about 141.33 bits. At 1,000,000 per
custody key it is about 141.35 bits. Separate 140-bit theorems cover up to
158,881 and 1,732,869 requests respectively. Count requests with a valid
context across the key's lifetime. The [proof guide](../fv/lite-icm.md)
describes the model and the assumptions. The proof covers the specification.
Refinement of the Lite implementation remains open.

Use public test inputs for evaluation. The reference signer has no side-channel
or fault-injection hardening.

## Selection and recovery

Use the `zpq-blake2-144` crate for Bonsai Lite.
The `zpq-blake2-160` crate root and the `verify` command always select standard Bonsai. With default
features disabled, verification uses no allocator. Add `sign` for signing with
an allocator, or `std` for the standard library and parallel custody setup.
The optional `trace` feature counts each profile separately.

```rust
use zpq_blake2_144::{verify, KeyMode, SigningKey};

// Public test inputs only.
let mut input = [7; 36];
let key = SigningKey::from_seed(KeyMode::Regular, &mut input, [8; 18]);
let signature = key.sign(b"message", b"wallet").unwrap();
assert!(verify(&key.public_key(), b"message", b"wallet", &signature));
```

The wallet chooses the profile and mode at creation and retains both with the
derivation revision, key index and seed recovery information. The revision here
is the Bonsai Lite parameter block below. Use a fresh uniform secret input and public
seed per key, or a wallet derivation that separates profiles, revisions,
modes and indices. The constructor wipes the supplied secret in place. For
recovery, regenerate the original inputs and call the same constructor. Check
the recovered public key against the expected key before use. A mode change
creates a different key.

A signer that loads keys often can skip most of that work. Store the public
`SigningKey::top_leaves` of a key once, then pass them with the same
secret, mode and public key to `SigningKey::from_seed_and_top_leaves`. It
rejects leaves that aren't this secret's or don't hash to the public key's root.
Those checks don't authenticate the public key against someone who can change
the signer's storage, so the signer must do that itself before it signs.

The application must select a verifier from the protocol it implements. Raw
keys and signatures have no profile or mode tag. Both Bonsai Lite signing modes use
`verify`. An application must track usage across restores and devices. The
library does not keep a persistent usage counter.

## Parameters and encoding

The [Bonsai specification](spec.md) defines the address layout, tree hashes,
message framing, randomizer, FORS, chain construction, pruning and serialization.
Use those algorithms with the following replacements. Integers are big-endian.
Read bits most significant first. Truncate hashes to the first 18 bytes for
node outputs. The full BLAKE2 digest sizes and personalizations stay unchanged.

| Parameter | Bonsai Lite |
| --- | --- |
| Node and public seed | 18 bytes each |
| Secret input | 36 bytes |
| Public key | 18-byte public seed followed by 18-byte top root |
| FORS | 17 trees, height 10 |
| Bottom and top heights | 9 and 12 |
| Regular live heights | 7 and 10 |
| Custody live heights | 9 and 12 |
| Winternitz base | 2 |
| Chains and digit sum | 144 and 91 |
| Leading zero bits in the digit hash | 0 |
| Counter length | 4 bytes |

### Seed derivation

Use the standard Bonsai parameter-block encoding. The first fourteen 32-bit words, in
order, are `18, 17, 10, 5, 2, 9, 7, 12, 10, 1, 144, 91, 0, 4`. Both modes
commit to the same block, including the regular live heights. Append the
same six length-prefixed labels as standard Bonsai. The labels in order are `ZPQMSGv1`,
`ZPQDGSv1`, `ZPQRNDv1`, `ZPQWOTv1`, `ZPQPRNv1`, and `BLAKE2s-256`.
Pad the first three and the fifth to 16 bytes with trailing zero bytes.
Encode each padded or unpadded length as a 32-bit word.

Hash the block with BLAKE2b-512. For each role, use BLAKE2b-512 keyed
by the full 36-byte secret on the one-byte mode, one-byte role and the
64-byte block hash, in that order. Take the first 18 bytes. Regular mode
is 0 and custody is 1. Roles 0 and 1 produce the tree seed and randomizer
seed respectively. The public seed is passed through unchanged.

The benchmark prototype used a test-only derivation with 18 FORS trees, six
forced zero bits and an eleven-level top tree. Its public keys and 9,134-byte
signatures do not verify with Bonsai Lite.

### Messages and positions

Frame a message as a zero byte, a one-byte context length, the context, then
the message. Accept context lengths from 0 through 255. The two-stage message
digest uses the same personalizations as standard Bonsai. The first 170 bits select the
17 FORS leaves. Bits 170 through 190 select the position, with 12 high bits
for the top leaf and 9 low bits for the bottom leaf. Bits 191 through 195
must be zero. Ignore the remainder.

The signer tries randomizer counters in ascending order starting at zero.
Regular keys additionally require the top leaf to be below 1,024 and the
bottom leaf below 128. Custody keys use all positions. Both signers include
full-length authentication paths. The verifier checks the five forced zeros
and reconstructs the full paths without a mode input.

### Digits and signature

For each layer, derive the digits with personalized BLAKE2s-256 over the
public seed, 22-byte chain address with chain and step zero, signed node
and counter. This takes 62 input bytes. Read the first 144 bits as individual
digits. Sign with the smallest counter yielding exactly 91 ones. The
verifier checks the sum. As in standard Bonsai, `is_canonical` additionally checks
counter minimality and is separate from ordinary verification.

| Byte range, end excluded | Contents |
| --- | --- |
| 0–18 | Randomizer |
| 18–3,384 | 17 FORS openings of 198 bytes |
| 3,384–5,980 | Bottom counter and 144 chain values |
| 5,980–6,142 | Nine bottom siblings |
| 6,142–8,738 | Top counter and 144 chain values |
| 8,738–8,954 | Twelve top siblings |

## Reproducing compatibility checks

Run these commands at the repository root.

```sh
cargo test --locked --features lite,trace
cargo test --locked --no-default-features --features lite
(cd host && python3 -m unittest test_lite)
```

[The four public vectors](../vectors/lite/) contain the public key, message
and signature, concatenated. Secret input bytes count from 0 through 35.
Public seed bytes count from 36 through 53 for regular mode and 54 through
71 for custody. The ordinary records retain the original test message
(`Bonsai v2`, a zero byte and `message`) in context `wallet`. This text is
part of the signed input. The Hinoki records sign 32 copies of byte
`0x5a` in context `ZcashT`. The independent Python check reconstructs the
first randomizer and FORS opening from seed inputs and verifies both kinds
of record. To intentionally regenerate vectors use
`BONSAI_LITE_BLESS=1 cargo test --features lite --test lite_vectors`.

[The two original Ledger emulator records](../tests/fixtures/lite/) come
from the [pinned companion benchmark](https://github.com/valargroup/ledger-bonsai-hinoki/tree/6c4e4fd66630a7944dea321710b0d2e02cea21cd/w375/fixtures).
They use the prototype's parameters and stay fixed across vector regeneration.
The tests check that Bonsai Lite rejects them. The pinned companion circuit
expects those parameters too, so it cannot replay the new vectors.
