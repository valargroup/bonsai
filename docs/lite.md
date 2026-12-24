# Bonsai Lite

Bonsai Lite is the experimental two-layer profile previously benchmarked as W375.
It is opt-in and pending independent review.

Its security argument follows that of [standard Bonsai](spec.md) closely: it is
the same construction (FORS, constant-sum one-time signatures, a pruned hypertree
and the same hash roles) with the parameters below substituted. The argument for
these parameters, with Bonsai Lite's security level and per-mode signing budget,
will be proven separately. Until then no budget is established, and standard
Bonsai's budgets and formal results do not carry over.

Use public test inputs for evaluation. The reference signer has no side-channel
or fault-injection hardening.

## Selection and recovery

Enable the `lite` Cargo feature and use the `lite` module for Bonsai Lite.
The crate root and the `verify` command always select standard Bonsai. With default
features disabled, verification uses no allocator. Add `sign` for signing with
an allocator, or `std` for the standard library and parallel custody setup.
The optional `trace` feature counts each profile separately.

```rust
use zpq_blake2_160::lite::{self, KeyMode};

// Public test inputs only.
let mut input = [7; 36];
let key = lite::SigningKey::from_seed(KeyMode::Regular, &mut input, [8; 18]);
let signature = key.sign(b"message", b"wallet").unwrap();
assert!(lite::verify(&key.public_key(), b"message", b"wallet", &signature));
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
`lite::SigningKey::top_leaves` of a key once, then pass them with the same
secret, mode and public key to `lite::SigningKey::from_seed_and_top_leaves`. It
rejects leaves that aren't this secret's or don't hash to the public key's root.
Those checks don't authenticate the public key against someone who can change
the signer's storage, so the signer must do that itself before it signs.

The application must select a verifier from the protocol it implements. Raw
keys and signatures have no profile or mode tag. Both Bonsai Lite signing modes use
`lite::verify`. An application must track usage across restores and devices. The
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
| FORS | 18 trees, height 10 |
| Bottom and top heights | 9 and 11 |
| Regular live heights | 7 and 10 |
| Custody live heights | 9 and 11 |
| Winternitz base | 2 |
| Chains and digit sum | 144 and 91 |
| Leading zero bits in the digit hash | 0 |
| Counter length | 4 bytes |

### Seed derivation

Use the standard Bonsai parameter-block encoding. The first fourteen 32-bit words, in
order, are `18, 18, 10, 6, 2, 9, 7, 11, 10, 1, 144, 91, 0, 4`. Both modes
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

The benchmark prototype used a test-only derivation. Its existing public keys
and signatures verify with Bonsai Lite. Its seed inputs do not reproduce those keys
through this constructor.

### Messages and positions

Frame a message as a zero byte, a one-byte context length, the context, then
the message. Accept context lengths from 0 through 255. The two-stage message
digest uses the same personalizations as standard Bonsai. The first 180 bits select the
18 FORS leaves. Bits 180 through 199 select the position, with 11 high bits
for the top leaf and 9 low bits for the bottom leaf. Bits 200 through 205
must be zero. Ignore the remainder.

The signer tries randomizer counters in ascending order starting at zero.
Regular keys additionally require the top leaf to be below 1,024 and the
bottom leaf below 128. Custody keys use all positions. Both signers include
full-length authentication paths. The verifier checks the six forced zeros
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
| 18–3,582 | 18 FORS openings of 198 bytes |
| 3,582–6,178 | Bottom counter and 144 chain values |
| 6,178–6,340 | Nine bottom siblings |
| 6,340–8,936 | Top counter and 144 chain values |
| 8,936–9,134 | Eleven top siblings |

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
They stay fixed across vector regeneration. To replay fresh Bonsai Lite records,
build that companion revision following its instructions. Set `COMPANION`
to its checkout and `BUILD` to its prepared build directory.

```sh
for mode in regular custody; do
  python3 "$COMPANION/w375/replay.py" "$BUILD" --record "vectors/lite/$mode-hinoki.bin"
done
```

This exercises a synthetic 2×2 proof with a test registration tag.
It does not establish wallet enrollment, payment authorization or device performance.
