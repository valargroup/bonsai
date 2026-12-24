# What an HSM must implement

This page is for a vendor who adds Bonsai signing to a hardware security module (HSM) so that an exchange can hold a Zcash transparent key in it. It lists the inputs, the one signing operation, the memory and time each key mode needs, and the vectors an implementation must reproduce. The [specification](spec.md) is normative. This page points into it and adds nothing to the scheme.

Bonsai has no threshold or multi-party form. An exchange holds a single key in one HSM, or copies of it in several, and the HSM signs alone.

## Inputs

A key is defined by three values ([specification, section 4](spec.md#4-key-generation)):

| Input | Size | What the HSM does with it |
| --- | ---: | --- |
| Secret K | 40 bytes | For each new key, generate K uniformly at random inside the HSM, or derive K with a keyed pseudorandom function on a Bonsai-specific path used for no other key. Use it for Bonsai seed derivation and nothing else. |
| Public seed S | 20 bytes | Choose it uniformly at random for each key, independently of every other key, or derive it on a path unique to the key, mode and scheme revision. No one else may choose or influence it. |
| Mode | 1 byte | 0 for a regular key, 1 for a custody key. Store it with K. The same K and S give a different key in the other mode. |

From these the HSM derives two 20-byte secrets, SK.seed and SK.prf, builds the top tree and exports the 40-byte public key S ‖ PK.root. Only K, S and the mode need to be stored. Everything else is recomputed from them.

Record the scheme revision with the key as well. The wire format carries none, and a key restored under another revision is a different key ([compatibility](../README.md#compatibility)). Do not create both a regular and a custody key from one K and S: the two keys would share one public seed, which section 4 forbids for distinct keys.

## Signing

The HSM implements one operation, `sign(message, context)`, which returns a 7,812-byte signature ([specification, section 5](spec.md#5-signing)). The context is 0 to 255 bytes, and a longer one is an error. The randomizer and the message digest both take the context and message as the byte string ([specification, section 3](spec.md#3-hashes-and-addresses))

```
M' = 0x00 ‖ len(context) ‖ context ‖ message
```

where `len(context)` is one byte. This is the encoding of FIPS 205 pure SLH-DSA. Bonsai has no pre-hash variant, so the HSM hashes the message it receives.

For each post-quantum transparent input, the host computes that input’s 32-byte variant 0 signature digest as specified in [ZIP 273](https://zips.z.cash/zip-0273#signedmessage). It passes the digest as the message and the six ASCII bytes `ZcashT` as the context. The HSM forms the 40-byte M' by appending the digest to `00 06 5a 63 61 73 68 54`. The HSM does not parse transactions. An HSM that holds a key only for Zcash can refuse every other context.

Signing is deterministic: the same key, message and context always give the same signature. Two rules decide which signature that is, and verifiers check neither:

- **The smallest one-time counter.** In each of the three layers, search four-byte counters upward from zero and use the first that qualifies. A parallel search must return the smallest qualifying counter, not the first one a worker finds. This rule is a security requirement: a signer that breaks it releases a second digit set from a one-time key, and every signature it makes still verifies ([specification, section 5](spec.md#5-signing), "One counter per one-time key").
- **The first randomizer.** Try randomizer counters upward from zero. A custody key accepts counter zero. A regular key accepts the first position whose omitted-subtree bits are zero, about one in 512. The specification does not require this for security, but the vectors do, and it keeps signing deterministic.

## No state, and a budget the caller enforces

The signer keeps no state. It has no counter or index to advance and nothing to write back after a signature. A restart, a restore from backup or a second HSM holding the same key signs correctly, with no signing state to synchronize. Only the signature count below needs coordination.

The number of signatures is still limited. A regular key MUST NOT make more than 2^21 signatures and a custody key no more than 2^28, counted across every copy of the key ([specification, section 5](spec.md#5-signing), "Signing budget"; [security notes](security.md#signing-lifetime)). Security falls quickly past the budget, and nothing in a signature shows how many came before it. The HSM does not enforce the budget. The caller does: it counts signatures in storage that survives restarts and restores, updates the count before it releases each signature, reserves capacity atomically when several HSMs share a key, and moves to a new key before the budget runs out.

At a sustained one signature per second, 2^21 lasts about 24 days and 2^28 about 8.5 years. At ten per second, 2^28 lasts about 310 days. A single-key post-quantum input uses one signature. A [2-of-3 spend](https://zips.z.cash/zip-0273#single-keybody) uses two signatures for one input, charging one to each participating key’s budget. An exchange should use custody keys.

## Memory and time

A custody key builds all 65,536 leaves of the top tree at setup. A regular key builds 512 and derives the seven right siblings above them from SK.prf ([specification, section 1.4](spec.md#14-pruned-regular-keys)). The prepared top tree must stay in memory while the key signs. The HSM can keep it for as long as the key is loaded, or rebuild it from K, S and the mode each time it loads the key. A device for which that rebuild is too slow can store the top-tree leaves, which are public, and pass them to `SigningKey::from_seed_and_top_leaves` with K, the mode and the public key. For a regular key that's 10,240 bytes of storage. The restore skips building the leaves, more than 99% of setup, and checks one leaf against K and the rebuilt root against the public key. The HSM must authenticate the stored public key itself, because those checks don't stop someone who can change its storage. It saves time, not memory: the restored key holds the same prepared tree, and the restore copies the leaves into it. The heap figures below are the reference signer's.

| | Regular | Custody |
| --- | ---: | ---: |
| Top-tree leaves built at setup | 512 | 65,536 |
| Heap held by a prepared key | about 22 KB | about 2.6 MB |
| Additional heap while signing | about 13 KB | about 18 KB |
| Setup: F calls (one BLAKE2s compression each) | 217,088 | 27,787,264 |
| Setup: BLAKE2b compressions in T (nine per one-time public key) | 4,608 | 589,824 |
| Setup: binary parents H (one BLAKE2s compression each) | 518 | 65,535 |
| Signing: F calls | 146,281 | 254,825 |
| Signing: binary parents H | 18,670 | 18,924 |
| Signing: BLAKE2b compressions in T | 2,307 | 4,611 |
| Signing, mean: one-time digit hashes (one BLAKE2s compression each) | about 12,400 | about 12,400 |
| Signing, mean: randomizer candidates | about 512 | 1 |

The custody key holds every node of its top tree: 131,071 nodes of 20 bytes, 2,621,420 bytes. The additional heap while signing is the 7,812-byte signature buffer and one rebuilt lower tree at a time. Every signature makes the same number of F and H calls. The digit hashes and randomizer candidates vary with the signature, and the table gives their expected values ([specification, section 5](spec.md#5-signing)): about 4,141 counters per layer, and one randomizer candidate in 512 for a regular key. The `trace` feature counts each of these. Custody signing costs more F calls than regular signing because it builds all 256 leaves of each of the two lower trees instead of 128. Regular signing instead spends three BLAKE2b compressions on each randomizer candidate for a 32-byte digest.

For scale, a Ledger Nano S Plus sets up a regular key in 9.6 s and signs in 8.4 s (median, [measurements](measurements.md#blake2s-parents-in-fors-and-xmss)). Custody setup on the same device would take about 20 minutes. On one core of an Apple M4 Max, custody setup took about 2.4 s, and a signature took about 15 ms with a regular key and 24 ms with a custody key. Leaves are independent, so setup can be spread across cores, as long as the tree is folded in leaf order. The reference signer does this when built with the standard library.

## Builds

The library is `no_std` and forbids unsafe code.

- **Signer.** `zpq-blake2-160 = { version = "=0.5.0-alpha.1", default-features = false, features = ["sign"] }` needs `alloc` and a global allocator, but no standard library. Without the standard library, custody setup runs on one thread.
- **Verifier only.** `zpq-blake2-160 = { version = "=0.5.0-alpha.1", default-features = false }` needs no allocator.

CI builds both, and the signer with tracing, for `thumbv7em-none-eabihf` (Cortex-M4F).

## Secrets and faults

The [security notes on signing devices](security.md#signing-devices) apply to an HSM in full. In short:

- **Wiping.** The reference signer wipes the borrowed K buffer in place, the derived seeds, FORS secrets, secret chain values and temporary signature buffers. The HSM must wipe its own copies, and compiler copies on the stack are out of the library's control.
- **Faults.** One corrupted tree computation, or a skipped one-time counter, gives a signature that still verifies but helps an attacker forge. Verifying a signature before releasing it does not catch a skipped counter. The known defence is to compute the signature twice and release it only if both results match, which roughly doubles signing time. Signing is deterministic, so the two results must be identical.
- **Power analysis.** The secret seed is hashed tens of thousands of times per signature with known, changing addresses, the setting of published attacks on this family of schemes.

## Vectors to reproduce

[`vectors/kat.json`](../vectors/kat.json) lists every case ([specification, section 9](spec.md#9-test-vectors)). An implementation must reproduce, byte for byte, the `public_key` and `signature` of every case that records a `secret`: seven regular and three custody cases. Each such case gives the inputs `secret` (K), `pk_seed` (S), `mode`, `message` and `context`. Start with these three:

| Case | Mode | What it shows |
| --- | --- | --- |
| `zcash-digest-regular` | regular | A 32-byte digest signed under `ZcashT`. |
| `zcash-digest-custody` | custody | A 32-byte digest signed under `ZcashT`. |
| `custody-same-inputs-as-32-byte-message` | custody | The K, S, message and context of `32-byte-message` in custody mode. The public seed is the same and the public root differs. Only a test key may reuse K and S across modes ([inputs](#inputs)). |

The other fields of an honest case locate a mismatch: the derived SK.seed and SK.prf, the randomizer counter, the FORS leaf indices and public key, the hypertree position, the one-time counters, each layer's root and, for a regular key, the omitted siblings. `vectors/pk.bin` is the public key of `fixture-key-message-130`, and `vectors/130.sig` to `vectors/139.sig` are its signatures of the messages in the matching `.msg` files, under the empty context. `130.sig` is the signature of that case.

An HSM that verifies before it releases a signature must also agree with every other case, valid or not. The case `second-counter-in-layer-0` is valid, but a signer must never produce it. [`host/verify.py`](../host/verify.py) is an independent Python verifier, and [`host/test_vectors.py`](../host/test_vectors.py) rebuilds the derived seeds and randomizers from the specification.
