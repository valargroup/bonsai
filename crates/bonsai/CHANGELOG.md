# Standard Bonsai changelog

This file tracks `zpq-blake2-160`, including changes to its optional `lite` module.
The [Bonsai Lite changelog](../bonsai-lite/CHANGELOG.md) tracks releases of `zpq-blake2-144`.

## 0.5.0-alpha.2 (2026-12-27)

### Breaking changes

- Bonsai Lite uses 17 FORS trees instead of 18, five forced zero bits instead of six and a twelve-level top tree instead of eleven. Signatures shrink from 9,134 to 8,954 bytes and verification takes ten fewer hash compressions. Lite keys and signatures from 0.5.0-alpha.1 are not valid under the new parameters, so regenerate them. Standard Bonsai is unchanged.

### Other changes

- Standard Bonsai now uses `zpq-blake2-core` directly. The optional `lite` module remains available. A compatible core update for Lite requires no new standard Bonsai release.
- The optional `simd` feature adds a multi-lane BLAKE2s kernel on `commonware-simd`. It runs on CPUs with AVX-512, AVX2, NEON or SVE2, and other CPUs keep the scalar path. It needs Rust 1.95 and changes no key or signature. The default build and its minimum Rust version stay the same.
- With `simd`, key setup and the two lower trees of each signature build one-time public keys in SIMD lanes.
- With `simd`, signing builds the FORS trees in SIMD lanes.
- With `simd`, signing searches one-time counters in SIMD lanes and still emits the smallest qualifying counter.

## 0.5.0-alpha.1 (2026-12-24)

Standard Bonsai keeps the key derivation, signature format and test vectors of 0.4.0.
Existing callers continue to use standard Bonsai even when the `lite` feature is enabled.

### New features

- The optional `lite` feature adds [Bonsai Lite](../../docs/lite.md) signing and verification under `lite::`. The `verify` command still uses standard Bonsai. Use public test inputs for Lite. Its signing budget has yet to be established.
- Both profiles let a signer save public top-tree leaves with `SigningKey::top_leaves` and reload a key faster with `SigningKey::from_seed_and_top_leaves`. Restore checks the leaf count, the first leaf against the secret and the rebuilt root against the supplied public key. A mismatch returns `Error::TopLeavesMismatch`. The signer must authenticate the stored public key before signing.

### Other changes

- Signing builds use RustCrypto BLAKE2 0.11 to wipe hash states and input buffers on drop. The signer also wipes the full BLAKE2s digest when deriving FORS and WOTS secrets and computing secret chain steps.
- The [Lean proofs](../../fv/README.md#refinement-of-the-rust-code) relate the standard Rust verifier and signer to the specification. They assume a correctly prepared signing key. Key generation, restoration and Bonsai Lite are outside these proofs.

## 0.4.0 (2026-12-14)

This release uses the same scheme, signing API and test vectors as 0.4.0-rc.3.
The [security review status](../../README.md#bonsai) also applies to this release.

### Breaking changes since 0.3.0

- FORS and XMSS parents use BLAKE2s-256. The revised parameter block commits to the hash choices and personalizations, and key generation derives both signing seeds from one 40-byte secret. The message digest and randomizer use native BLAKE2b personalization. Derived siblings and WOTS digits also use their native personalization fields.
- `SigningKey::from_seed` and `SigningKey::from_seed_traced` replace the two-seed constructors. Pass the 40-byte secret by mutable reference. The constructor wipes that buffer on return or unwind.
- Signing and verification now take a context of up to 255 bytes. Pass an empty context when the application has none. The signing methods return a `Result`, and the `verify` binary accepts an optional context file.
- The Ledger test signer moved to the Zcash Ledger app. The [measurements](../../docs/measurements.md) retain the historical timings and the revision used to collect them.

### Other changes

- `is_canonical` lets a wallet check that a signature verifies and each one-time signature uses the smallest qualifying counter. The consensus `verify` function accepts any qualifying counter.
- `SigningKey::mode` reports whether a key uses regular or custody mode. The [HSM guide](../../docs/hsm.md) describes both modes, and the vectors cover context boundaries and Zcash transaction digests in both modes.

### Compatibility

0.4.0 restores keys and verifies signatures from 0.4.0-rc.2 and 0.4.0-rc.3. To recover a key or verify a signature from 0.3.0 or 0.4.0-rc.1, use the original version. The public key and signature lengths and the v1 labels are shared across these revisions, so keep the scheme revision with the key's recovery information.

## 0.4.0-rc.3 (2026-12-12)

### Breaking changes

- `SigningKey::from_seed` and `SigningKey::from_seed_traced` take `secret: &mut [u8; 40]` instead of `[u8; 40]` by value and wipe the borrowed buffer in place on return or unwind.

### Other changes

- Wallets can use `is_canonical` before broadcasting to check that a signature verifies and each one-time signature uses the smallest qualifying counter. Consensus verification with `verify` still accepts any qualifying counter.
- `SigningKey::mode` reports whether a key uses regular or custody mode.
- `vectors/kat.json` adds three honest cases and leaves the existing ones unchanged. `zcash-digest-regular` and `zcash-digest-custody` sign a 32-byte digest under the context `ZcashT`, as Zcash does. `custody-same-inputs-as-32-byte-message` signs the inputs of `32-byte-message` with a custody key, so the two keys share a public seed and differ in the public root. Custody mode now has three cases.
- [docs/hsm.md](../../docs/hsm.md) describes what a hardware security module must implement to sign: the inputs, the signing operation, the budgets its caller enforces, the memory and time of each mode, the builds and the vectors to reproduce.
- Remove the Ledger test signer (`ledger/`), its host scripts and `vectors/ledger-bench.txt`. The Bonsai Ledger signer now lives in the Zcash Ledger app. The recorded Nano S Plus timings stay in the [measurements](../../docs/measurements.md), which point to the last commit with the firmware for reproduction.

## 0.4.0-rc.2 (2026-12-09)

### Breaking changes

- The message digest and the randomizer use BLAKE2b personalization in place of in-band labels: `ZPQMSGv1` for the first digest stage, `ZPQDGSv1` for the second and `ZPQRNDv1` for the randomizer. All five names use eight ASCII bytes. BLAKE2b appends eight zero bytes to fill its personalization field. The second stage drops its four zero padding bytes and hashes 104 bytes. The first stage now fits one BLAKE2b block when the context and message total at most 66 bytes (68 including the two-byte header), up from a 48-byte message before. Every implementation must change together. The construction needs the auditors' review.
- Bonsai takes a signing context, as FIPS 205 pure SLH-DSA does, and binds it to the message as `0x00 || len(ctx) || ctx || M`. `SigningKey::sign(message, context)` returns `Result<[u8; SIGNATURE_BYTES], Error>` and fails with `Error::ContextTooLong` for a context over 255 bytes. `verify(public_key, message, context, signature)` rejects such a context. `sign_traced` takes the context and returns a `Result` too. Pass an empty context to sign a message with no context. The `verify` binary takes an optional fourth argument, a file holding the context.
- Derived right siblings use the BLAKE2b personalization `ZPQPRNv1` and hash the 20-byte public seed followed by the 22-byte address. The WOTS digit hash uses the eight-byte BLAKE2s personalization `ZPQWOTv1` over the seed, address, signed node and counter. The parameter block commits to all five personalizations and is now 171 bytes. Seed derivation drops its in-band label and hashes the mode, role and parameter-block digest under the 40-byte secret. The revised construction produces different keys and signatures for the same inputs. All version names stay at v1, which now names this construction. Keep the previous implementation to restore 0.4.0-rc.1 keys and verify their signatures, and give new keys a fresh public seed.
- `vectors/kat.json` drops the `key_label` field, records each case's `context`, and adds context cases.

### Other changes

- Trace timings saturate at zero if the clock moves backwards.

- The reference signer wipes its secret inputs even when key generation unwinds, and clears derived secrets and temporary signature buffers on drop.

## 0.4.0-rc.1 (2026-12-07)

The BLAKE2s parent hash and revised parameter block still require security review.

### Breaking changes

- Replace `SigningKey::from_seeds` and `from_seeds_traced` with `from_seed` and
  `from_seed_traced`. For new keys, pass one 40-byte secret. If migrating from
  the unreleased BLAKE2s parent implementation, concatenate the two 20-byte
  secrets in argument order and keep the same mode and public seed. This
  preserves keys and signatures only within that implementation.
- In `vectors/kat.json`, `secret` replaces `sk_seed` and `sk_prf` with their
  concatenated hex strings in that order.
- FORS and XMSS parents use BLAKE2s-256. The scheme labels remain at v1. Key derivation now commits to the parent hash, changing public roots and signatures. Restore 0.3.0 keys with the original implementation and verify existing signatures with it. For new keys, generate a fresh public seed or derive it on a path unique to the revision, mode and key index. Key and signature sizes are unchanged.
- Trace counts now report binary parents under `h`. Only FORS roots and WOTS chain ends contribute to `t` and `t_blocks`.
- The separate Ledger benchmark app now returns 80 bytes instead of 76 for its information request. Update the benchmark host and app together. The streaming signature layout is unchanged.

### Performance

- Median signing time on a physical Ledger Nano S Plus fell from 11.253 s to 8.380 s across the same ten messages. Verification of a 32-byte message uses 654 BLAKE2s and 33 BLAKE2b compressions. See the [measurements](../../docs/measurements.md#blake2s-parents-in-fors-and-xmss).

## 0.3.0 (2026-12-06)

This is the first release under the `zpq-blake2-160` name. The previous Bonsai
release was `zpq-sha2-160` 0.2.0.

### Breaking changes

- Change the Cargo dependency to `zpq-blake2-160` and Rust imports to
  `zpq_blake2_160`. Remove the `ring-verifier` and `sha512-m4-asm` features.
  The trace module no longer exposes `time_sha512_core`. Verification still
  works with default features disabled.
- The new suite uses BLAKE2s-256 and BLAKE2b-512, including native keyed
  BLAKE2 for seed derivation. The same secret inputs produce a different
  public key. Keep the SHA-2 implementation for existing SHA-2 keys and
  signatures. Never reuse cached paths across suites.

### Compatibility

Bonsai retains WOTS+C, 40-byte public keys and 7,812-byte signatures.
Lengths alone cannot identify the suite. The [specification](../../docs/spec.md)
and [test vectors](../../vectors/) describe the BLAKE2 version.
