# W375 signing experiment

Generate a fresh test signature on a Mac or Linux host and verify it with
Python. The pruned and unpruned signers use the same record format and
verifier. This standalone prototype retains its original test derivation and
22-byte addresses with binary FORS trees and 9,134-byte signatures.
[Bonsai v2](../../docs/v2.md) uses ten-byte addresses with three-child FORS
trees and 9,890-byte signatures. Each format needs its own verifier settings.

**Test only.** Each invocation generates a disposable key and signs the fixed
2×2 fixture digest (32 copies of byte `0x5a` in context `ZcashT`). It does
not accept a wallet seed or a transaction. These tests check interoperability.
They do not establish a signing lifetime or a security level.

## Run both profiles

From this directory, use stable Rust (1.88 or newer), Python 3 and a
Unix host with `/dev/urandom`. No hardware wallet or Python dependencies
are required.

```sh
python3 -m unittest -v test_w375
```

To keep records for the Hinoki prover, choose new output paths.

```sh
cargo run --locked --release -- pruned.bin
cargo run --locked --release --features unpruned -- unpruned.bin
python3 verify.py pruned.bin
python3 verify.py unpruned.bin
```

A record holds a 36-byte public key, the 32-byte test digest and a
9,134-byte signature. The command refuses to overwrite an existing file.
The verifier checks the signature before optionally packing the private
witness with `--packed FILE`.

## Profile

| Parameter | Pruned (default) | Unpruned |
|---|---:|---:|
| Top and bottom heights | 11 + 9 | 11 + 9 |
| Active heights | 10 + 7 | 11 + 9 |
| Top leaves | 1,024 | 2,048 |
| Leaves per bottom tree | 128 | 512 |

Both use 18-byte nodes, 18 FORS trees of height 10, six forced bits,
Winternitz base 2 and digit sum 91. W375 refers to 375 hash compressions
in the signature verification circuit. The host signer rebuilds the
authentication path in memory. The Ledger test uses USB for that step.

## Hardware benchmark

In one physical run the Nano S Plus generated a pruned key in **24.36 s**
and signed in **7.15 s**, including USB transfer and excluding review.
The iPhone 16e took 463 ms to load its cached key and 1.69 s to prove.
The M4 Max verified in 107 ms (median of 48 warm single-worker runs).
The unpruned signer was tested in Speculos.

The [companion benchmark](https://github.com/valargroup/ledger-bonsai-hinoki/tree/6c4e4fd66630a7944dea321710b0d2e02cea21cd/w375)
contains the Nano app, proof circuit, two emulator fixtures, and
[W366 comparison](https://github.com/valargroup/ledger-bonsai-hinoki/blob/6c4e4fd66630a7944dea321710b0d2e02cea21cd/w375/results/comparison.csv).
Its replay command accepts a record from either profile with `--record FILE`.
The benchmark uses one signature for two synthetic inputs and a test registration tag.

The signer and BLAKE2 code derive from
[Valargroup's Ledger implementation](https://github.com/valargroup/app-zcash/tree/e55081f0b7f440b595fa4fb941e9f80a95caa171/src/bonsai)
under [Apache-2.0](../../LICENSE). This port uses the W375 test parameters,
supports both pruning modes, and replaces the device transport with a
local fixture driver.
