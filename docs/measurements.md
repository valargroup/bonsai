# Measurements

## Nano S Plus streaming firmware

### BLAKE2s parents in FORS and XMSS

On December 6, 2026, one physical Ledger Nano S Plus ran the streaming signer with BLAKE2b parents and then with BLAKE2s parents over USB HID. For each revision the host set up public regular fixture key zero, requested messages 130–139 in order, then repeated setup twice. The host checked every public key and signature against the corresponding Rust vectors and independently verified the signatures in Python.

| Operation | BLAKE2b parents | BLAKE2s parents | Reduction |
| --- | ---: | ---: | ---: |
| Median setup | 9.592 s | 9.562 s | 0.32% |
| Median signing | 11.253 s | 8.380 s | 25.53% |
| Mean signing | 11.278 s | 8.527 s | 24.40% |
| Signing p90 | 12.111 s | 9.465 s | 21.85% |

The timer includes USB transfer and host cache work through the final device response. Verification and CSV writes follow the timer. Each run began with an empty host cache and recorded 20 fills and zero hits. The p90 is the ninth smallest of ten times. Each signing row repeats the first setup time. The BLAKE2s parent application hash was `85083ff63b5757f7f32f9c5625d9a8513aa4ffd328b65401b65361a8e194a894`.

The signer hashes 18 × 1,023 FORS parents per signature. Its Thumb-2 BLAKE2s path now handles those parents and the XMSS parents. Both builds use v1 labels. The new parent hash name in the parameter block changes the derived secrets, randomizers and digit searches, so this comparison measures the complete revision. Individual messages can require different numbers of attempts.

- [BLAKE2b setup](ledger-parents-blake2b-setups.csv) and [signing](ledger-parents-blake2b-stream.csv) with [the prior vectors](https://github.com/valargroup/bonsai/tree/a0d7ec57a30cb14848a924ff50327aeedf23703f/vectors)
- [BLAKE2s setup](ledger-parents-blake2s-setups.csv) and [signing](ledger-parents-blake2s-stream.csv) with [the vectors used for this measurement](https://github.com/valargroup/bonsai/tree/6e6450db7b3cc849c1a98a344de711c021e69924/vectors)

## Reproduction

The streaming Ledger firmware and its host scripts were removed from this repository. To repeat the run, check out [the last commit that has them](https://github.com/valargroup/bonsai/blob/33a31656ec70653e3e6736dbe205476c2843cc20/docs/ledger.md), build the firmware as its device guide describes, open the test app, then run from that checkout:

```sh
python3 host/measure_ledger.py --usb ledger-timing.csv
```

The runner starts with an empty host cache and records one setup followed by 30 signatures. Use the first ten rows (messages 130–139) to match the signing sample above. Run two additional fresh setups to reproduce the three-trial setup median. The runner independently verifies every signature and compares the first ten with the checked-in vectors. For Flex, use the build command in the device guide and add `--device Flex` to label the CSV.

For custody mode on Linux x86-64, choose four available CPUs and run:

```sh
cargo build --release --locked --example custody_timing
taskset -c 0-3 target/release/examples/custody_timing
```

The example times fresh key setup and 30 signatures with the prepared tree in memory. Verification runs outside the timer. Record the source commit, CPU model, and SHA instruction availability. The nearest-rank p90 is the 27th smallest of the 30 signing times.

## Historical measurements

Earlier BLAKE2 experiments, the SHA-2 Ledger and custody runs, and their original CSVs are available in the [benchmark writeup at this pinned commit](https://github.com/valargroup/bonsai/blob/a50f1afed2feb438a8045919c6220d6d51de485c/docs/measurements.md).
