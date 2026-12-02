# Measurements and vectors

## Selected profile

| Quantity | Model | Observed | Limit |
| --- | ---: | ---: | ---: |
| Nano S Plus, regular key setup | 21.6 s | 20.88 s | 30 s |
| Nano S Plus, regular signing p90 | 23.83 s | 22.81 s | 25 s |
| Four x86-64 vCPUs, fresh custody setup | 1.09 s | 3.05 s median of three | 10 s |
| Four x86-64 vCPUs, custody signing p90 | 27.5 ms | 100.84 ms across 90 signatures | 1 s |
| Verifier work relative to the historical baseline | 0.896× | | |

### Native x86-64 custody measurements

Each trial started a fresh process pinned to four vCPUs (4–7) on a shared eight-vCPU Linux KVM host, DO-Premium-Intel without SHA-NI. The release binary was built with Rust 1.87.0 for Linux x86-64. The timed implementation is preserved in `e83a656`. The measured executable's SHA-256 was `c7d556fa80f0364ac4affa9751fec4c02a4e0d87af1a5c86cb99a243c32fbebc`. Each setup built all 65,536 leaves. Each trial then signed the same 30 messages with the tree resident and verified every signature outside the timer. [Raw custody samples](custody-timings.csv)

| Trial | Setup | Signing p90 |
| --- | ---: | ---: |
| A | 4.410 s | 91.27 ms |
| B | 2.988 s | 90.66 ms |
| C | 3.046 s | 102.48 ms |

All three trials met both limits. Each trial's nearest-rank p90 is the 27th sorted signature time. The pooled p90 is the 81st of 90.

### Physical Nano S Plus

On December 2, 2026, a physical Ledger Nano S Plus signed messages 130 through 159 over USB after one fresh setup with an empty companion cache. Setup took **20.88 s**, 9.12 s below the 30 s limit. The nearest-rank signing p90 was **22.81 s**, 2.19 s below the 25 s limit. The median was 21.81 s and individual times ranged from 16.31 to 24.44 s. Setup and signing include USB exchanges and host work through the last device response. The companion retained its cache between messages. [Raw Nano S Plus samples](ledger-timings.csv)

The device ran the firmware from `e83a656`, with Ledger application hash `fba987253a7717cb1e2dbeb8250b1de448b21a3075d4788f7cff9b129cb716ff`. All 30 signatures passed independent verification. The first ten matched the published vectors byte for byte and the SHA-256 digests of all 30 matched the separate Speculos run. The 320-byte top authentication path crossed USB in two fragments for every signature.

## Why this layout

The selected frontier layout uses a 16-level top tree and two 7-level lower trees. Compared with the earlier 7,920-byte candidate, it adds 180 bytes per signature and reduces the custody top tree from 262,144 leaves to 65,536. The earlier candidate took 15.41 s to set up on four vCPUs. The new profile also raises the modeled regular 160-bit FORS lifetime from 2^21.5 to 2^22.29 signatures. At digit sum 236 the model predicts 1.17 s of regular signing margin. [Parameter study](https://pq-transparent.valargroup.dev/)

The regular timing model uses 0.66 s fixed cost, 0.56 ms per FORS leaf, 42.2 ms per one-time key and 1.14 ms per randomizer attempt. The counter cost of 0.1 ms is assumed. Seven pruned bits imply 128 randomizer trials on average. The exact digit distribution gives roughly 2,778 trials per layer. The study uses a 2.3× p90 multiplier for randomizer trials and a layer-dependent multiplier for total counter trials, calibrated to the historical 19.68 s observation. Drift reached 0.58 s at high try counts.

Custody setup assumes 50 µs per one-time key and three effective cores on four vCPUs. The verifier comparison counts compression blocks with SHA-512 weighted 1.7. It omits the single outer digest and the pruning placeholders. Signing lifetime estimates and their scope are in the [security notes](security.md).

## Reproduction

- **Ledger.** Build the firmware as described in the [device guide](ledger.md). With the selected fixture running on an unlocked Nano S Plus, run `python3 host/measure_ledger.py --usb selected-ledger.csv`. The runner starts with an empty companion cache, sets up one key and signs public fixture messages 130 through 159. Each signature passes independent verification. The first ten also match the checked-in vectors. Signing time includes the exchanges and companion work through the final response, before independent verification.
- **Custody.** On Linux x86-64, run `cargo build --release --locked --example custody_timing`, then run `taskset -c 0-3 target/release/examples/custody_timing` using four CPUs available on that host. The harness times fresh key setup and each signature, keeps the prepared tree in memory and verifies each result outside the timer. Record the source commit, CPU model and SHA instruction availability with the CSV. For both runs the nearest-rank p90 is the 27th of 30 sorted observations.

## Historical baseline

The earlier physical Nano S Plus build took **21.14 s** to set up and **19.68 s p90** to sign 30 messages (19.08 s mean, 20.05 s maximum). Those samples belong to the earlier profile, test messages and setup protocol. Its vectors are available at commit `0c02ff2`. [Historical raw timings](hardware-timings.csv)

## Conformance vectors

The Rust reference signer generates the [binary fixtures and labeled vectors](../vectors/). The independent Python verifier checks both modes. Speculos reproduces the regular fixture byte for byte. The custody fixture exercises position bit 29. The reference tests compare serial and parallel custody setup and signing on identical inputs.
