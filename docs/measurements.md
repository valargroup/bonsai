# Measurements and vectors

## Selected profile

| Quantity | Model for the selected profile | Acceptance limit |
| --- | ---: | ---: |
| Nano S Plus, regular key setup | 21.6 s | 30 s |
| Nano S Plus, regular signing p90 | 23.8 s | 25 s |
| Four x86-64 vCPUs, custody setup | 4.4 s | 10 s |
| x86-64, custody signing p90 with the top tree in memory | about 25 ms | 1 s |
| Verifier work, relative to the previous layout | 0.885× | ranking criterion |

**Native x86-64 custody run.** Fresh setup took **15.41 s**, exceeding the 10 s limit. The nearest-rank signing p90 was **89.6 ms**, within the 1 s limit. All thirty signatures verified. The release binary was built from `696d3f2460ed9cdc044174fa7fa90e5c4a5c2b15` with Rust 1.87 and run directly on Linux under KVM on a DO-Premium-Intel CPU without SHA-NI. The VM exposed eight vCPUs and CPU affinity restricted the process to four (4–7). The host was shared. The signing run reused the prepared top tree. [Raw custody timings](custody-timings.csv)

**Physical Nano S Plus.** A device was unavailable for the selected-profile measurement. The emulator checks the 360-byte authentication path, cache behavior and exact signatures. Its elapsed time does not measure device performance.

## Why this layout

The search found 81 passing layouts and 14 layouts on the frontier when comparing size, verifier work, regular signing lifetime and regular signing p90. The smallest frontier layout is 7,900 bytes. The selected 7,920-byte layout leaves a predicted 1.2 seconds of signing margin at the chosen digit sum. Its 48-byte binding is included in that size. [Parameter study](https://pq-transparent.valargroup.dev/)

The regular timing model uses 0.66 s fixed cost, 0.56 ms per FORS leaf, 42.2 ms per one-time key and 1.14 ms per randomizer attempt. The counter cost of 0.1 ms is assumed. Nine pruned bits imply 512 randomizer trials on average. The exact digit distribution gives roughly 1,971 trials per WOTS counter. The study uses a 2.3× p90 multiplier for randomizer trials and a layer-dependent multiplier for total counter trials, calibrated to the historical 19.68 s observation. Drift reached 0.58 s at high try counts.

Custody setup assumes 50 µs per one-time key and three effective cores on four vCPUs. The verifier comparison counts compression blocks with SHA-512 weighted 1.7. It omits the single outer digest and the pruning placeholders. Signing lifetime estimates and their scope are in the [security notes](security.md).

## Reproduction

- **Ledger.** Build the firmware as described in the [device guide](ledger.md). With the selected fixture running on an unlocked Nano S Plus, run `python3 host/measure_ledger.py --usb selected-ledger.csv`. The runner starts with an empty companion cache, sets up one key and signs public fixture messages 130 through 159. Each signature passes independent verification. The first ten also match the checked-in vectors. Signing time includes the exchanges and companion work through the final response, before independent verification.
- **Custody.** On Linux x86-64, run `cargo build --release --locked --example custody_timing`, then run `taskset -c 0-3 target/release/examples/custody_timing` using four CPUs available on that host. The harness times fresh key setup and each signature, keeps the prepared tree in memory and verifies each result outside the timer. Record the source commit, CPU model and SHA instruction availability with the CSV. For both runs the nearest-rank p90 is the 27th of 30 sorted observations.

## Historical baseline

The earlier physical Nano S Plus build took **21.14 s** to set up and **19.68 s p90** to sign 30 messages (19.08 s mean, 20.05 s maximum). Those samples belong to the earlier profile, test messages and setup protocol. Its vectors are available at commit `0c02ff2`. [Historical raw timings](hardware-timings.csv)

## Conformance vectors

The Rust reference signer generates the [binary fixtures and labeled vectors](../vectors/). The independent Python verifier checks both modes. Speculos reproduces the regular fixture byte for byte. The custody fixture exercises position bit 31. The reference tests compare serial and parallel custody setup and signing on identical inputs.
