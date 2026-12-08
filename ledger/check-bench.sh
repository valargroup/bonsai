#!/usr/bin/env bash
# Build the bench app and check its BLAKE2s states, hash counts and try counts on the emulator.
set -euo pipefail
cd "$(dirname "$0")/.."
./ledger/build.sh nanosplus --features bench
export APDU_PORT=${APDU_PORT:-17922}
bounded-run emulator start --max 900 --port "$APDU_PORT" -- ./ledger/speculos.sh
trap 'bounded-run emulator stop' EXIT
python3 host/check_compression.py --port "$APDU_PORT"
python3 host/check_benchmark.py --port "$APDU_PORT"
