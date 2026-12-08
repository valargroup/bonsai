#!/usr/bin/env bash
# Build the bench app and check it in Speculos: full BLAKE2s states and BLAKE2b digests, the
# benchmark counters, and one bench run through the Thumb-2 rounds.
set -euo pipefail
cd "$(dirname "$0")/.."
./ledger/build.sh nanosplus --features bench
export APDU_PORT=${APDU_PORT:-17923}
bounded-run emulator start --max 900 --port "$APDU_PORT" -- ./ledger/speculos.sh
trap 'bounded-run emulator stop' EXIT
python3 host/check_compression.py --port "$APDU_PORT"
python3 host/check_benchmark.py --port "$APDU_PORT"
python3 host/bench_ledger.py --port "$APDU_PORT" --iterations 1 --backends thumb > /dev/null
echo "Bench app checks passed."
