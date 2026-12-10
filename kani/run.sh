#!/usr/bin/env bash
# Runs the Kani proofs in src/kani. See kani/README.md.
#
#   kani/run.sh                     run every proof, in parallel, and print a summary
#   kani/run.sh --harness position  run the proofs whose name contains this (repeatable)
#   kani/run.sh --plant NAME        plant one known bug in a copy of the crate and run the proof
#                                   that must catch it; exits 0 when Kani reports a failure
#   kani/run.sh --plants            run every planted bug
#   kani/run.sh --list | --list-plants
#
# KANI_JOBS (default 4) proofs run at once; each stops after KANI_TIMEOUT (default 30m).
set -euo pipefail

KANI_DIR=$(cd "$(dirname "$0")" && pwd)
ROOT=$(cd "$KANI_DIR/.." && pwd)
OUT="$ROOT/target/kani-runs"

# A bug each proof must catch: name | file under src/ | perl substitution | proof
PLANTS=(
  'position_shift|hash.rs|s/tree: index >> height,/tree: index >> (height - 1),/|kani::position::position_split'
  'digest_shift|hash.rs|s/bits\(&digest, tree \* FORS_HEIGHT, FORS_HEIGHT\)/bits(&digest, tree * FORS_HEIGHT + 1, FORS_HEIGHT)/|kani::digest::digest_split'
  'digest_tail|hash.rs|s/index: bits\(&digest, fors_bits, TOTAL_HEIGHT\)/index: bits(&digest, fors_bits + 1, TOTAL_HEIGHT)/|kani::digest::digest_tail_unread'
  'digest_overlap|hash.rs|s/bits\(&digest, tree \* FORS_HEIGHT, FORS_HEIGHT\)/bits(&digest, tree * FORS_HEIGHT, FORS_HEIGHT + 1)/|kani::digest::digest_bits_partition'
)

field() { echo "$1" | awk -F'|' -v n="$2" '{print $n}'; }

run_kani() { # crate directory, then cargo kani arguments
  local dir=$1
  shift
  (cd "$dir" && cargo kani --no-default-features -Z stubbing --output-format terse \
    -Z unstable-options --harness-timeout "${KANI_TIMEOUT:-30m}" "$@")
}

# Every proof as "<path> <unwind bound>", read from src/kani.
list_harnesses() {
  local file module
  for file in "$ROOT"/src/kani/*.rs; do
    module=$(basename "$file" .rs)
    awk -v p="kani::$module" '
      /#\[kani::proof\]/ { proof = 1; unwind = "none" }
      /#\[kani::unwind\(/ { match($0, /[0-9]+/); unwind = substr($0, RSTART, RLENGTH) }
      /macro_rules!/ { macro_unwind = "" }
      proof && /^ *fn [a-z_0-9]+\(\)/ && !/\$/ { sub(/^ *fn /, ""); sub(/\(.*/, ""); print p "::" $0, unwind; proof = 0 }
      proof && /fn \$name/ { macro_unwind = unwind; proof = 0 }
      /^[a-z_]+_harness!\(/ { sub(/^[a-z_]+_harness!\(/, ""); sub(/,.*/, ""); print p "::" $0, macro_unwind }
    ' "$file"
  done
}

# PROVED, FAILED, TIMEOUT or ERROR, and the verification time, from a log.
verdict() {
  local result time
  if grep -q 'CBMC timed out' "$1"; then result=TIMEOUT
  elif grep -q 'VERIFICATION:- SUCCESSFUL' "$1"; then result=PROVED
  elif grep -q 'VERIFICATION:- FAILED' "$1"; then result=FAILED
  else result=ERROR; fi
  time=$(grep -o 'Verification Time: [0-9.]*' "$1" | awk '{printf "%.1fs", $3}')
  [ "$result" = TIMEOUT ] && time=">${KANI_TIMEOUT:-30m}"
  echo "$result ${time:-?}"
}

plant() { # name: copies the crate, applies the bug, runs its proof
  local spec name dir file harness
  for spec in "${PLANTS[@]}"; do
    name=$(field "$spec" 1)
    [ "$name" = "$1" ] || continue
    dir="$OUT/plant-$name"
    rm -rf "$dir"
    mkdir -p "$dir"
    cp "$ROOT/Cargo.toml" "$ROOT/Cargo.lock" "$ROOT/README.md" "$ROOT/LICENSE" "$dir/"
    cp -R "$ROOT/src" "$ROOT/examples" "$dir/"
    printf '\n[workspace]\n' >> "$dir/Cargo.toml"
    file="$dir/src/$(field "$spec" 2)"
    cp "$file" "$file.orig"
    perl -0pi -e "$(field "$spec" 3)" "$file"
    if cmp -s "$file" "$file.orig"; then
      echo "run.sh: plant $name did not change $(field "$spec" 2); the code moved" >&2
      return 2
    fi
    harness=$(field "$spec" 4)
    echo "run.sh: planted $name; expecting $harness to fail"
    CARGO_TARGET_DIR="$dir/target" run_kani "$dir" --harness "$harness" --exact > "$dir/kani.log" 2>&1 || true
    grep -E 'Failed Checks|VERIFICATION:|Verification Time|timed out' "$dir/kani.log" || true
    case $(verdict "$dir/kani.log") in
      FAILED*) echo "run.sh: plant $name caught"; return 0 ;;
      TIMEOUT*) echo "run.sh: plant $name TIMEOUT" >&2; return 3 ;;
      *) echo "run.sh: plant $name MISSED" >&2; return 1 ;;
    esac
  done
  echo "run.sh: unknown plant $1 (see --list-plants)" >&2
  return 2
}

patterns=()
mode=run
plant_name=""
while [ $# -gt 0 ]; do
  case "$1" in
    --harness) patterns+=("$2"); shift 2 ;;
    --plant) mode=plant; plant_name=$2; shift 2 ;;
    --plants) mode=plants; shift ;;
    --list) list_harnesses; exit 0 ;;
    --list-plants)
      for spec in "${PLANTS[@]}"; do echo "$(field "$spec" 1) -> $(field "$spec" 4)"; done
      exit 0 ;;
    *) echo "usage: $0 [--harness NAME]... | --plant NAME | --plants | --list | --list-plants" >&2; exit 2 ;;
  esac
done
mkdir -p "$OUT"

case $mode in
  plant)
    plant "$plant_name"
    exit $? ;;
  plants)
    export -f plant run_kani verdict field
    export OUT ROOT KANI_TIMEOUT
    for spec in "${PLANTS[@]}"; do field "$spec" 1; done |
      xargs -P "${KANI_JOBS:-4}" -I{} "$0" --plant {} > /dev/null 2>&1 || true
    for spec in "${PLANTS[@]}"; do
      name=$(field "$spec" 1)
      case $(verdict "$OUT/plant-$name/kani.log") in
        FAILED*) echo "caught   $name" ;;
        TIMEOUT*) echo "TIMEOUT  $name" ;;
        *) echo "MISSED   $name" ;;
      esac
    done | tee "$OUT/plants.txt"
    ! grep -q -E 'MISSED|TIMEOUT' "$OUT/plants.txt"
    exit $? ;;
esac

selected=$(list_harnesses | while read -r name unwind; do
  if [ ${#patterns[@]} -eq 0 ]; then echo "$name $unwind"; continue; fi
  for pattern in "${patterns[@]}"; do
    case "$name" in *"$pattern"*) echo "$name $unwind"; break ;; esac
  done
done)
[ -n "$selected" ] || { echo "run.sh: no proof matches" >&2; exit 2; }
# Build once, then run each proof on its own with its own log.
run_kani "$ROOT" -Z unstable-options --only-codegen > "$OUT/build.log" 2>&1 || {
  tail -n 30 "$OUT/build.log"; exit 1; }
export -f run_kani
export OUT ROOT KANI_TIMEOUT
echo "$selected" | xargs -P "${KANI_JOBS:-4}" -L1 bash -c \
  'run_kani "$ROOT" --harness "$0" --exact > "$OUT/${0//::/-}.log" 2>&1 || true'
{
  printf '%-52s %-8s %-9s %s\n' proof result time unwind
  echo "$selected" | while read -r name unwind; do
    printf '%-52s %-8s %-9s %s\n' "$name" $(verdict "$OUT/${name//::/-}.log") "$unwind"
  done
} | tee "$OUT/summary.txt"
! grep -q -E ' (FAILED|TIMEOUT|ERROR) ' "$OUT/summary.txt"
