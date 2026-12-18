#!/usr/bin/env bash
# Regenerates the Aeneas output in fv/Extracted/ from the crate in src/: the Lean model of the
# verifier, `verify` of src/verify.rs and every function it calls.
#
#   AENEAS_BIN=/path/to/aeneas-bin fv/scripts/extract.sh           # rewrite the generated files
#   AENEAS_BIN=/path/to/aeneas-bin fv/scripts/extract.sh --check   # fail if they are out of date
#
# AENEAS_BIN is the directory of the unpacked archive aeneas-linux-x86_64.tar.gz of the Aeneas
# release AENEAS_RELEASE below: it holds `aeneas`, `charon` and `charon-driver`. Charon builds the
# crate with the Rust toolchain RUST_TOOLCHAIN below, which the bundle pins, into target/charon;
# everything else goes to a temporary directory. fv/lakefile.toml requires the Aeneas Lean library
# at the commit of the same release.
#
#   rustup toolchain install nightly-2026-11-25 --profile minimal -c rustc-dev,llvm-tools,rust-src
#
# The committed output is GENERATED. Aeneas also writes two templates, TEMPLATES, which declare
# each item it leaves opaque (OPAQUE below, and the items of other crates without a body) as an
# axiom. fv/Extracted/TypesExternal.lean and fv/Extracted/FunsExternal.lean define these items by
# hand, so the templates are not committed: both modes write them to target/aeneas, which git
# ignores, for a reviewer who compares the hand-written definitions with the declarations they
# replace.
set -euo pipefail

AENEAS_RELEASE="nightly-2026.12.08-0a8562f"
CHARON_VERSION="0.1.338"
RUST_TOOLCHAIN="nightly-2026-11-25"
GENERATED=(Types.lean Funs.lean)
TEMPLATES=(TypesExternal_Template.lean FunsExternal_Template.lean)
# The root of the translation. Charon translates it and the functions it calls.
START_FROM=(
  'zpq_blake2_160::verify::verify'
)
# The modules left without bodies, which fv/Extracted/TypesExternal.lean and
# fv/Extracted/FunsExternal.lean define by hand: the code that calls the blake2 crate.
#   blake2_core            src/blake2_core.rs: the types Blake2s and Blake2b, the derived `clone`
#                          of Blake2b, and their methods (`personalized`, `compress`,
#                          `finalize_into`; `new`, `compress`, `update`, `finalize_into`), which
#                          call the core API of the blake2 crate. Hashes, PersonalizedBlake2b512
#                          and DigitSearch build their blocks in Rust and hash them with these
#                          methods.
OPAQUE=(
  'zpq_blake2_160::blake2_core'
)
# The functions of other crates that are translated with their bodies. Charon leaves the items of
# other crates without bodies unless a pattern includes them. Each item below has a body that
# Aeneas translates, so the model has the Rust code itself and fv/Extracted/FunsExternal.lean
# does not define it by hand:
#   core::option::_::branch           `?` on an Option: `Try::branch`
# The other items of `core` that the model names stay without bodies. With a pattern for it,
# Aeneas fails on each of `as_flattened`, `Result::ok` and `u8: TryFrom<usize>`, and it
# translates `Option: FromResidual` to a call of the intrinsic `assume`, which has no body.
INCLUDE=(
  'core::option::_::branch'
)
# The crate as a verifier: no `sign` feature and no standard library.
CARGO_ARGS=(--no-default-features --lib)
# -filter-trait-methods drops the methods of a trait impl that the trait's model in the Aeneas
# Lean library has no field for (`zip`, `fold` and `sum` of `Iterator`). The model calls these
# methods directly, not through the impl.
AENEAS_ARGS=(-backend lean -split-files -use-lean-modules false -subdir Extracted
  -filter-trait-methods -no-progress-bar -abort-on-error)

usage() {
  echo "usage: AENEAS_BIN=<dir> $0 [--check]" >&2
  exit 2
}

check=0
case "${1-}" in
  "") ;;
  --check) check=1 ;;
  *) usage ;;
esac
[ $# -le 1 ] || usage

here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
repo="$(cd "$here/../.." && pwd)"
dest="$repo/fv/Extracted"

fail() {
  echo "extract.sh: $*" >&2
  exit 1
}

[ -n "${AENEAS_BIN-}" ] ||
  fail "set AENEAS_BIN to the unpacked Aeneas $AENEAS_RELEASE bundle (see the header of this script)"
for tool in aeneas charon charon-driver; do
  [ -x "$AENEAS_BIN/$tool" ] || fail "$AENEAS_BIN/$tool is missing or not executable"
done
aeneas_version="$("$AENEAS_BIN/aeneas" -version)"
[ "$aeneas_version" = "aeneas $AENEAS_RELEASE" ] ||
  fail "AENEAS_BIN holds '$aeneas_version', expected 'aeneas $AENEAS_RELEASE'"
charon_version="$("$AENEAS_BIN/charon" version)"
case "$charon_version" in
  "$CHARON_VERSION "*) ;;
  *) fail "AENEAS_BIN holds Charon '$charon_version', expected $CHARON_VERSION" ;;
esac
rustup run "$RUST_TOOLCHAIN" rustc --version >/dev/null 2>&1 ||
  fail "Rust toolchain $RUST_TOOLCHAIN is missing: rustup toolchain install $RUST_TOOLCHAIN --profile minimal -c rustc-dev,llvm-tools,rust-src"

work="$(mktemp -d)"
trap 'rm -rf "$work"' EXIT

# --sysroot default: the standard library as rustup distributes it. Without the flag Charon
# builds a sysroot with `cargo miri setup` when Miri is installed, so the output would depend
# on the machine.
charon_args=(cargo --preset=aeneas --sysroot default)
for root in "${START_FROM[@]}"; do
  charon_args+=(--start-from "$root")
done
for item in "${OPAQUE[@]}"; do
  charon_args+=(--opaque "$item")
done
for item in "${INCLUDE[@]}"; do
  charon_args+=(--include "$item")
done
charon_args+=(--dest-file "$work/bonsai.llbc" -- "${CARGO_ARGS[@]}")

(
  cd "$repo"
  PATH="$AENEAS_BIN:$PATH" CARGO_TARGET_DIR="$repo/target/charon" \
    "$AENEAS_BIN/charon" "${charon_args[@]}"
) >"$work/charon.log" 2>&1 || {
  cat "$work/charon.log" >&2
  fail "charon failed"
}
"$AENEAS_BIN/aeneas" "${AENEAS_ARGS[@]}" -dest "$work/out" "$work/bonsai.llbc" \
  >"$work/aeneas.log" 2>&1 || {
  cat "$work/aeneas.log" >&2
  fail "aeneas failed"
}
if sed 's/\x1b\[[0-9;]*m//g' "$work/aeneas.log" | grep -q '^\[Error'; then
  cat "$work/aeneas.log" >&2
  fail "aeneas reported errors"
fi

header="-- Generated by fv/scripts/extract.sh from src/ with Aeneas $AENEAS_RELEASE (Charon $CHARON_VERSION):
--   charon cargo --preset=aeneas --sysroot default \\
$(printf -- "--     --start-from '%s' \\\\\n" "${START_FROM[@]}")
$(printf -- "--     --opaque '%s' \\\\\n" "${OPAQUE[@]}")
$(printf -- "--     --include '%s' \\\\\n" "${INCLUDE[@]}")
--     --dest-file bonsai.llbc \\
--     -- ${CARGO_ARGS[*]}
--   aeneas ${AENEAS_ARGS[*]} -dest . bonsai.llbc
-- Do not edit; rerun extract.sh."

mkdir -p "$work/final"
for file in "${GENERATED[@]}" "${TEMPLATES[@]}"; do
  [ -f "$work/out/Extracted/$file" ] || fail "aeneas did not write Extracted/$file"
  { printf '%s\n' "$header"; cat "$work/out/Extracted/$file"; } >"$work/final/$file"
  if grep -qw sorry "$work/final/$file"; then
    fail "aeneas wrote a sorry in Extracted/$file"
  fi
done

templates="$repo/target/aeneas"
mkdir -p "$templates"
for file in "${TEMPLATES[@]}"; do
  cp "$work/final/$file" "$templates/$file"
done

if [ "$check" = 1 ]; then
  stale=0
  for file in "${GENERATED[@]}"; do
    if ! diff -u "$dest/$file" "$work/final/$file" >&2; then
      stale=1
    fi
  done
  [ "$stale" = 0 ] || fail "fv/Extracted/ is out of date with src/; rerun fv/scripts/extract.sh"
  echo "fv/Extracted/ matches src/; wrote ${TEMPLATES[*]} to target/aeneas/"
else
  for file in "${GENERATED[@]}"; do
    cp "$work/final/$file" "$dest/$file"
  done
  echo "wrote ${GENERATED[*]} to fv/Extracted/ and ${TEMPLATES[*]} to target/aeneas/"
fi
