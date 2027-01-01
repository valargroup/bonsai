#!/usr/bin/env bash
# Regenerates the standard Bonsai model from src/common/ with sign (default) or simd.
# The roots below include verification, key generation, the public accessor and signing.
# With --simd the only root is the verifier, including its scalar fallback.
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
# axiom. TypesExternal.lean and FunsExternal.lean in each model directory define these by
# hand. The templates go to target/aeneas (target/aeneas/simd with --simd), which git
# ignores, for a reviewer who compares the hand-written definitions with the declarations they
# replace.
set -euo pipefail

AENEAS_RELEASE="nightly-2026.12.08-0a8562f"
CHARON_VERSION="0.1.338"
RUST_TOOLCHAIN="nightly-2026-11-25"
GENERATED=(Types.lean Funs.lean)
TEMPLATES=(TypesExternal_Template.lean FunsExternal_Template.lean)
# The roots of the translation. Charon translates them and the functions they call.
#   verify::verify  the verifier.
#   sign::_::sign   SigningKey::sign, the signer. `_` stands for the impl block of SigningKey,
#                   which a Charon pattern cannot name. It passes sign_choosing a closure that
#                   calls honest_counter rather than the function itself: Aeneas does not
#                   translate a function passed as a value ("Arrow types are not supported yet").
#   sign::_::build  SigningKey::build, key generation. SigningKey::from_seed is not a root for
#                   the same reason: it passes `default_workers` and `Stopwatch::off` as values.
#                   Its body is one call, `Self::build(mode, secret, pk_seed, default_workers,
#                   Stopwatch::off).0`.
#   sign::_::public_key  Read the public bytes through the Rust accessor.
#   params::PUBLISHED_PARAMETER_BLOCK  The Rust literal checked by the const assertion in
#                   src/common/layout.rs and by parameter_block_spec in Refinement/KeyGen.lean.
START_FROM=(
  'zpq_blake2_160::params::PUBLISHED_PARAMETER_BLOCK'
  'zpq_blake2_160::sign::_::public_key'
  'zpq_blake2_160::verify::verify'
  'zpq_blake2_160::sign::_::sign'
  'zpq_blake2_160::sign::_::build'
)
# The items left without bodies, which fv/Extracted/TypesExternal.lean and
# fv/Extracted/FunsExternal.lean define by hand: the code that calls the blake2 crate, and three
# items of key generation.
#   blake2_core            src/blake2_core.rs: the types Blake2s and Blake2b, the derived `clone`
#                          of Blake2b, and their methods (`personalized`, `compress`,
#                          `finalize_into`; `new`, `compress`, `update`, `finalize_into`), which
#                          call the core API of the blake2 crate. Hashes, PersonalizedBlake2b512,
#                          DigitSearch and the KeyedBlake2b of the signer (src/common/backend.rs) build
#                          their blocks in Rust and hash them with these methods.
#   core::mem::drop        the call `drop(input)` of SigningKey::build, which runs the Drop impl
#                          of SecretInput. Only normal return is modeled. The output buffer
#                          is ignored. Translated, its body is a drop of a generic value,
#                          which Aeneas fails on ("Internal error" in PrePasses.ml).
#   sign::{impl Drop for _}
#                          the Drop impls of SecretInput and SigningKey, which call `zeroize`
#                          (see EXCLUDE). No translated function calls them.
#   layout::PARAMETER_BLOCK
#                          a constant that Rust computes at compile time with loops over the
#                          labels, which Aeneas does not translate ("Unimplemented" in
#                          InterpStatements.ml on `PARAMETER_LABELS[label].len()`).
OPAQUE=(
  'zpq_blake2_160::blake2_core'
  'core::mem::drop'
  'zpq_blake2_160::sign::{impl core::ops::drop::Drop for _}'
  'zpq_blake2_160::layout::PARAMETER_BLOCK'
)
# The functions and the type of other crates that are translated with their bodies. Charon leaves
# the items of other crates without bodies unless a pattern includes them. Each item below has
# a body that Aeneas translates, so the model has the Rust code itself and
# fv/Extracted/FunsExternal.lean does not define it by hand:
#   zeroize::Zeroizing                the wrapper type, a struct with one field
#   zeroize::_::{new,deref,deref_mut} Zeroizing::new and its Deref and DerefMut impls
#   core::bool::_::then_some          bool::then_some
#   core::option::_::as_ref           Option::as_ref
#   core::option::_::branch           `?` on an Option: `Try::branch`
#   core::ops::range::_::{bound,start_bound,end_bound}
#                                     the bounds of RangeTo, which split_off_mut takes
#   core::ops::bit::_::bitand         `&u32 & u32`
# The other items of `core` and `alloc` that the model names stay without bodies. With a pattern
# for it, Aeneas fails on each of `Iterator::find_map`, `split_off_mut`, `as_flattened`,
# `Vec::as_slice`, `Vec::as_mut_slice`, `Result::ok` and `u8: TryFrom<usize>`, it translates
# `u32::count_ones` to a call of the intrinsic `ctpop` and `Option: FromResidual` to a call of the
# intrinsic `assume`, which have no body.
INCLUDE=(
  'zeroize::Zeroizing'
  'zeroize::_::new'
  'zeroize::_::deref'
  'zeroize::_::deref_mut'
  'core::bool::_::then_some'
  'core::option::_::as_ref'
  'core::option::_::branch'
  'core::ops::range::_::bound'
  'core::ops::range::_::start_bound'
  'core::ops::range::_::end_bound'
  'core::ops::bit::_::bitand'
)
# The items left out of the translation:
#   {impl zeroize::Zeroize for _}  the impls of the trait `Zeroize`: for `Z: DefaultIsZeroes`, for
#                                  `[Z; N]` and for `Vec<Z>`. No translated function calls
#                                  `zeroize`: the model has no implicit drops, so the wipes of
#                                  `Zeroizing` and of the `Drop` impls are not in it. The one
#                                  explicit drop, `drop(input)` of SigningKey::build, is defined
#                                  by hand (see OPAQUE). `Zeroizing::new`, `deref` and
#                                  `deref_mut` take the impls only through the bound
#                                  `Z: Zeroize`, which --remove-unused-clauses drops (see
#                                  CHARON_FLAGS).
EXCLUDE=(
  'zeroize::{impl zeroize::Zeroize for _}'
)
# --remove-unused-clauses drops the trait bounds that no translated body uses. Here these are the
# bounds `Z: Zeroize` of `Zeroizing`'s methods, and without them no translated item names the
# impls of EXCLUDE.
CHARON_FLAGS=(--remove-unused-clauses)
# The crate with the signer, without the standard library and without the `trace` feature: the
# signer fills the leaves of a tree on one thread, and its stopwatch is `trace::NoClock`, a unit
# struct whose laps are the unit struct `trace::Nanos`, so the model measures no time.
CARGO_ARGS=(--no-default-features --features sign --lib)
model=Extracted
regen=extract.sh
check=0
for arg in "$@"; do
  case "$arg" in
    --check) check=1 ;;
    --simd) model=Refinement/Extracted/Simd ;;
    *) echo "usage: AENEAS_BIN=<dir> $0 [--simd] [--check]" >&2; exit 2 ;;
  esac
done

here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
repo="$(cd "$here/../.." && pwd)"
dest="$repo/fv/$model"
templates="$repo/target/aeneas"

# -filter-trait-methods drops the methods of a trait impl that the trait's model in the Aeneas
# Lean library has no field for (`zip`, `fold`, `sum` and `find_map` of `Iterator`). The model
# calls these methods directly, not through the impl.
AENEAS_ARGS=(-backend lean -split-files -use-lean-modules false -subdir "$model"
  -filter-trait-methods -no-progress-bar -abort-on-error)

if [ "$model" = Refinement/Extracted/Simd ]; then
  regen="extract.sh --simd"
  START_FROM=('zpq_blake2_160::verify::verify')
  # Trust CPU detection and the multi-lane BLAKE2s kernel. Keep the callers,
  # including write_input and all verifier loops, in the translation.
  OPAQUE=('zpq_blake2_160::blake2_core' 'zpq_blake2_160::lanes')
  CARGO_ARGS=(--no-default-features --features simd --lib)
  AENEAS_ARGS+=(-namespace zpq_blake2_160.Simd)
  templates+=/simd
fi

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
charon_args=(cargo --preset=aeneas --sysroot default "${CHARON_FLAGS[@]}")
for root in "${START_FROM[@]}"; do
  charon_args+=(--start-from "$root")
done
for item in "${OPAQUE[@]}"; do
  charon_args+=(--opaque "$item")
done
for item in "${INCLUDE[@]}"; do
  charon_args+=(--include "$item")
done
for item in "${EXCLUDE[@]}"; do
  charon_args+=(--exclude "$item")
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

if [ "$model" = Refinement/Extracted/Simd ]; then
  python3 -I "$here/share_simd.py" "$work/out/$model/Types.lean" "$work/out/$model/Funs.lean"
  # Give lanes.available a single arbitrary, stable result (Rust uses OnceLock).
  # Lean threads this parameter only through functions that depend on it.
  # Qualify Prefix::absorb where the local named lanes shadows the module.
  sed -e '/^namespace zpq_blake2_160\.Simd$/a set_option linter.concreteInstances false\nvariable [Dispatch]' \
    -e 's/lanes\.Prefix\.absorb/zpq_blake2_160.Simd.&/g' \
    "$work/out/$model/Funs.lean" >"$work/qualified.lean"
else
  # In SigningKey::build the argument named mode shadows the Rust module of the same
  # name. Qualify the equality function and the Custody constructor so Lean resolves
  # them as module names instead of field projections on the argument.
  sed '/^def sign\.SigningKey\.build$/,/^$/s/mode\.KeyMode\./zpq_blake2_160.&/g' \
    "$work/out/$model/Funs.lean" >"$work/qualified.lean"
fi
mv "$work/qualified.lean" "$work/out/$model/Funs.lean"

header="-- Generated by fv/scripts/extract.sh from src/ with Aeneas $AENEAS_RELEASE (Charon $CHARON_VERSION):
--   charon cargo --preset=aeneas --sysroot default ${CHARON_FLAGS[*]} \\
$(printf -- "--     --start-from '%s' \\\\\n" "${START_FROM[@]}")
$(printf -- "--     --opaque '%s' \\\\\n" "${OPAQUE[@]}")
$(printf -- "--     --include '%s' \\\\\n" "${INCLUDE[@]}")
$(printf -- "--     --exclude '%s' \\\\\n" "${EXCLUDE[@]}")
--     --dest-file bonsai.llbc \\
--     -- ${CARGO_ARGS[*]}
--   aeneas ${AENEAS_ARGS[*]} -dest . bonsai.llbc
-- Do not edit; rerun $regen."

mkdir -p "$work/final"
for file in "${GENERATED[@]}" "${TEMPLATES[@]}"; do
  [ -f "$work/out/$model/$file" ] || fail "aeneas did not write $model/$file"
  { printf '%s\n' "$header"; cat "$work/out/$model/$file"; } >"$work/final/$file"
  if grep -qw sorry "$work/final/$file"; then
    fail "aeneas wrote a sorry in $model/$file"
  fi
done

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
  [ "$stale" = 0 ] || fail "fv/$model/ is out of date with src/; rerun fv/scripts/$regen"
  echo "fv/$model/ matches src/; wrote ${TEMPLATES[*]} to ${templates#"$repo/"}"
else
  mkdir -p "$dest"
  for file in "${GENERATED[@]}"; do
    cp "$work/final/$file" "$dest/$file"
  done
  echo "wrote ${GENERATED[*]} to fv/$model/ and ${TEMPLATES[*]} to ${templates#"$repo/"}"
fi
