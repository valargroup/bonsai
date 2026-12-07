"""Builds the crate for another target and links one entry file against it."""
import os
import subprocess
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent


def toolchain_args():
    """`+TOOLCHAIN` when RUST_TOOLCHAIN is set, else nothing (rustup's default)."""
    name = os.environ.get("RUST_TOOLCHAIN")
    return [f"+{name}"] if name else []


def build_crate(target, work, features=(), extra_rustc=()):
    """Builds the crate's rlib for `target` without default features; returns its release dir."""
    command = ["cargo", *toolchain_args()]
    if extra_rustc:
        command += ["rustc", "--locked", "--release", "--lib", "--no-default-features",
                    "--features", ",".join(features), "--target", target, "--target-dir", str(work),
                    "--", *extra_rustc]
    else:
        command += ["build", "--locked", "--release", "--lib", "--no-default-features",
                    "--features", ",".join(features), "--target", target, "--target-dir", str(work)]
    subprocess.run(command, cwd=ROOT, check=True)
    return Path(work) / target / "release"


def link_entry(target, release, entry, output, crate_type, link_args=()):
    """Compiles `entry` (under cross/entry) against the crate in `release`."""
    subprocess.run(["rustc", *toolchain_args(), "--edition=2021", "--target", target,
                    "--crate-type", crate_type, "-C", "opt-level=3", "-C", "panic=abort",
                    *(f"-Clink-arg={arg}" for arg in link_args),
                    "--extern", f"zpq_blake2_160={release}/libzpq_blake2_160.rlib",
                    "-L", f"dependency={release}/deps",
                    str(Path(__file__).with_name("entry") / entry), "-o", str(output)], check=True)
