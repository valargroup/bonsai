"""Checks the files under vectors/ with three verifiers, SHA256SUMS and the file headers.

    python3 host/check_vectors.py [DIRECTORY] [--crate BINARY] [--checks verdicts,sums,headers]

verdicts (vector-testing-7): the clean-room reference, host/verify.py and the crate's verify
binary each give every case of kat.json, positive.json and negative.json its recorded verdict,
and accept pk.bin with each fixture message and signature. The reference and host/verify.py
also report each recorded reason. --crate names the binary; without it the checker uses
BONSAI_VERIFY_BIN, target/debug/verify or target/release/verify, and says when it finds none.
sums (vector-testing-8): SHA256SUMS lists every other file once, and every hash matches.
headers (vector-testing-9): every JSON file opens with the format version 1 header.

Prints every problem and exits 1 when there is one. DIRECTORY defaults to vectors/.
"""
import argparse
import hashlib
import json
import os
import subprocess
import sys
import tempfile
from pathlib import Path

import reference as ref
import vector_files
import verify as host_verify

ROOT = Path(__file__).resolve().parents[1]
CASE_FILES = ("kat.json", "positive.json", "negative.json")
FIXTURES = range(130, 140)
CHECKS = ("verdicts", "sums", "headers")


def load(directory):
    """{name: bytes} of the files in a directory."""
    return {path.name: path.read_bytes() for path in Path(directory).iterdir() if path.is_file()}


def sums_problems(files):
    """vector-testing-8: what is wrong with SHA256SUMS, as messages."""
    if "SHA256SUMS" not in files:
        return ["no SHA256SUMS"]
    problems, listed = [], []
    for number, line in enumerate(files["SHA256SUMS"].decode().splitlines(), 1):
        digest, separator, name = line.partition("  ")
        if not separator or len(digest) != 64:
            problems.append(f"SHA256SUMS line {number} is not a hash, two spaces and a name")
            continue
        listed.append(name)
        if name not in files:
            problems.append(f"SHA256SUMS line {number} names {name}, which is not a file")
        elif hashlib.sha256(files[name]).hexdigest() != digest:
            problems.append(f"{name} does not match its SHA256SUMS line")
    if "SHA256SUMS" in listed:
        problems.append("SHA256SUMS lists itself")
    for name in sorted(files):
        if name != "SHA256SUMS" and listed.count(name) != 1:
            problems.append(f"SHA256SUMS lists {name} {listed.count(name)} times")
    return problems


def header_problems(files):
    """vector-testing-9: what each JSON file's header lacks, as messages."""
    return [f"{name}: {problem}" for name in sorted(files) if name.endswith(".json")
            for problem in vector_files.header_problems(json.loads(files[name]))]


def crate_verifier():
    """The crate's `verify` binary: BONSAI_VERIFY_BIN, or one that cargo built."""
    named = os.environ.get("BONSAI_VERIFY_BIN")
    candidates = [Path(named)] if named else [ROOT / "target" / profile / "verify"
                                              for profile in ("debug", "release")]
    return next((path for path in candidates if path.is_file()), None)


def crate_verify(binary):
    """A verifier that runs the crate's binary: exit code 0 accepts, 1 rejects."""
    folder = Path(tempfile.mkdtemp())
    paths = [folder / name for name in ("pk", "msg", "sig")]

    def run(public_key, message, signature):
        for path, data in zip(paths, (public_key, message, signature)):
            path.write_bytes(data)
        code = subprocess.run([binary, *paths], capture_output=True, timeout=30).returncode
        if code not in (0, 1):
            raise RuntimeError(f"{binary} exited with {code}")
        return code == 0, None

    return run


def verdict_problems(files, crate=None):
    """vector-testing-7: the cases and fixtures on which a verifier disagrees with the file."""
    problems = []
    verifiers = {"host/verify.py": host_verify.verify_detailed}
    if crate:
        verifiers["crate"] = crate_verify(crate)
    triples = []
    for name in CASE_FILES:
        if name not in files:
            problems.append(f"no {name}")
            continue
        try:
            contents = vector_files.read(files[name])
        except (vector_files.FormatError, ValueError, KeyError) as error:
            problems.append(f"{name}: {error}")
            continue
        table = ref.TABLES[contents["header"]["hash_table"]["name"]]
        for case in contents["cases"]:
            triples.append((f"{name} {case['name']}", table, case["valid"], case.get("reason"),
                            (case["public_key"], case["message"], case["signature"])))
    if "pk.bin" in files and "kat.json" in files:
        table = ref.TABLES[json.loads(files["kat.json"])["hash_table"]["name"]]
        for number in FIXTURES:
            triples.append((f"{number}.sig", table, True, "ok",
                            (files["pk.bin"], files.get(f"{number}.msg", b""),
                             files.get(f"{number}.sig", b""))))
    for where, table, valid, reason, triple in triples:
        results = {"reference": ref.verify_reason(table, *triple)}
        results.update((label, verify(*triple)) for label, verify in verifiers.items())
        for label, (accepted, said) in results.items():
            if accepted != valid:
                problems.append(f"{where}: {label} {'accepts' if accepted else 'rejects'} it")
            elif reason is not None and said is not None and said != reason:
                problems.append(f"{where}: {label} gives the reason {said}, not {reason}")
    return problems


def main():
    parser = argparse.ArgumentParser(description=__doc__,
                                     formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("directory", nargs="?", type=Path, default=ROOT / "vectors")
    parser.add_argument("--crate", type=Path, help="the crate's verify binary")
    parser.add_argument("--checks", default=",".join(CHECKS))
    args = parser.parse_args()
    files = load(args.directory)
    problems = []
    for check in args.checks.split(","):
        if check == "verdicts":
            crate = args.crate or crate_verifier()
            if crate is None:
                print("no crate verify binary: checking with two verifiers", file=sys.stderr)
            problems += verdict_problems(files, crate)
        elif check == "sums":
            problems += sums_problems(files)
        elif check == "headers":
            problems += header_problems(files)
        else:
            parser.error(f"unknown check {check}")
    for problem in problems:
        print(problem, file=sys.stderr)
    if not problems:
        print(f"{args.checks}: every check passed")
    return 1 if problems else 0


if __name__ == "__main__":
    sys.exit(main())
