"""Fails when a change alters vector bytes without changing a label, P or the version.

    python3 host/check_vector_change.py BASE [HEAD]

BASE and HEAD are git revisions; HEAD defaults to the working tree. A vector change is a
changed or removed file under vectors/ other than kat.json, or a kat.json case or signature
entry whose bytes changed or that was removed. Added cases, added entries and new fields are
not vector changes. A vector change is allowed when the parameter block or the key label in
kat.json changed, the crate version in Cargo.toml changed, or the first version heading of
CHANGELOG.md changed.
"""
import json
import re
import subprocess
import sys
import tomllib
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
CASE_BYTES = ("valid", "public_key", "message", "signature")
SIGNATURE_BYTES = ("public_key", "message", "signature_sha256")


def vector_changes(base, head):
    """Names of the vector changes from `base` to `head`, each {path: bytes} of vectors/."""
    changes = [f"vectors/{name}" for name, data in sorted(base.items())
               if name != "kat.json" and head.get(name) != data]
    if "kat.json" in base:
        old = json.loads(base["kat.json"])
        new = json.loads(head.get("kat.json", b"{}"))
        for section, keys in (("cases", CASE_BYTES), ("signatures", SIGNATURE_BYTES)):
            current = {entry["name"]: entry for entry in new.get(section, [])}
            for entry in old.get(section, []):
                now = current.get(entry["name"])
                if now is None or any(now.get(key) != entry.get(key) for key in keys):
                    changes.append(f"vectors/kat.json {section} {entry['name']}")
    return changes


def first_version_heading(changelog):
    match = re.search(r"^## (.+)$", changelog, re.MULTILINE)
    return match.group(1) if match else None


def identity(files):
    """What a vector change must change: P, the key label, the crate version or the first
    CHANGELOG heading."""
    kat = json.loads(files.get("vectors/kat.json", b"{}"))
    cargo = tomllib.loads(files.get("Cargo.toml", b"").decode())
    return {
        "parameter_block": kat.get("parameter_block"),
        "key_label": kat.get("key_label"),
        "crate_version": cargo.get("package", {}).get("version"),
        "changelog": first_version_heading(files.get("CHANGELOG.md", b"").decode()),
    }


def check(base, head):
    """None when the change is allowed, else the reason it is not. Each argument maps paths
    relative to the repository root to bytes."""
    vectors = lambda files: {path[len("vectors/"):]: data for path, data in files.items()
                             if path.startswith("vectors/")}
    changes = vector_changes(vectors(base), vectors(head))
    if not changes:
        return None
    before, after = identity(base), identity(head)
    if any(before[key] != after[key] for key in before):
        return None
    return ("vector bytes changed without a new label, parameter block, crate version or "
            "CHANGELOG version: " + ", ".join(changes))


def files_at(revision):
    """{path: bytes} for vectors/, Cargo.toml and CHANGELOG.md at a revision, or on disk."""
    if revision is None:
        paths = [p for p in (ROOT / "vectors").iterdir()] + [ROOT / "Cargo.toml",
                                                             ROOT / "CHANGELOG.md"]
        return {str(p.relative_to(ROOT)): p.read_bytes() for p in paths if p.is_file()}
    names = subprocess.run(["git", "-C", ROOT, "ls-tree", "--name-only", revision, "vectors/"],
                           check=True, capture_output=True, text=True).stdout.split()
    out = {}
    for path in names + ["Cargo.toml", "CHANGELOG.md"]:
        shown = subprocess.run(["git", "-C", ROOT, "show", f"{revision}:{path}"],
                               capture_output=True)
        if shown.returncode == 0:
            out[path] = shown.stdout
    return out


def main():
    if len(sys.argv) not in (2, 3):
        sys.exit(__doc__)
    reason = check(files_at(sys.argv[1]), files_at(sys.argv[2] if len(sys.argv) == 3 else None))
    if reason:
        sys.exit(reason)
    print("vector check passed")


if __name__ == "__main__":
    main()
