"""Fails when a change alters a vector value without a new key label or parameter block, or
changes a vector file's format without a new format version.

    python3 host/check_vector_change.py BASE [HEAD]     # HEAD defaults to the working tree
    python3 host/check_vector_change.py --replay FROM   # each change to vectors/ after FROM

The rule is the signature ZIP's: a revision that changes the construction changes keyLabel or
the parameter block P (valargroup/zips ccab55b9, "Key generation"). A vector value is a field
of a case that VALUE_FIELDS names, a field of a kat.json signature entry or of a hash_roles.json
entry, or the bytes of a file under vectors/ that is not JSON. A change that alters or removes
a value is allowed only when the key_label or the parameter_block of the vector files changes
too. Added files, cases, entries and fields change no value. SHA256SUMS only lists the other
files, so the guard compares those files instead.

A file with format_version may rename or remove a field only with a larger format_version,
and its format_version never falls. Historical kat.json files have no format_version. vector_files.py maps its
layouts before and after bonsai#49 to the same values, so renaming its fields changes no value.

--replay checks each first-parent commit after FROM that touches vectors/ against its parent.
"""
import hashlib
import json
import subprocess
import sys
from pathlib import Path

import vector_files

ROOT = Path(__file__).resolve().parents[1]
VALUE_FIELDS = ("valid", "public_key", "message", "signature", "secret", "pk_seed", "mode",
                "derived_sk_seed", "derived_sk_prf")
ENTRY_FIELDS = {
    "signatures": ("public_key", "message", "signature_sha256", "secret", "pk_seed", "mode"),
    "entries": ("role", "function", "input", "key", "output"),
}
IDENTITY = ("key_label", "parameter_block")


def comparable(value):
    """Bytes as their SHA-256, so that a long message compares cheaply."""
    return hashlib.sha256(value).hexdigest() if isinstance(value, bytes) else value


def values(name, data):
    """{value name: value} of one file under vectors/."""
    if not name.endswith(".json"):
        return {name: hashlib.sha256(data).hexdigest()}
    contents = vector_files.read(data)
    out = {}
    for case in contents["cases"]:
        for field in VALUE_FIELDS:
            if case.get(field) is not None:
                out[f"{name} cases {case['name']} {field}"] = comparable(case[field])
    for section, fields in ENTRY_FIELDS.items():
        for entry in contents["document"].get(section, []):
            for field in fields:
                if field in entry:
                    out[f"{name} {section} {entry['name']} {field}"] = entry[field]
    return out


def layout(data):
    """The field names of a JSON vector file: its header, and each named case or entry."""
    document = json.loads(data)
    fields = {("header", key) for key in document if key not in vector_files.LISTS}
    for section in vector_files.LISTS:
        for entry in document.get(section, []):
            if isinstance(entry, dict) and "name" in entry:
                fields |= {(f"{section} {entry['name']}", key) for key in entry}
    return fields


def format_problems(name, old, new):
    """Why a JSON file's format change is not allowed, or an empty list."""
    before, after = json.loads(old), json.loads(new)
    version_before = vector_files.format_version(before)
    version_after = vector_files.format_version(after)
    if version_after < version_before:
        return [f"vectors/{name}: format_version fell from {version_before} to {version_after}"]
    if not version_before or version_after > version_before:
        return []
    named = {where for where, _ in layout(new)}
    lost = sorted(f"{where}: {field}" for where, field in layout(old) - layout(new)
                  if where in named)
    if lost:
        return [f"vectors/{name}: fields renamed or removed without a new format_version ("
                + ", ".join(lost[:5]) + (", ..." if len(lost) > 5 else "") + ")"]
    return []


def identity(files):
    """The key label and parameter block the vector files state, kat.json first."""
    for name in ["kat.json"] + sorted(files):
        if name.endswith(".json") and name in files:
            document = json.loads(files[name])
            if all(field in document for field in IDENTITY):
                return tuple(document[field] for field in IDENTITY)
    return None


def check(base, head):
    """Problems with the change from `base` to `head`, each {name: bytes} of vectors/; an empty
    list when the change is allowed."""
    return compare(base, head)[1]


def compare(base, head):
    """(the values the change alters or removes, the problems with the change)."""
    problems, changed = [], []
    for name in sorted(base):
        if name == "SHA256SUMS":
            continue
        if name not in head:
            changed.append(f"vectors/{name} removed")
            continue
        try:
            old, new = values(name, base[name]), values(name, head[name])
        except vector_files.FormatError as error:
            problems.append(f"vectors/{name}: {error}")
            continue
        changed += [key for key, value in old.items() if new.get(key) != value]
        if name.endswith(".json"):
            problems += format_problems(name, base[name], head[name])
    if changed and identity(base) == identity(head):
        problems.append("vector values changed without a new key label or parameter block: "
                        + ", ".join(changed[:10]) + (", ..." if len(changed) > 10 else ""))
    return changed, problems


def files_at(revision):
    """{name: bytes} of vectors/ at a git revision, or on disk for None."""
    if revision is None:
        return {path.name: path.read_bytes() for path in (ROOT / "vectors").iterdir()
                if path.is_file()}
    names = subprocess.run(["git", "-C", ROOT, "ls-tree", "--name-only", f"{revision}:vectors"],
                           capture_output=True, text=True).stdout.split()
    return {name: subprocess.run(["git", "-C", ROOT, "show", f"{revision}:vectors/{name}"],
                                 check=True, capture_output=True).stdout for name in names}


def replay(start):
    """(commit, changed values, problems) for each first-parent commit after `start` that
    touches vectors/."""
    commits = subprocess.run(["git", "-C", ROOT, "rev-list", "--first-parent", "--reverse",
                              f"{start}..HEAD", "--", "vectors/"],
                             check=True, capture_output=True, text=True).stdout.split()
    return [(commit, *compare(files_at(f"{commit}^"), files_at(commit))) for commit in commits]


def main():
    arguments = sys.argv[1:]
    if arguments[:1] == ["--replay"] and len(arguments) == 2:
        results = replay(arguments[1])
        for commit, changed, problems in results:
            verdict = "; ".join(problems) or (
                f"allowed: {len(changed)} values changed with a new key label or parameter block"
                if changed else "allowed: no value changed")
            print(commit[:10], verdict)
        return 1 if any(problems for _, _, problems in results) else 0
    if len(arguments) not in (1, 2) or arguments[0].startswith("-"):
        sys.exit(__doc__)
    problems = check(files_at(arguments[0]),
                     files_at(arguments[1] if len(arguments) == 2 else None))
    for problem in problems:
        print(problem, file=sys.stderr)
    if not problems:
        print("vector check passed")
    return 1 if problems else 0


if __name__ == "__main__":
    sys.exit(main())
