"""Checks the signature ZIP's text against the vector files.

    python3 host/check_signature_zip.py ZIP_FILE

ZIP_FILE is zips/draft-valargroup-post-quantum-transparent-signature.md of valargroup/zips at
PINNED_COMMIT. The checker reads no other text: the file's SHA-256 must be PINNED_SHA256. CI
fetches it from
https://raw.githubusercontent.com/valargroup/zips/PINNED_COMMIT/zips/draft-valargroup-post-quantum-transparent-signature.md

vector-testing-15: P encoded from the ZIP's parameter-block table, every integer as be32 and
every label as be32 of its length and its bytes, must have the length the ZIP states and hash
with BLAKE2b-512 to the ZIP's paramHash. It must also equal parameter_block, and its hash
parameter_block_blake2b, in kat.json of this checkout and of the Bonsai commit the ZIP cites.

vector-testing-14: the ZIP's "Reference implementation" section must name the Bonsai release
tag and commit, and give the SHA-256 of each file under vectors/ at that commit as a line
"<sha256>  vectors/<name>". The files at that commit must have those hashes. The cited commit
must be in the local git history. The section may name the commit through its Bonsai-code
reference.

Prints every problem and exits 1 when there is one.
"""
import hashlib
import json
import re
import struct
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PINNED_COMMIT = "ccab55b98425eb34f8cbd4b19be266400642209d"
PINNED_SHA256 = "1866e5ace21af24fe710f632dd5109fedf04b701548b941f4b53c34f64a9d10a"
ZIP_PATH = "zips/draft-valargroup-post-quantum-transparent-signature.md"
TAG = re.compile(r"zpq-blake2-160-v\d+\.\d+\.\d+[0-9A-Za-z.-]*")


class ZipTextError(ValueError):
    """The ZIP text is not in the form the checker reads."""


def section(text, heading):
    """The body of a top-level section, up to the next top-level heading."""
    match = re.search(rf"^# {re.escape(heading)}\n(.*?)(?=^# |\Z)", text, re.MULTILINE | re.DOTALL)
    if not match:
        raise ZipTextError(f'no "# {heading}" section')
    return match.group(1)


def table_rows(text, header):
    """The cells of each row of the Markdown table whose header row starts with `header`."""
    lines = text.splitlines()
    for at, line in enumerate(lines):
        if line.startswith(header):
            rows = []
            for row in lines[at + 2:]:
                if not row.startswith("|"):
                    break
                rows.append([cell.strip() for cell in row.strip().strip("|").split("|")])
            return rows
    raise ZipTextError(f"no table starting {header!r}")


def labels(text):
    """The ZIP's label table: {name: bytes}, each checked against its Length column."""
    out = {}
    for name, value, length in table_rows(text, "| Label | Value | Length |"):
        name = re.fullmatch(r"\$\\mathsf\{(\w+)\}\$", name).group(1)
        data = re.fullmatch(r"`([^`]*)`", value).group(1).encode()
        if len(data) != int(length):
            raise ZipTextError(f"label {name} is {len(data)} bytes, not {length}")
        out[name] = data
    return out


def parameter_block(text):
    """P encoded from the ZIP's offset table: integers as be32, labels and names as be32 of
    their length and their bytes. Each row's offset and size must match the encoding."""
    names = labels(text)
    block = b""
    for offset, size, field, value in table_rows(text, "| Offset | Bytes | Field | Value |"):
        if re.fullmatch(r"\d+", value):
            encoded = struct.pack(">I", int(value))
        else:
            label = re.fullmatch(r"\$\\mathsf\{(\w+)\}\$", value)
            literal = re.fullmatch(r"`([^`]*)`", value)
            if label:
                data = names[label.group(1)]
            elif literal:
                data = literal.group(1).encode()
            else:
                raise ZipTextError(f"cannot encode the value of {field!r}: {value}")
            encoded = struct.pack(">I", len(data)) + data
        if int(offset.replace(",", "")) != len(block):
            raise ZipTextError(f"{field!r} is at offset {offset}, but the fields before end at "
                               f"{len(block)}")
        if int(size) != len(encoded):
            raise ZipTextError(f"{field!r} is {size} bytes in the table but encodes to "
                               f"{len(encoded)}")
        block += encoded
    return block


def stated_length(text):
    """The length of P that the ZIP states: P : B^Y[length]."""
    match = re.search(r"\$P : \\mathbb\{B\}\^\{\\mathbb\{Y\}\[(\d+)\]\}\$", text)
    if not match:
        raise ZipTextError("the ZIP states no length of P")
    return int(match.group(1))


def param_hash(text):
    """The paramHash constant the ZIP gives."""
    match = re.search(r"is the constant\s*`([0-9a-f]{128})`", text)
    if not match:
        raise ZipTextError("no paramHash constant")
    return match.group(1)


def cited_commit(text):
    """The Bonsai commit the ZIP's Bonsai-code reference links."""
    match = re.search(r"^\[\^Bonsai-code\]:.*?github\.com/valargroup/bonsai/tree/([0-9a-f]{40})",
                      text, re.MULTILINE)
    if not match:
        raise ZipTextError("no Bonsai commit in the Bonsai-code reference")
    return match.group(1)


def git(*arguments):
    result = subprocess.run(["git", "-C", ROOT, *arguments], capture_output=True)
    return result.stdout if result.returncode == 0 else None


def files_at(commit):
    """{name: bytes} of vectors/ at a commit, or None when the commit is not in the history."""
    listing = git("ls-tree", "--name-only", f"{commit}:vectors")
    if listing is None:
        return None
    return {name: git("show", f"{commit}:vectors/{name}") for name in listing.decode().split()}


def parameter_problems(text, kat_files):
    """vector-testing-15. `kat_files` maps a description to the bytes of a kat.json."""
    block = parameter_block(text)
    digest = hashlib.blake2b(block).hexdigest()
    problems = []
    if len(block) != stated_length(text):
        problems.append(f"the ZIP's table encodes {len(block)} bytes of P, but its text says "
                        f"{stated_length(text)}")
    if digest != param_hash(text):
        problems.append("BLAKE2b-512 of the ZIP's P is not the ZIP's paramHash")
    for where, data in kat_files.items():
        kat = json.loads(data)
        theirs = bytes.fromhex(kat["parameter_block"])
        if theirs != block:
            problems.append(f"the ZIP's P is {len(block)} bytes and {where} gives "
                            f"{len(theirs)}: they differ from byte "
                            f"{next((i for i, (a, b) in enumerate(zip(block, theirs)) if a != b), min(len(block), len(theirs)))}")
        if kat.get("parameter_block_blake2b") != digest:
            problems.append(f"BLAKE2b-512 of the ZIP's P is not parameter_block_blake2b of "
                            f"{where}")
    return problems


def citation_problems(text, files):
    """vector-testing-14. `files` is {name: bytes} of vectors/ at the cited commit."""
    body = section(text, "Reference implementation")
    commit = cited_commit(text)
    problems = []
    if not TAG.search(body):
        problems.append('"Reference implementation" names no zpq-blake2-160 release tag')
    if commit[:7] not in body and "[^Bonsai-code]" not in body:
        problems.append('"Reference implementation" names no commit')
    hashes = dict((name, digest) for digest, name in
                  re.findall(r"`?([0-9a-f]{64})\s+vectors/([\w.-]+)`?", body))
    if files is None:
        return problems + [f"the cited commit {commit} is not in the local git history"]
    missing = [name for name in sorted(files) if name not in hashes]
    if missing:
        problems.append(f"the ZIP gives no SHA-256 of {len(missing)} of the {len(files)} files "
                        f"under vectors/ at {commit[:7]}: " + ", ".join(missing))
    for name in sorted(set(files) & set(hashes)):
        if hashlib.sha256(files[name]).hexdigest() != hashes[name]:
            problems.append(f"vectors/{name} at {commit[:7]} does not have the SHA-256 the ZIP "
                            "gives")
    for name in sorted(set(hashes) - set(files)):
        problems.append(f"the ZIP gives a SHA-256 of vectors/{name}, which {commit[:7]} lacks")
    return problems


def check(data):
    """Every problem with the ZIP text `data`, by row."""
    if hashlib.sha256(data).hexdigest() != PINNED_SHA256:
        return {"pin": [f"the ZIP text is not {ZIP_PATH} at {PINNED_COMMIT}"]}
    text = data.decode()
    commit = cited_commit(text)
    cited = files_at(commit)
    kat_files = {"kat.json of this checkout": (ROOT / "vectors" / "kat.json").read_bytes()}
    if cited is not None and "kat.json" in cited:
        kat_files[f"kat.json at {commit[:7]}"] = cited["kat.json"]
    return {"vector-testing-15": parameter_problems(text, kat_files),
            "vector-testing-14": citation_problems(text, cited)}


def main():
    if len(sys.argv) != 2:
        sys.exit(__doc__)
    results = check(Path(sys.argv[1]).read_bytes())
    for row, problems in results.items():
        for problem in problems:
            print(f"{row}: {problem}", file=sys.stderr)
        if not problems:
            print(f"{row}: passed")
    return 1 if any(results.values()) else 0


if __name__ == "__main__":
    sys.exit(main())
