"""Reads the JSON files under vectors/ in every layout they have had.

Format version 1 is the layout of positive.json, negative.json and hash_roles.json. Each file
opens with a header that names the scheme, the format version, the key label, the parameter
block and its BLAKE2b-512, the crate version and the ZIP text the generator follows (`source`),
in that order and before any list of cases or entries. A case gives K as `secret`, 40 bytes. A
case without `message` stores a long message as `message_length` and `message_sha256`: byte i
of the message is i mod 251.

Historical kat.json files have no format_version, and the reader calls its layout version 0. Before bonsai#49 its
cases gave K as two 20-byte fields, `sk_seed` for the first half and `sk_prf` for the second;
from bonsai#49 on they give `secret`. The reader maps every layout to the same K (decision D-13:
version the field names and test the reader migration).

The reader uses the Python standard library only.
"""
import hashlib
import json

FORMAT_VERSION = 1
HEADER = ("scheme", "format_version", "key_label", "parameter_block", "parameter_block_blake2b",
          "crate_version", "source")
LISTS = ("cases", "entries", "signatures", "functions")
PATTERN_MODULUS = 251


class FormatError(ValueError):
    """The file is not in a layout this reader knows."""


def pattern(length):
    """A long message: byte i is i mod 251."""
    block = bytes(range(PATTERN_MODULUS))
    return (block * (length // PATTERN_MODULUS + 1))[:length]


def header_problems(document):
    """What the file's header lacks, as messages: missing fields, fields out of order, and
    header fields that come after a list of cases or entries. Empty for a complete header."""
    keys = list(document)
    problems = [f"no {field}" for field in HEADER if field not in document]
    present = [key for key in keys if key in HEADER]
    if present != [field for field in HEADER if field in document]:
        problems.append("header fields out of order")
    lists = [keys.index(name) for name in LISTS if name in document]
    if lists and any(keys.index(field) > min(lists) for field in present):
        problems.append("a header field follows a list")
    if "format_version" in document and not isinstance(document["format_version"], int):
        problems.append("format_version is not an integer")
    return problems


def format_version(document):
    """The file's format version: 0 for a kat.json layout without the field."""
    version = document.get("format_version", 0)
    if not isinstance(version, int) or isinstance(version, bool) or not 0 <= version <= FORMAT_VERSION:
        raise FormatError(f"format_version {version!r} is not one this reader knows")
    return version


def secret(case, version):
    """K of a case as 40 bytes, or None when the case names no key inputs."""
    if "sk_seed" in case or "sk_prf" in case:
        if version != 0:
            raise FormatError(f"{case.get('name')}: sk_seed and sk_prf belong to version 0 only")
        halves = bytes.fromhex(case["sk_seed"]), bytes.fromhex(case["sk_prf"])
        if any(len(half) != 20 for half in halves):
            raise FormatError(f"{case.get('name')}: sk_seed and sk_prf are 20 bytes each")
        return halves[0] + halves[1]
    if "secret" in case:
        value = bytes.fromhex(case["secret"])
        if len(value) != 40:
            raise FormatError(f"{case.get('name')}: secret is 40 bytes")
        return value
    return None


def message(case):
    """The message of a case, rebuilt from its pattern when the file stores only its hash."""
    if "message" in case:
        return bytes.fromhex(case["message"])
    if "message_length" not in case or "message_sha256" not in case:
        raise FormatError(f"{case.get('name')}: no message")
    data = pattern(case["message_length"])
    if hashlib.sha256(data).hexdigest() != case["message_sha256"]:
        raise FormatError(f"{case.get('name')}: message_sha256 does not match the pattern")
    return data


def normalized(case, version):
    """A case with byte fields decoded and K in one field, whatever the layout."""
    for field in ("name", "valid", "public_key", "signature"):
        if field not in case:
            raise FormatError(f"{case.get('name')}: no {field}")
    out = dict(case)
    for field in ("sk_seed", "sk_prf", "message_length", "message_sha256"):
        out.pop(field, None)
    out["secret"] = secret(case, version)
    out["message"] = message(case)
    for field in ("public_key", "signature", "pk_seed"):
        if field in case:
            out[field] = bytes.fromhex(case[field])
    return out


def read(data):
    """A vector file's contents as {"format_version", "header", "document", "cases", "entries"}.
    Raises FormatError when a version 1 file lacks a header field or the file uses a field
    name its version does not have."""
    document = json.loads(data)
    if not isinstance(document, dict):
        raise FormatError("a vector file is a JSON object")
    version = format_version(document)
    if version >= 1:
        problems = header_problems(document)
        if problems:
            raise FormatError("; ".join(problems))
    header = {key: value for key, value in document.items() if key not in LISTS}
    return {
        "format_version": version,
        "header": header,
        "document": document,
        "cases": [normalized(case, version) for case in document.get("cases", [])],
        "entries": document.get("entries", []),
    }
