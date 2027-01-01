"""Reuse byte-identical scalar declarations in Aeneas's nested SIMD namespace.

Keep the SIMD Hashes type and all callers that depend on it, even if their
source text is identical. For example, verify calls the SIMD verify_sized.
Aeneas emits one doc comment per declaration, with fully qualified references
relative to the crate namespace. Only the families below are shared. If one
diverges between feature sets, stop and review the split.
"""

import re
import sys
from pathlib import Path

SHARED = (
    "zeroize", "U8", "U32", "core.option", "params", "layout", "hash.Reader",
    "hash.Position", "hash.Kind", "hash.MessageWithContext", "hash.MessageDigest",
    "hash.PersonalizedBlake2b512", "hash.truncate", "hash.bits", "hash.inner_hash",
    "hash.message_hash", "hash.message_digest", "digits.DigitSearch",
    "digits.digits.closure", "wots.digit_sum", "fors.first_leaf",
    "fors.public_key_from_signature.closure", "verify.verify_sized.closure",
)


def split_model(path):
    model, end = path.read_text().rsplit("\nend ", 1)
    header, *blocks = model.split("\n/-- ")
    return header, blocks, end


def share(path):
    _, scalar, _ = split_model(Path(__file__).resolve().parents[1] / "Extracted" / path.name)
    header, blocks, end = split_model(path)
    kept = [header]
    for block in blocks:
        body = block.split("-/", 1)[1]
        decl = re.search(r"\b(?:impl_def|def|structure|inductive)\s+([\w.]+)", body)
        if not decl:
            sys.exit(f"unrecognized Aeneas declaration in {path.name}: {body[:100]}")
        name = decl[1]
        if any(name == ns or name.startswith(ns + ".") for ns in SHARED):
            if block not in scalar:
                sys.exit(f"SIMD declaration differs from scalar extraction: {name}")
        else:
            kept.append(block)
    path.write_text("\n/-- ".join(kept) + "\nend " + end)


for file in sys.argv[1:]:
    share(Path(file))
