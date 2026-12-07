"""Writes the three-verifier corpus of test_corpus.py as one binary file for verifiers that
cannot run Python: per case, a big-endian u32 length and bytes for the public key, message and
signature, then one byte, 1 when the triple is valid.

    python3 host/pack_corpus.py OUT
"""
import json
import struct
import sys
from pathlib import Path

from test_corpus import VECTORS, corpus
from test_reference import table_of


def main():
    table = table_of(json.loads((VECTORS / "kat.json").read_text()))
    out = bytearray()
    for _, triple, expected in corpus(table, 0):
        for part in triple:
            out += struct.pack(">I", len(part)) + part
        out.append(1 if expected else 0)
    Path(sys.argv[1]).write_bytes(out)


if __name__ == "__main__":
    main()
