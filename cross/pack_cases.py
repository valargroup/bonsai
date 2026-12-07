"""Pack verifier cases for device-testing-25 and 26.

Writes OUT.bin, the cases as length-prefixed public key, message and signature (each a
big-endian u32 length and its bytes), and OUT.labels, the expected decisions as one line of
`1` and `0`. Cases come from `vectors/kat.json` (its labels) and from tab-separated signer files
of `label, public key, message, signature` (all honest, so all `1`).
"""
import argparse
import json
import struct
from pathlib import Path


def cases(kat, samples):
    if kat:
        for case in json.loads(kat.read_text())["cases"]:
            yield case["valid"], case["public_key"], case["message"], case["signature"]
    for path in samples:
        for line in path.read_text().splitlines():
            _, pk, message, signature = line.split("\t")
            yield True, pk, message, signature


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("out", type=Path, help="output prefix")
    parser.add_argument("--kat", type=Path)
    parser.add_argument("samples", nargs="*", type=Path)
    args = parser.parse_intermixed_args()
    labels = []
    with args.out.with_suffix(".bin").open("wb") as stream:
        for valid, *fields in cases(args.kat, args.samples):
            labels.append("1" if valid else "0")
            for field in fields:
                data = bytes.fromhex(field)
                stream.write(struct.pack(">I", len(data)) + data)
    args.out.with_suffix(".labels").write_text("".join(labels) + "\n")
    print(f"{args.out.name}: {len(labels)} cases, {labels.count('1')} valid")


if __name__ == "__main__":
    main()
