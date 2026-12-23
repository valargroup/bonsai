"""Verify a canonical test signature and produce the private wire order for Hinoki."""

import argparse
from dataclasses import dataclass
from hashlib import blake2s, blake2b
from pathlib import Path
import struct

FIXTURE_DIGEST = bytes([0x5A]) * 32
N = 18


def check(condition, message):
    if not condition:
        raise ValueError(message)


@dataclass(frozen=True)
class Forest:
    trees: int
    levels: int
    leaf_bits: int
    children: int
    signature_bytes: int
    blake2s_lists: bool = False


WOTS_CHAINS = 144
DIGIT_SUM = 91
SIGNATURE_BYTES = 9_134
HEADER = 2 * N + 32
W375 = Forest(trees=18, levels=10, leaf_bits=10, children=2, signature_bytes=SIGNATURE_BYTES)


def address(layer, tree, kind, leaf=0, height=0, index=0):
    return struct.pack(">BQBIII", layer, tree, kind, leaf, height, index)


def permutation(digits, target):
    order = list(range(WOTS_CHAINS))
    shifts = []
    skipped = 0
    for digit in digits:
        shifts.append(skipped if digit == 0 else 0)
        skipped += digit
    assert skipped == target < 128
    for bit in range(7):
        distance = 1 << bit
        for src in range(distance, len(order)):
            if shifts[order[src]] & distance:
                dst = src - distance
                order[dst], order[src] = order[src], order[dst]
    assert order[: WOTS_CHAINS - target] == [
        i for i, digit in enumerate(digits) if not digit
    ]
    return order


def verify_and_pack(record, *, expect_pruned=None, address=address, forest=W375):
    """Reconstruct the root, then return the same record with only chain order changed."""
    check(len(record) == HEADER + forest.signature_bytes, "Incorrect record size")
    digest = record[2 * N : HEADER]
    check(digest == FIXTURE_DIGEST, "Wrong transaction digest")
    packed = verify_signature(
        record[:2 * N], digest, b"ZcashT", record[HEADER:],
        expect_pruned=expect_pruned, pack=True, address=address, forest=forest,
    )
    return record[:HEADER] + packed


def verify_signature(
    public_key, message, context, signature, *, expect_pruned=None, pack=False,
    address=address, forest=W375,
):
    """Raise ValueError on invalid input. Only the Hinoki adapter needs chain packing."""
    check(len(public_key) == 2 * N, "Incorrect public key size")
    check(len(signature) == forest.signature_bytes, "Incorrect signature size")
    check(len(context) <= 255, "Context is too long")
    seed, root = public_key[:N], public_key[N:]
    packed = bytearray(signature) if pack else None
    cursor = 0

    def take(length=N):
        nonlocal cursor
        start = cursor
        cursor += length
        return signature[start:cursor]

    def node(addr, payload):
        return blake2s(seed.ljust(64, b"\0") + addr + payload).digest()[:N]

    def public_key_list(addr, payload):
        if forest.blake2s_lists:
            return node(addr, payload)
        return blake2b(seed.ljust(128, b"\0") + addr + payload).digest()[:N]

    def climb(layer, tree, kind, leaf, slot, value, height):
        for level in range(1, height + 1):
            sibling = take()
            pair = sibling + value if slot & 1 else value + sibling
            slot >>= 1
            value = node(address(layer, tree, kind, leaf, level, slot), pair)
        return value

    randomizer = take()
    framed = bytes([0, len(context)]) + context + message
    inner = blake2b(randomizer + public_key + framed, person=b"ZPQMSGv1").digest()
    outer = blake2b(randomizer + seed + inner, person=b"ZPQDGSv1").digest()
    # The position and six forced zeros follow the forest selections.
    used = forest.trees * forest.leaf_bits + 20 + 6
    prefix = int.from_bytes(outer, "big") >> (512 - used)
    check(prefix & 63 == 0, "Invalid forced bits")
    tree, leaf = divmod((prefix >> 6) & ((1 << 20) - 1), 512)
    # This is a fixture coverage check. Neither signer mode is a verifier input.
    if expect_pruned is not None:
        in_subset = tree < 1024 and leaf < 128
        check(
            in_subset == expect_pruned,
            "Test position does not exercise the expected subset",
        )
    roots = bytearray()
    for i in range(forest.trees):
        offset = used - forest.leaf_bits * (i + 1)
        place = (prefix >> offset) & ((1 << forest.leaf_bits) - 1)
        if forest.children == 2:
            slot = (i << forest.levels) + place
            start = node(address(0, tree, 3, leaf, 0, slot), take())
            roots.extend(climb(0, tree, 3, leaf, slot, start, forest.levels))
            continue

        # Keep the tree number above the 12 bits needed for all 2,187 leaves.
        base = i << 12
        current = node(address(0, tree, 3, leaf, 0, base + place), take())
        for level in range(1, forest.levels + 1):
            place, child = divmod(place, 3)
            group = [take(), take()]
            group.insert(child, current)
            parent = address(0, tree, 3, leaf, level, base + place)
            current = node(parent, b"".join(group))
        roots.extend(current)
    value = public_key_list(address(0, tree, 4, leaf), roots)

    for layer, height in enumerate((9, 11)):
        preimage = seed + address(layer, tree, 0, leaf) + value + take(4)
        raw = blake2s(preimage, person=b"ZPQWOTv1").digest()[:N]
        digits = [(raw[i // 8] >> (7 - i % 8)) & 1 for i in range(WOTS_CHAINS)]
        check(sum(digits) == DIGIT_SUM, "Bad WOTS digit sum")
        first = cursor
        chains = [take() for _ in digits]
        if packed is not None:
            for slot, chain in enumerate(permutation(digits, DIGIT_SUM)):
                pos = first + slot * N
                packed[pos : pos + N] = chains[chain]
        ends = bytearray()
        for i, start in enumerate(chains):
            ends.extend(
                start if digits[i] else node(address(layer, tree, 0, leaf, i), start)
            )
        value = public_key_list(address(layer, tree, 1, leaf), ends)
        value = climb(layer, tree, 2, 0, leaf, value, height)
        leaf, tree = tree, 0
    check(
        cursor == len(signature) and value == root, "Signature does not match the root"
    )
    return packed


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("record", type=Path)
    parser.add_argument("--packed", type=Path)
    args = parser.parse_args()
    packet = verify_and_pack(args.record.read_bytes())
    if args.packed:
        with args.packed.open("xb") as out:
            out.write(packet)
    print("Verified the complete 9,134-byte W375 signature for the 2x2 fixture.")
