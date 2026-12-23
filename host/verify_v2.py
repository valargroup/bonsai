"""Verify a Bonsai v2 signature, independently of the Rust library.

This follows docs/v2.md and shares no code with the crate or with verify.py, which checks v1.
A record on disk is a 36-byte public key, the message and a 9,890-byte signature.

Run `python3 verify_v2.py RECORD --context ZcashT` to check one record.
"""
import argparse
import sys
from hashlib import blake2b, blake2s
from pathlib import Path

NODE_BYTES = 18
PUBLIC_KEY_BYTES = 2 * NODE_BYTES
FORS_TREES = 16
FORS_LEAF_BITS = 11
FORS_LEVELS = 7
FORS_CHILDREN = 3
POSITION_BITS = 20
BOTTOM_LEAVES = 512
FORCED_ZERO_BITS = 6
TREE_HEIGHTS = (9, 11)  # Bottom tree, then top tree.
CHAINS = 144
DIGIT_SUM = 91
COUNTER_BYTES = 4
SIGNATURE_BYTES = 9_890

# What a hash computes, stored in the high half of the first address byte.
CHAIN, ONE_TIME_KEY, TREE_PARENT, FORS_NODE, FORS_ROOTS = range(5)


class InvalidSignature(ValueError):
    """The signature does not verify under the given key, message and context."""


def address(kind, layer, tree, first=0, second=0, third=0):
    """The ten-byte address: kind and layer, the tree, then a 2-, a 1- and a 4-byte field."""
    return (bytes([kind << 4 | layer]) + tree.to_bytes(2, "big") + first.to_bytes(2, "big")
            + bytes([second]) + third.to_bytes(4, "big"))


def message_digest(randomizer, public_key, message, context):
    """The 512-bit digest that selects the FORS leaves and the position."""
    framed = bytes([0, len(context)]) + context + message
    inner = blake2b(randomizer + public_key + framed, person=b"ZPQMSGv1").digest()
    return blake2b(randomizer + public_key[:NODE_BYTES] + inner, person=b"ZPQDGSv1").digest()


def read_digest(digest):
    """The leaf selected in each FORS tree, the position, and the bits that must be zero."""
    used_bits = FORS_TREES * FORS_LEAF_BITS + POSITION_BITS + FORCED_ZERO_BITS
    bits = int.from_bytes(digest, "big") >> (8 * len(digest) - used_bits)
    forced = bits & ((1 << FORCED_ZERO_BITS) - 1)
    position = (bits >> FORCED_ZERO_BITS) & ((1 << POSITION_BITS) - 1)
    selections = bits >> (FORCED_ZERO_BITS + POSITION_BITS)
    leaves = [(selections >> (FORS_LEAF_BITS * (FORS_TREES - 1 - tree))) & ((1 << FORS_LEAF_BITS) - 1)
              for tree in range(FORS_TREES)]
    return leaves, position, forced


def verify(public_key, message, context, signature):
    """Raise InvalidSignature unless `signature` signs `message` under `context`."""
    if len(public_key) != PUBLIC_KEY_BYTES or len(signature) != SIGNATURE_BYTES:
        raise InvalidSignature("wrong public key or signature size")
    if len(context) > 255:
        raise InvalidSignature("context is too long")
    seed, root = public_key[:NODE_BYTES], public_key[NODE_BYTES:]
    fields = iter(memoryview(signature))

    def take(length=NODE_BYTES):
        return bytes(next(fields) for _ in range(length))

    def tree_hash(addr, payload):
        return blake2s(seed.ljust(64, b"\0") + addr + payload).digest()[:NODE_BYTES]

    leaves, position, forced = read_digest(message_digest(take(), public_key, message, context))
    if forced:
        raise InvalidSignature("forced digest bits are not zero")
    tree, leaf = divmod(position, BOTTOM_LEAVES)

    roots = b""
    for fors_tree, place in enumerate(leaves):
        numbered = fors_tree << 12  # The tree number sits above the twelve bits of a place.
        node = tree_hash(address(FORS_NODE, 0, tree, leaf, 0, numbered + place), take())
        for level in range(1, FORS_LEVELS + 1):
            group = [take() for _ in range(FORS_CHILDREN - 1)]
            group.insert(place % FORS_CHILDREN, node)
            place //= FORS_CHILDREN
            parent = address(FORS_NODE, 0, tree, leaf, level, numbered + place)
            node = tree_hash(parent, b"".join(group))
        roots += node
    signed = tree_hash(address(FORS_ROOTS, 0, tree, leaf), roots)

    for layer, height in enumerate(TREE_HEIGHTS):
        digit_input = seed + address(CHAIN, layer, tree, leaf) + signed + take(COUNTER_BYTES)
        digit_bits = int.from_bytes(blake2s(digit_input, person=b"ZPQWOTv1").digest(), "big")
        digits = [(digit_bits >> (255 - chain)) & 1 for chain in range(CHAINS)]
        if sum(digits) != DIGIT_SUM:
            raise InvalidSignature("one-time digits do not add up")
        ends = b""
        for chain, digit in enumerate(digits):
            value = take()
            ends += value if digit else tree_hash(address(CHAIN, layer, tree, leaf, chain), value)
        node = tree_hash(address(ONE_TIME_KEY, layer, tree, leaf), ends)
        place = leaf
        for level in range(1, height + 1):
            pair = (take(), node) if place & 1 else (node, take())
            place >>= 1
            node = tree_hash(address(TREE_PARENT, layer, tree, 0, level, place), b"".join(pair))
        signed, tree, leaf = node, 0, tree
    if signed != root:
        raise InvalidSignature("signature does not lead to the public key")


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    parser.add_argument("record", type=Path, help="public key, message and signature")
    parser.add_argument("--context", default="", help="signing context, as text")
    args = parser.parse_args(argv)
    record = args.record.read_bytes()
    public_key = record[:PUBLIC_KEY_BYTES]
    message, signature = record[PUBLIC_KEY_BYTES:-SIGNATURE_BYTES], record[-SIGNATURE_BYTES:]
    try:
        verify(public_key, message, args.context.encode(), signature)
    except InvalidSignature as reason:
        print(f"invalid: {reason}", file=sys.stderr)
        return 1
    print(f"Verified a {len(signature):,}-byte Bonsai v2 signature of {len(message)} bytes.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
