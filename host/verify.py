"""Second ZPQ-SHA2-160 verifier, written separately from the Rust one."""
import hashlib
import struct
from dataclasses import dataclass
from functools import partial
from typing import Callable

NODE_BYTES = 20
HEIGHTS = (16, 8, 8)  # Top first.
MESSAGE_LABEL = b"ZPQ-SHA2-160/FORS/v1"
DIGEST_LABEL = b"ZPQ-SHA2-160/DGST/v1"
WOTS_LABEL = b"ZPQ-SHA2-160/WOTS/v1"
WOTS_CHAINS = 53        # Base-8 digits of a 160-bit hash, after the required leading zero bit.
WOTS_DIGIT_SUM = 232    # Required sum of those digits, which replaces a checksum.
WOTS_COUNTER_BYTES = 4
WOTS_BYTES = WOTS_COUNTER_BYTES + WOTS_CHAINS * NODE_BYTES
SIGNATURE_BYTES = 7812
FORS_HEIGHT = 10
FORS_TREES = 18


@dataclass(frozen=True)
class HashSuite:
    tag: bytes
    short: Callable
    wide: Callable
    short_block: int
    wide_block: int

    def label(self, original):
        return original.replace(b"SHA2", self.tag)


def blake3_hash(data):
    from blake3 import blake3
    return blake3(data)


SHA2 = HashSuite(b"SHA2", hashlib.sha256, hashlib.sha512, 64, 128)
BLAKE2B = HashSuite(b"B2BB", partial(hashlib.blake2b, digest_size=32), hashlib.blake2b, 128, 128)
MIXED = HashSuite(b"B2SB", hashlib.blake2s, hashlib.blake2b, 64, 128)
BLAKE3 = HashSuite(b"B3XB", blake3_hash, hashlib.blake2b, 64, 128)
BLAKE2S = HashSuite(b"B2SS", hashlib.blake2s, hashlib.blake2s, 64, 64)


def address(layer, tree, kind, first=0, second=0, third=0):
    return struct.pack(">BQBIII", layer, tree, kind, first, second, third)


def seeded_hash(seed_bytes, hash_function, block_size):
    prefix = hash_function(seed_bytes.ljust(block_size, b"\0"))

    def digest(adrs, data):
        state = prefix.copy()
        state.update(adrs)
        state.update(data)
        return state.digest()[:NODE_BYTES]

    return digest


def tree_hashes(seed_bytes, suite=SHA2):
    return (seeded_hash(seed_bytes, suite.short, suite.short_block),
            seeded_hash(seed_bytes, suite.wide, suite.wide_block))


def message_hash(randomizer, public_key, message, suite=SHA2):
    """D, after the first stage I. Each stage starts with its own label; only I takes the message."""
    first_stage = suite.wide(suite.label(MESSAGE_LABEL) + randomizer + public_key + message).digest()
    return suite.wide(suite.label(DIGEST_LABEL) + randomizer + public_key[:NODE_BYTES] + first_stage
                          + bytes(4)).digest()


def message_digest(randomizer, public_key, message, suite=SHA2):
    """The FORS indices and the position, as the leading bits of D."""
    digest = message_hash(randomizer, public_key, message, suite)
    return int.from_bytes(digest, "big") >> (len(digest) * 8 - (FORS_HEIGHT * FORS_TREES + sum(HEIGHTS)))


def chain(short_hash, layer, tree, leaf, chain_index, value, start, end):
    for step in range(start, end):
        value = short_hash(address(layer, tree, 0, leaf, chain_index, step), value)
    return value


def wots_digits(pk_seed, layer, tree, leaf, node, counter, suite=SHA2):
    """Base-8 digits, most significant first, of the hash of a signed node and a counter."""
    data = suite.label(WOTS_LABEL) + pk_seed + address(layer, tree, 0, leaf) + node + counter
    value = int.from_bytes(suite.short(data).digest()[:NODE_BYTES], "big")
    if value >> (3 * WOTS_CHAINS):
        return None
    return [(value >> (i * 3)) & 7 for i in reversed(range(WOTS_CHAINS))]


def verify(public_key, message, signature, suite=SHA2):
    """Recover the root using only the signed message and public data."""
    if len(public_key) != 2 * NODE_BYTES or len(signature) != SIGNATURE_BYTES:
        return False
    pk_seed, root = public_key[:NODE_BYTES], public_key[NODE_BYTES:]
    short_hash, wide_hash = tree_hashes(pk_seed, suite)
    digest = message_digest(signature[:NODE_BYTES], public_key, message, suite)
    heights = HEIGHTS
    height = sum(heights)
    fors_height = FORS_HEIGHT
    digest_bits = FORS_TREES * fors_height + height
    index = digest & ((1 << height) - 1)

    at = NODE_BYTES
    fors_tree, fors_leaf = divmod(index, 1 << heights[-1])
    roots = []
    for tree_number in range(FORS_TREES):
        shift = digest_bits - fors_height * (tree_number + 1)
        leaf_index = (digest >> shift) & ((1 << fors_height) - 1)
        absolute = (tree_number << fors_height) + leaf_index
        value = short_hash(address(0, fors_tree, 3, fors_leaf, 0, absolute), signature[at:at + NODE_BYTES])
        at += NODE_BYTES
        for height in range(1, fors_height + 1):
            sibling = signature[at:at + NODE_BYTES]
            at += NODE_BYTES
            pair = (sibling + value) if absolute & 1 else (value + sibling)
            absolute >>= 1
            value = wide_hash(address(0, fors_tree, 3, fors_leaf, height, absolute), pair)
        roots.append(value)
    value = wide_hash(address(0, fors_tree, 4, fors_leaf), b"".join(roots))

    for layer, tree_height in enumerate(reversed(heights)):
        tree, leaf = divmod(index, 1 << tree_height)
        counter = signature[at:at + WOTS_COUNTER_BYTES]
        at += WOTS_COUNTER_BYTES
        digits = wots_digits(pk_seed, layer, tree, leaf, value, counter, suite)
        if digits is None or sum(digits) != WOTS_DIGIT_SUM:
            return False
        endpoints = []
        for chain_index, digit in enumerate(digits):
            element = signature[at:at + NODE_BYTES]
            at += NODE_BYTES
            endpoints.append(
                chain(short_hash, layer, tree, leaf, chain_index, element, digit, 7)
            )
        value = wide_hash(address(layer, tree, 1, leaf), b"".join(endpoints))
        for height in range(1, tree_height + 1):
            sibling = signature[at:at + NODE_BYTES]
            at += NODE_BYTES
            pair = (sibling + value) if leaf & 1 else (value + sibling)
            leaf >>= 1
            value = wide_hash(address(layer, tree, 2, 0, height, leaf), pair)
        index = tree
    return value == root and at == len(signature)
