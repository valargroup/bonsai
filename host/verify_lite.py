"""Independent verifier for the Bonsai Lite test vectors."""

from hashlib import blake2b, blake2s
import struct

N = 18
FORS_COUNT = 17
FORS_HEIGHT = 10
WOTS_CHAINS = 144
DIGIT_SUM = 91
SIGNATURE_BYTES = 8_954


def check(condition, message):
    if not condition:
        raise ValueError(message)


def address(layer, tree, kind, leaf=0, height=0, index=0):
    return struct.pack(">BQBIII", layer, tree, kind, leaf, height, index)


def verify_signature(public_key, message, context, signature):
    """Raise ValueError if the signature is invalid for this key, message or context."""
    check(len(public_key) == 2 * N, "Incorrect public key size")
    check(len(signature) == SIGNATURE_BYTES, "Incorrect signature size")
    check(len(context) <= 255, "Context is too long")
    seed, root = public_key[:N], public_key[N:]
    cursor = 0

    def take(length=N):
        nonlocal cursor
        start = cursor
        cursor += length
        return signature[start:cursor]

    def node(addr, payload):
        if len(payload) <= 2 * N:
            return blake2s(seed.ljust(64, b"\0") + addr + payload).digest()[:N]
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
    # 170 bits of FORS selection, 21 position bits, then five forced zeros.
    prefix = int.from_bytes(outer[:25], "big") >> 4
    check(prefix & 31 == 0, "Invalid forced bits")
    tree, leaf = divmod((prefix >> 5) & ((1 << 21) - 1), 512)
    roots = bytearray()
    for i in range(FORS_COUNT):
        selected = (prefix >> (196 - FORS_HEIGHT * (i + 1))) & ((1 << FORS_HEIGHT) - 1)
        slot = (i << FORS_HEIGHT) + selected
        start = node(address(0, tree, 3, leaf, 0, slot), take())
        roots.extend(climb(0, tree, 3, leaf, slot, start, FORS_HEIGHT))
    value = node(address(0, tree, 4, leaf), roots)

    for layer, height in enumerate((9, 12)):
        preimage = seed + address(layer, tree, 0, leaf) + value + take(4)
        raw = blake2s(preimage, person=b"ZPQWOTv1").digest()[:N]
        digits = [(raw[i // 8] >> (7 - i % 8)) & 1 for i in range(WOTS_CHAINS)]
        check(sum(digits) == DIGIT_SUM, "Bad WOTS digit sum")
        ends = bytearray()
        for i, digit in enumerate(digits):
            start = take()
            ends.extend(start if digit else node(address(layer, tree, 0, leaf, i), start))
        value = node(address(layer, tree, 1, leaf), ends)
        value = climb(layer, tree, 2, 0, leaf, value, height)
        leaf, tree = tree, 0
    check(
        cursor == len(signature) and value == root, "Signature does not match the root"
    )
