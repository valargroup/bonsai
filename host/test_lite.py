"""Independent checks of the Rust Bonsai Lite test records, using public example seeds."""

from hashlib import blake2b, blake2s
from pathlib import Path
import struct
import unittest

from verify_lite import N, address, verify_signature

ROOT = Path(__file__).resolve().parents[1]
VECTORS = ROOT / "vectors" / "lite"


def derive_test_seeds(mode):
    """Encode the published parameters independently of the Rust block writer."""
    block = struct.pack(">14I", 18, 17, 10, 5, 2, 9, 7, 12, 10, 1, 144, 91, 0, 4)
    for label in (
        b"ZPQMSGv1".ljust(16, b"\0"),
        b"ZPQDGSv1".ljust(16, b"\0"),
        b"ZPQRNDv1".ljust(16, b"\0"),
        b"ZPQWOTv1",
        b"ZPQPRNv1".ljust(16, b"\0"),
        b"BLAKE2s-256",
    ):
        block += struct.pack(">I", len(label)) + label
    binding = blake2b(block).digest()
    return tuple(
        blake2b(bytes([mode, role]) + binding, key=bytes(range(36))).digest()[:N]
        for role in (0, 1)
    )


def first_opening(mode, public_key, message, context, *, grind=0):
    """Recover the first randomizer and FORS opening for the requested grind value."""
    seed = public_key[:N]
    tree_seed, prf = derive_test_seeds(mode)
    framed = bytes([0, len(context)]) + context + message
    for counter in range(1 << 16):  # Bound this fixture check, independent of the signer.
        randomizer = blake2b(
            seed + framed + counter.to_bytes(4, "big"), key=prf, person=b"ZPQRNDv1"
        ).digest()[:N]
        inner = blake2b(randomizer + public_key + framed, person=b"ZPQMSGv1").digest()
        outer = blake2b(randomizer + seed + inner, person=b"ZPQDGSv1").digest()
        # Bits 170 through 190 are the position and bits 191 through 195 the forced zeros.
        index = (int.from_bytes(outer[21:24], "big") >> 1) & 0x1FFFFF
        tree, leaf = divmod(index, 512)
        forced = ((outer[23] & 1) << 4) | (outer[24] >> 4)
        if forced != grind or (mode == 0 and (tree >= 1024 or leaf >= 128)):
            continue
        selected = int.from_bytes(outer[:2], "big") >> 6
        addr = address(0, tree, 6, leaf, 0, selected)
        opening = blake2s(seed.ljust(64, b"\0") + addr + tree_seed).digest()[:N]
        return randomizer + opening
    raise AssertionError("Test record exceeded the expected counter range")


class BonsaiLiteTest(unittest.TestCase):
    def test_rust_records(self):
        for mode, label in enumerate(("regular", "custody")):
            for name, message, context in (
                ("hinoki", b"\x5a" * 32, b"ZcashT"),
                ("message", b"Bonsai v2\0message", b"wallet"),
            ):
                with self.subTest(mode=label, message=name):
                    record = (VECTORS / f"{label}-{name}.bin").read_bytes()
                    public_key = record[:2 * N]
                    start = (2 + mode) * N
                    self.assertEqual(public_key[:N], bytes(range(start, start + N)))
                    self.assertEqual(record[2 * N:2 * N + len(message)], message)
                    signature = record[2 * N + len(message):]
                    self.assertEqual(
                        signature[:2 * N], first_opening(mode, public_key, message, context)
                    )
                    verify_signature(public_key, message, context, signature)
                    self.check_rejections(public_key, message, context, signature)

    def test_nonzero_grind(self):
        record = (VECTORS / "regular-hinoki.bin").read_bytes()
        public_key = record[:2 * N]
        message = record[2 * N:2 * N + 32]
        fixture = ROOT / "tests/fixtures/lite/nonzero-grind.sig"
        signature = fixture.read_bytes()
        self.assertEqual(
            signature[:2 * N], first_opening(0, public_key, message, b"ZcashT", grind=1)
        )
        with self.assertRaisesRegex(ValueError, "Invalid forced bits"):
            verify_signature(public_key, message, b"ZcashT", signature)

    def check_rejections(self, key, message, context, signature):
        def changed(data, offset):
            copy = bytearray(data)
            copy[offset] ^= 1
            return bytes(copy)

        for field, inputs in (
            ("root", (changed(key, N), message, context, signature)),
            ("message", (key, changed(message, 0), context, signature)),
            ("context", (key, message, context + b"x", signature)),
            ("truncated signature", (key, message, context, signature[:-1])),
            ("FORS opening", (key, message, context, changed(signature, N))),
            ("top path", (key, message, context, changed(signature, -1))),
        ):
            with self.subTest(field=field), self.assertRaises(ValueError):
                verify_signature(*inputs)
