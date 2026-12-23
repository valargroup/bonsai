"""Independent checks of the Rust v2 test records, using public example seeds."""

from hashlib import blake2b, blake2s
from pathlib import Path
import struct
import unittest

from verify import N, verify_and_pack, verify_signature

VECTORS = Path(__file__).resolve().parents[2] / "vectors" / "v2"


def compact_address(layer, tree, kind, leaf=0, height=0, index=0):
    """The ten-byte v2 encoding, with the kind in the high nibble."""
    return struct.pack(">BHHBI", kind << 4 | layer, tree, leaf, height, index)


def derive_test_seeds(mode):
    """Encode the published parameters independently of the Rust block writer."""
    block = struct.pack(">15I", 18, 18, 10, 6, 2, 9, 7, 11, 10, 1, 144, 91, 0, 4, 10)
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


def first_opening(mode, public_key, message, context):
    """Recover the first eligible randomizer and first FORS opening from the test seed."""
    seed = public_key[:N]
    tree_seed, prf = derive_test_seeds(mode)
    framed = bytes([0, len(context)]) + context + message
    for counter in range(1 << 16):  # Bound this fixture check, independent of the signer.
        randomizer = blake2b(
            seed + framed + counter.to_bytes(4, "big"), key=prf, person=b"ZPQRNDv1"
        ).digest()[:N]
        inner = blake2b(randomizer + public_key + framed, person=b"ZPQMSGv1").digest()
        outer = blake2b(randomizer + seed + inner, person=b"ZPQDGSv1").digest()
        index = int.from_bytes(outer[22:25], "big") & 0xFFFFF
        if outer[25] >> 2 or (mode == 0 and index & 0x80180):
            continue
        tree, leaf = divmod(index, 512)
        selected = int.from_bytes(outer[:2], "big") >> 6
        addr = compact_address(0, tree, 6, leaf, 0, selected)
        opening = blake2s(seed.ljust(64, b"\0") + addr + tree_seed).digest()[:N]
        return randomizer + opening
    raise AssertionError("Test record exceeded the expected counter range")


class VersionTwoTest(unittest.TestCase):
    def test_original_ledger_records_require_the_original_address(self):
        fixtures = VECTORS.parents[1] / "tests" / "fixtures" / "v2"
        for name in ("pruned.bin", "unpruned.bin"):
            with self.subTest(name=name):
                record = (fixtures / name).read_bytes()
                verify_and_pack(record)
                with self.assertRaises(ValueError):
                    verify_and_pack(record, address=compact_address)

    def test_rust_records(self):
        for mode, label in enumerate(("regular", "custody")):
            for name, message, context in (
                ("hinoki", b"\x5a" * 32, b"ZcashT"),
                ("message", b"Bonsai v2\0message", b"wallet"),
            ):
                with self.subTest(mode=label, message=name):
                    record = (VECTORS / f"{label}-{name}.bin").read_bytes()
                    public_key = record[:2 * N]
                    start = 36 + mode * 18
                    self.assertEqual(public_key[:N], bytes(range(start, start + N)))
                    self.assertEqual(record[2 * N:2 * N + len(message)], message)
                    signature = record[2 * N + len(message):]
                    self.assertEqual(
                        signature[:2 * N], first_opening(mode, public_key, message, context)
                    )
                    verify_signature(public_key, message, context, signature, address=compact_address)
                    with self.assertRaises(ValueError):
                        verify_signature(public_key, message, context, signature)
                    with self.assertRaises(ValueError):
                        verify_signature(
                            public_key, message, context + b"x", signature, address=compact_address
                        )
                    if name == "hinoki":
                        # This custody fixture covers a position regular keys cannot use.
                        verify_and_pack(
                            record, expect_pruned=mode == 0, address=compact_address
                        )
                        changed = bytearray(record)
                        changed[2 * N] ^= 1
                        with self.assertRaisesRegex(ValueError, "Wrong transaction digest"):
                            verify_and_pack(changed, address=compact_address)
