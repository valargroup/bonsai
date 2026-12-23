"""Independent checks of the Rust v2 test records, using public example seeds."""
import struct
import unittest
from hashlib import blake2b, blake2s
from pathlib import Path

from verify_v2 import (BOTTOM_LEAVES, NODE_BYTES, PUBLIC_KEY_BYTES, SIGNATURE_BYTES,
                       InvalidSignature, address, message_digest, read_digest, verify)

VECTORS = Path(__file__).resolve().parents[1] / "vectors" / "v2"
FORS_SECRET = 6  # The address kind of a FORS leaf secret.
PRUNED_POSITION_BITS = 0x80180  # Position bits a regular key leaves zero.
RECORDS = (
    ("hinoki", b"\x5a" * 32, b"ZcashT"),
    ("message", b"Bonsai v2\0message", b"wallet"),
)


def derive_test_seeds(mode):
    """The tree seed and the randomizer seed of the published test key for a mode. The
    parameter block is encoded here independently of the Rust block writer."""
    block = struct.pack(">18I", 18, 16, 7, 6, 2, 9, 7, 11, 10, 1, 144, 91, 0, 4, 11, 3, 10, 64)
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
        blake2b(bytes([mode, role]) + binding, key=bytes(range(36))).digest()[:NODE_BYTES]
        for role in (0, 1)
    )


def first_opening(mode, public_key, message, context):
    """The randomizer a signer must choose and the first FORS secret it must reveal,
    rebuilt from the test seed."""
    seed = public_key[:NODE_BYTES]
    tree_seed, randomizer_seed = derive_test_seeds(mode)
    framed = bytes([0, len(context)]) + context + message
    for counter in range(1 << 16):  # Bound this fixture check, independent of the signer.
        randomizer = blake2b(seed + framed + counter.to_bytes(4, "big"), key=randomizer_seed,
                             person=b"ZPQRNDv1").digest()[:NODE_BYTES]
        leaves, position, forced = read_digest(
            message_digest(randomizer, public_key, message, context))
        if forced or (mode == 0 and position & PRUNED_POSITION_BITS):
            continue
        tree, leaf = divmod(position, BOTTOM_LEAVES)
        secret_address = address(FORS_SECRET, 0, tree, leaf, 0, leaves[0])
        secret = blake2s(seed.ljust(64, b"\0") + secret_address + tree_seed).digest()
        return randomizer + secret[:NODE_BYTES]
    raise AssertionError("Test record exceeded the expected counter range")


class VersionTwoTest(unittest.TestCase):
    def test_rust_records_verify_and_start_as_the_seed_requires(self):
        for mode, label in enumerate(("regular", "custody")):
            for name, message, context in RECORDS:
                with self.subTest(mode=label, message=name):
                    record = (VECTORS / f"{label}-{name}.bin").read_bytes()
                    public_key = record[:PUBLIC_KEY_BYTES]
                    signature = record[-SIGNATURE_BYTES:]
                    first_seed_byte = 36 + mode * 18
                    self.assertEqual(public_key[:NODE_BYTES],
                                     bytes(range(first_seed_byte, first_seed_byte + 18)))
                    self.assertEqual(record[PUBLIC_KEY_BYTES:-SIGNATURE_BYTES], message)
                    self.assertEqual(signature[:2 * NODE_BYTES],
                                     first_opening(mode, public_key, message, context))
                    verify(public_key, message, context, signature)

    def test_the_ledger_record_verifies(self):
        record = (VECTORS.parents[1] / "tests" / "fixtures" / "v2" / "ledger.bin").read_bytes()
        _, message, context = RECORDS[0]
        self.assertEqual(record[PUBLIC_KEY_BYTES:-SIGNATURE_BYTES], message)
        verify(record[:PUBLIC_KEY_BYTES], message, context, record[-SIGNATURE_BYTES:])

    def test_a_changed_input_is_rejected(self):
        record = (VECTORS / "regular-hinoki.bin").read_bytes()
        _, message, context = RECORDS[0]
        public_key, signature = record[:PUBLIC_KEY_BYTES], record[-SIGNATURE_BYTES:]
        with self.assertRaises(InvalidSignature):
            verify(public_key, message, context + b"x", signature)
        with self.assertRaises(InvalidSignature):
            verify(public_key, message[:-1] + b"\0", context, signature)
        with self.assertRaises(InvalidSignature):
            verify(public_key, message, context, signature[:-1])
        # The randomizer, a FORS secret, a FORS sibling, a chain value and the last sibling.
        for offset in (0, 18, 40, 4_400, SIGNATURE_BYTES - 1):
            changed = bytearray(signature)
            changed[offset] ^= 1
            with self.subTest(offset=offset), self.assertRaises(InvalidSignature):
                verify(public_key, message, context, bytes(changed))


if __name__ == "__main__":
    unittest.main()
