"""Check both fresh synthetic signer profiles with the same independent verifier."""

from pathlib import Path
import subprocess
import tempfile
import unittest

from verify import HEADER, N, SIGNATURE_BYTES, verify_and_pack


class W375Test(unittest.TestCase):
    def check_record(self, *, pruned):
        with tempfile.TemporaryDirectory() as folder:
            output = Path(folder) / "record.bin"
            command = ["cargo", "run", "--quiet", "--locked", "--release"]
            if not pruned:
                command += ["--features", "unpruned"]
            subprocess.run(
                [*command, "--", output], cwd=Path(__file__).parent, check=True
            )
            record = output.read_bytes()

        self.assertEqual(len(record), HEADER + SIGNATURE_BYTES)
        # An unpruned key can also select a position inside the smaller subtree.
        packed = verify_and_pack(record, expect_pruned=True if pruned else None)
        self.assertEqual(record[:HEADER], packed[:HEADER])
        with self.assertRaises(ValueError):
            verify_and_pack(record[:-1])
        for where in (N, 2 * N, HEADER + N, len(record) - 1):
            changed = bytearray(record)
            changed[where] ^= 1
            with self.subTest(offset=where), self.assertRaises(ValueError):
                verify_and_pack(changed)

    def test_pruned_signature(self):
        self.check_record(pruned=True)

    def test_unpruned_signature(self):
        self.check_record(pruned=False)


if __name__ == "__main__":
    unittest.main()
