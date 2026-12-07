"""vector-testing-14 and -15: the signature ZIP's text against the vector files.

The tests of the pinned ZIP text run when BONSAI_SIGNATURE_ZIP names the file that CI fetches:
zips/draft-valargroup-post-quantum-transparent-signature.md of valargroup/zips at
check_signature_zip.PINNED_COMMIT.
"""
import hashlib
import os
import struct
import unittest
from pathlib import Path

import check_signature_zip as checker

ROOT = Path(__file__).resolve().parents[1]
PINNED = os.environ.get("BONSAI_SIGNATURE_ZIP")

LABEL = "ZPQ-B2SB-160/FORS/v1"
TEXT = f"""# Specification

| Label | Value | Length |
|-------|-------|-------:|
| $\\mathsf{{msgLabel}}$ | `{LABEL}` | 20 |

where $P : \\mathbb{{B}}^{{\\mathbb{{Y}}[47]}}$ lists the values.

| Offset | Bytes | Field | Value |
|-------:|------:|-------|------:|
| 0 | 4 | Hash value size in bytes | 20 |
| 4 | 4 | FORS trees | 18 |
| 8 | 24 | Message label | $\\mathsf{{msgLabel}}$ |
| 32 | 15 | Name of the hash for tree nodes | `BLAKE2s-256` |

# Reference implementation

The Bonsai repository [^Bonsai-code] holds release zpq-blake2-160-v0.5.0.

`{hashlib.sha256(b"one").hexdigest()}  vectors/a.json`
`{hashlib.sha256(b"two").hexdigest()}  vectors/b.bin`

# References

[^Bonsai-code]: [Bonsai, commit 0123456.](https://github.com/valargroup/bonsai/tree/{"0123456" + "0" * 33})
"""


class Parser(unittest.TestCase):
    def test_the_table_encodes_as_the_zip_says(self):
        # Hand encoding: two be32 integers, then each string as be32 of its length and bytes.
        expected = (struct.pack(">II", 20, 18) + struct.pack(">I", 20) + LABEL.encode()
                    + struct.pack(">I", 11) + b"BLAKE2s-256")
        self.assertEqual(checker.parameter_block(TEXT), expected)
        self.assertEqual(checker.stated_length(TEXT), 47)

    def test_a_wrong_offset_or_size_is_an_error(self):
        for wrong in (TEXT.replace("| 4 | 4 | FORS trees", "| 5 | 4 | FORS trees"),
                      TEXT.replace("| 8 | 24 | Message label", "| 8 | 20 | Message label"),
                      TEXT.replace("| `ZPQ-B2SB-160/FORS/v1` | 20 |",
                                   "| `ZPQ-B2SB-160/FORS/v1` | 19 |")):
            with self.assertRaises(checker.ZipTextError):
                checker.parameter_block(wrong)

    def test_a_citation_with_a_tag_and_every_hash_passes(self):
        self.assertEqual(checker.citation_problems(TEXT, {"a.json": b"one", "b.bin": b"two"}),
                         [])

    def test_each_citation_gap_is_found(self):
        cases = (
            (TEXT.replace("zpq-blake2-160-v0.5.0", "the release"), {"a.json": b"one",
                                                                     "b.bin": b"two"},
             "no zpq-blake2-160 release tag"),
            (TEXT, {"a.json": b"one", "b.bin": b"other"}, "b.bin at 0123456 does not have"),
            (TEXT, {"a.json": b"one", "b.bin": b"two", "c.txt": b""}, "no SHA-256 of 1 of the 3"),
            (TEXT, {"a.json": b"one"}, "vectors/b.bin, which 0123456 lacks"),
            (TEXT, None, "not in the local git history"),
        )
        for text, files, problem in cases:
            with self.subTest(problem=problem):
                problems = checker.citation_problems(text, files)
                self.assertTrue(any(problem in found for found in problems), problems)

    def test_a_parameter_mismatch_is_found(self):
        block = checker.parameter_block(TEXT)
        digest = hashlib.blake2b(block).hexdigest()
        text = TEXT + f"\nparamHash is the constant\n`{digest}`.\n"
        kat = f'{{"parameter_block": "{block.hex()}", "parameter_block_blake2b": "{digest}"}}'
        self.assertEqual(checker.parameter_problems(text, {"kat.json": kat.encode()}), [])
        longer = f'{{"parameter_block": "{block.hex()}00", "parameter_block_blake2b": "00"}}'
        problems = checker.parameter_problems(text, {"kat.json": longer.encode()})
        self.assertIn("the ZIP's P is 47 bytes and kat.json gives 48: they differ from byte 47",
                      problems)


@unittest.skipUnless(PINNED, "set BONSAI_SIGNATURE_ZIP to the pinned ZIP text")
class PinnedZip(unittest.TestCase):
    """The ZIP text at check_signature_zip.PINNED_COMMIT."""

    def setUp(self):
        self.data = Path(PINNED).read_bytes()
        self.text = self.data.decode()
        self.commit = checker.cited_commit(self.text)
        self.cited = checker.files_at(self.commit)

    def test_the_text_is_the_pinned_revision(self):
        self.assertEqual(hashlib.sha256(self.data).hexdigest(), checker.PINNED_SHA256)

    def test_the_zip_hashes_its_own_parameter_block_to_its_param_hash(self):
        block = checker.parameter_block(self.text)
        self.assertEqual(len(block), checker.stated_length(self.text))
        self.assertEqual(hashlib.blake2b(block).hexdigest(), checker.param_hash(self.text))

    def test_the_cited_release_has_the_zips_parameter_block(self):
        self.assertIsNotNone(self.cited, f"fetch {self.commit}")
        self.assertEqual(checker.parameter_problems(
            self.text, {f"kat.json at {self.commit[:7]}": self.cited["kat.json"]}), [])

    def test_main_has_the_zips_parameter_block(self):
        """vector-testing-15."""
        kat = (ROOT / "vectors" / "kat.json").read_bytes()
        self.assertEqual(checker.parameter_problems(self.text, {"kat.json of this checkout": kat}),
                         [])

    def test_the_zip_cites_the_release_and_each_vector_file_by_hash(self):
        """vector-testing-14."""
        self.assertEqual(checker.citation_problems(self.text, self.cited), [])


if __name__ == "__main__":
    unittest.main()
