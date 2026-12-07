"""scheme-testing-52: the vector-change guard."""
import json
import unittest

from check_vector_change import check

CARGO = b'[package]\nname = "zpq-blake2-160"\nversion = "0.4.0"\n'
CHANGELOG = b"# Changelog\n\n## Unreleased\n\n## 0.4.0 (2026-12-06)\n"


def tree(cases=None, signatures=None, block="00", sig=b"\x01", cargo=CARGO, changelog=CHANGELOG):
    kat = {"parameter_block": block, "key_label": "ZPQ-B2SB-160/key/v1",
           "cases": cases if cases is not None else [
               {"name": "a", "valid": True, "public_key": "aa", "message": "", "signature": "bb"}],
           "signatures": signatures or []}
    return {"vectors/kat.json": json.dumps(kat).encode(), "vectors/130.sig": sig,
            "Cargo.toml": cargo, "CHANGELOG.md": changelog}


class Guard(unittest.TestCase):
    def test_no_change_passes(self):
        self.assertIsNone(check(tree(), tree()))

    def test_added_cases_and_fields_pass(self):
        cases = [{"name": "a", "valid": True, "public_key": "aa", "message": "",
                  "signature": "bb", "reason": "ok"},
                 {"name": "b", "valid": False, "public_key": "", "message": "", "signature": ""}]
        self.assertIsNone(check(tree(), tree(cases=cases)))

    def test_changed_file_fails(self):
        self.assertIn("vectors/130.sig", check(tree(), tree(sig=b"\x02")))

    def test_changed_or_removed_case_fails(self):
        changed = [{"name": "a", "valid": True, "public_key": "aa", "message": "",
                    "signature": "cc"}]
        self.assertIn("cases a", check(tree(), tree(cases=changed)))
        self.assertIn("cases a", check(tree(), tree(cases=[])))

    def test_changed_signature_entry_fails(self):
        before = [{"name": "s", "public_key": "aa", "message": "", "signature_sha256": "00"}]
        after = [{"name": "s", "public_key": "aa", "message": "", "signature_sha256": "01"}]
        self.assertIn("signatures s", check(tree(signatures=before), tree(signatures=after)))

    def test_new_parameter_block_version_or_changelog_allows_a_change(self):
        for head in (tree(sig=b"\x02", block="01"),
                     tree(sig=b"\x02", cargo=CARGO.replace(b"0.4.0", b"0.5.0")),
                     tree(sig=b"\x02", changelog=CHANGELOG.replace(b"Unreleased", b"0.5.0"))):
            self.assertIsNone(check(tree(), head))


if __name__ == "__main__":
    unittest.main()
