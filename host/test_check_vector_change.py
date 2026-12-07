"""scheme-testing-52 and vector-testing-11: the vector-change guard compares values."""
import hashlib
import json
import subprocess
import unittest
from unittest import mock

import vector_files
from check_vector_change import ROOT, check, files_at, replay

HEADER = {"scheme": "ZPQ-B2SB-160", "format_version": 1, "key_label": "ZPQ-B2SB-160/key/v1",
          "parameter_block": "00", "parameter_block_blake2b": "11", "crate_version": "0.4.0",
          "source": "valargroup/zips ccab55b9"}
SECRET = "ab" * 40


def case(name="a", signature="bb", **fields):
    return {"name": name, "valid": True, "public_key": "aa", "message": "", "signature": signature,
            **fields}


def kat(cases=None, signatures=None, block="00", label="ZPQ-B2SB-160/key/v1"):
    return json.dumps({"key_label": label, "parameter_block": block,
                       "cases": [case()] if cases is None else cases,
                       "signatures": signatures or []}).encode()


def tree(kat_json=None, sig=b"\x01", positive=None, sums=b"x  130.sig\n"):
    files = {"kat.json": kat_json or kat(), "130.sig": sig, "SHA256SUMS": sums}
    if positive is not None:
        files["positive.json"] = json.dumps(positive).encode()
    return files


def positive(cases=None, **header):
    return {**HEADER, **header, "cases": [case(secret=SECRET)] if cases is None else cases}


class Guard(unittest.TestCase):
    def test_no_change_passes(self):
        self.assertEqual(check(tree(), tree()), [])

    def test_added_cases_fields_and_files_pass(self):
        cases = [case(reason="ok"), case("b", valid=False)]
        head = tree(kat(cases=cases), positive=positive())
        head["hash_roles.json"] = b"{}"
        self.assertEqual(check(tree(), head), [])

    def test_changed_or_removed_file_fails(self):
        self.assertIn("130.sig", check(tree(), tree(sig=b"\x02"))[0])
        head = tree()
        del head["130.sig"]
        self.assertIn("130.sig removed", check(tree(), head)[0])

    def test_changed_or_removed_case_fails(self):
        self.assertIn("cases a signature", check(tree(), tree(kat(cases=[case(signature="cc")])))[0])
        self.assertIn("cases a", check(tree(), tree(kat(cases=[])))[0])

    def test_changed_signature_entry_fails(self):
        before = [{"name": "s", "public_key": "aa", "message": "", "signature_sha256": "00"}]
        after = [{"name": "s", "public_key": "aa", "message": "", "signature_sha256": "01"}]
        self.assertIn("signatures s", check(tree(kat(signatures=before)),
                                            tree(kat(signatures=after)))[0])

    def test_a_new_parameter_block_or_key_label_allows_a_change(self):
        for head in (tree(kat(block="01"), sig=b"\x02"),
                     tree(kat(label="ZPQ-B2SB-160/key/v2"), sig=b"\x02")):
            self.assertEqual(check(tree(), head), [])

    def test_a_new_crate_version_alone_does_not_allow_a_change(self):
        """vector-testing-11: the ZIP requires a new key label or P, not a new crate version."""
        base = tree(positive=positive(crate_version="0.4.0"))
        head = tree(sig=b"\x02", positive=positive(crate_version="0.5.0"))
        self.assertTrue(check(base, head))

    def test_sha256sums_is_not_compared(self):
        self.assertEqual(check(tree(), tree(sums=b"y  130.sig\nz  kat.json\n")), [])


class Values(unittest.TestCase):
    """vector-testing-11: values of format version 1 files."""

    def test_changed_secret_public_seed_or_mode_fails(self):
        for field, value in (("secret", "cd" * 40), ("pk_seed", "01" * 20), ("mode", "custody")):
            with self.subTest(field=field):
                base = tree(positive=positive([case(secret=SECRET, pk_seed="00" * 20,
                                                    mode="regular")]))
                fields = {"secret": SECRET, "pk_seed": "00" * 20, "mode": "regular",
                          field: value}
                head = tree(positive=positive([case(**fields)]))
                self.assertIn(f"positive.json cases a {field}", check(base, head)[0])

    def test_appended_case_passes(self):
        base = tree(positive=positive())
        head = tree(positive=positive([case(secret=SECRET), case("b", secret=SECRET)]))
        self.assertEqual(check(base, head), [])

    def test_hash_role_output_change_fails(self):
        def roles(output):
            entry = {"name": "F", "role": "F", "function": "BLAKE2s-256", "input": "00",
                     "output": output}
            return json.dumps({**HEADER, "entries": [entry]}).encode()

        base, head = tree(), tree()
        base["hash_roles.json"], head["hash_roles.json"] = roles("00"), roles("01")
        self.assertIn("hash_roles.json entries F output", check(base, head)[0])

    def test_a_long_message_compares_by_value(self):
        def stored(length):
            item = {**case(secret=SECRET), "message_length": length,
                    "message_sha256": hashlib.sha256(vector_files.pattern(length)).hexdigest()}
            del item["message"]
            return tree(positive=positive([item]))

        self.assertEqual(check(stored(300), stored(300)), [])
        self.assertIn("cases a message", check(stored(300), stored(301))[0])
        broken = stored(300)
        document = json.loads(broken["positive.json"])
        document["cases"][0]["message_sha256"] = "00" * 32
        broken["positive.json"] = json.dumps(document).encode()
        self.assertIn("message_sha256", check(stored(300), broken)[0])


class Formats(unittest.TestCase):
    """vector-testing-11: a format change needs a larger format_version."""

    def test_renamed_field_without_a_new_version_fails(self):
        base = tree(positive=positive([case(secret=SECRET, note="x")]))
        head = tree(positive=positive([case(secret=SECRET, remark="x")]))
        self.assertIn("format_version", check(base, head)[0])

    def test_renamed_header_field_without_a_new_version_fails(self):
        base = tree(positive=positive(notes="x"))
        head = tree(positive=positive(remarks="x"))
        self.assertIn("header: notes", check(base, head)[0])

    def test_renamed_field_with_a_new_version_passes(self):
        later = dict(positive([case(secret=SECRET, remark="x")]))
        later["format_version"] = 2
        base = tree(positive=positive([case(secret=SECRET, note="x")]))
        head = tree(positive=later)
        # A file may use a format version once the reader knows it.
        self.assertIn("format_version 2 is not one this reader knows", check(base, head)[0])
        with mock.patch.object(vector_files, "FORMAT_VERSION", 2):
            self.assertEqual(check(base, head), [])

    def test_a_falling_format_version_fails(self):
        base = tree(positive=positive())
        head = tree(positive=positive(format_version=0))
        self.assertTrue(check(base, head))

    def test_kat_json_secret_halves_become_one_secret(self):
        """bonsai#49 renamed sk_seed and sk_prf to secret without a format version; the reader
        maps both layouts to the same K, so no value changes."""
        before = kat(cases=[case(sk_seed="ab" * 20, sk_prf="cd" * 20)])
        after = kat(cases=[case(secret="ab" * 20 + "cd" * 20)])
        self.assertEqual(check(tree(before), tree(after)), [])
        swapped = kat(cases=[case(secret="cd" * 20 + "ab" * 20)])
        self.assertIn("cases a secret", check(tree(before), tree(swapped))[0])


def history(*revisions):
    return all(subprocess.run(["git", "-C", ROOT, "cat-file", "-e", f"{revision}^{{commit}}"],
                              capture_output=True).returncode == 0 for revision in revisions)


@unittest.skipUnless(history("289d172", "54bf462"), "needs the git history from 0.2.0 on")
class History(unittest.TestCase):
    """vector-testing-11: every change to vectors/ since 0.2.0 passes. #32 changed the labels,
    #40, #45 and #46 changed P, and #49 changed the format only."""

    def test_every_published_change_passes(self):
        results = {commit[:7]: (changed, problems) for commit, changed, problems
                   in replay("289d172")}
        self.assertTrue(all(not problems for _, problems in results.values()), results)
        for commit in ("d5f8ade", "55798eb", "3b823a8", "6e6450d"):
            self.assertTrue(results[commit][0], commit)
        self.assertEqual(results["54bf462"][0], [])

    def test_a_file_hash_guard_would_have_failed_bonsai_49(self):
        before, after = files_at("6e6450d"), files_at("54bf462")
        self.assertNotEqual(before["kat.json"], after["kat.json"])
        self.assertEqual(json.loads(before["kat.json"])["parameter_block"],
                         json.loads(after["kat.json"])["parameter_block"])


if __name__ == "__main__":
    unittest.main()
