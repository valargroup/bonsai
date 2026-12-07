"""vector-testing-7 to -10, -12 and -13: the checks that guard the files under vectors/.

Set BONSAI_SCHEDULED=1 for the slow tests, which run the generator.
"""
import ast
import hashlib
import json
import os
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path
from unittest import mock

import check_vector_change
import check_vectors
import generate_zip_vectors
import reference as ref
import test_reference
import test_vector_files
import test_vectors
import vector_files

ROOT = Path(__file__).resolve().parents[1]
VECTORS = ROOT / "vectors"
SCHEDULED = os.environ.get("BONSAI_SCHEDULED") == "1"

# vector-testing-10: case fixture-key-message-130 of vectors/kat.json, with its header, at
# bonsai 6e6450d (before bonsai#49) and at 54bf462 (bonsai#49), cut to the key fields.
BEFORE_49 = """{
  "scheme": "ZPQ-B2SB-160",
  "key_label": "ZPQ-B2SB-160/key/v1",
  "parameter_block_blake2b": "c8ce70183b045a856d5bcbf135f346e0e3621f78eed239204c5fe17072a119e482ffece19df968d9443ac84164b2f608fa32b04a429de78b5cd286ef93dd63cf",
  "cases": [{
    "name": "fixture-key-message-130",
    "valid": true,
    "public_key": "c7dafd90b356690c2fc2e5f89bbe5174172acde0e6e5efb8f0ca93e7dad0e95e0b9cc46e37faacfd",
    "signature": "",
    "message": "",
    "mode": "regular",
    "sk_seed": "c5d8ff92b1546b0e2dc0e7fa99bc53761528cfe2",
    "sk_prf": "c6dbfc91b257680d2ec3e4f99abf5075162bcce1",
    "pk_seed": "c7dafd90b356690c2fc2e5f89bbe5174172acde0"
  }]
}"""
AFTER_49 = BEFORE_49.replace(
    '"sk_seed": "c5d8ff92b1546b0e2dc0e7fa99bc53761528cfe2",\n'
    '    "sk_prf": "c6dbfc91b257680d2ec3e4f99abf5075162bcce1",',
    '"secret": "c5d8ff92b1546b0e2dc0e7fa99bc53761528cfe2c6dbfc91b257680d2ec3e4f99abf5075162bcce1",')


def run_tests(module, directory):
    """Runs a test module with its VECTORS pointing at `directory`; returns the failures."""
    suite = unittest.defaultTestLoader.loadTestsFromModule(module)
    with mock.patch.object(module, "VECTORS", Path(directory)), open(os.devnull, "w") as sink:
        result = unittest.TextTestRunner(stream=sink).run(suite)
    return len(result.failures) + len(result.errors)


class ThreeVerifiers(unittest.TestCase):
    """vector-testing-7: every case gets its recorded verdict from every verifier."""

    def test_the_reference_and_host_verify(self):
        self.assertEqual(check_vectors.verdict_problems(check_vectors.load(VECTORS)), [])

    def test_the_crate_verify_binary(self):
        binary = check_vectors.crate_verifier()
        if binary is None:
            self.skipTest("build the crate's verify binary first")
        self.assertEqual(check_vectors.verdict_problems(check_vectors.load(VECTORS), binary), [])


class Sums(unittest.TestCase):
    """vector-testing-8: SHA256SUMS lists every other file once, and every hash matches."""

    def test_sha256sums_is_complete_and_correct(self):
        self.assertEqual(check_vectors.sums_problems(check_vectors.load(VECTORS)), [])

    def test_each_kind_of_listing_error_is_found(self):
        files = {"a": b"1", "b": b"2"}
        def line(name, data):
            return f"{hashlib.sha256(data).hexdigest()}  {name}\n"

        good = line("a", b"1") + line("b", b"2")
        self.assertEqual(check_vectors.sums_problems({**files, "SHA256SUMS": good.encode()}), [])
        for listing, problem in (
                (line("a", b"1"), "lists b 0 times"),
                (good + line("a", b"1"), "lists a 2 times"),
                (good + line("c", b"3"), "names c, which is not a file"),
                (line("a", b"x") + line("b", b"2"), "a does not match"),
                (good + "not a line\n", "is not a hash")):
            with self.subTest(problem=problem):
                problems = check_vectors.sums_problems({**files, "SHA256SUMS": listing.encode()})
                self.assertTrue(any(problem in found for found in problems), problems)


class Headers(unittest.TestCase):
    """vector-testing-9: every JSON vector file opens with the header, and the reader fails on
    a missing field."""

    def test_every_json_vector_file_opens_with_the_header(self):
        self.assertEqual(check_vectors.header_problems(check_vectors.load(VECTORS)), [])

    def test_the_reader_fails_on_each_missing_header_field(self):
        document = json.loads((VECTORS / "positive.json").read_text())
        document["cases"] = document["cases"][:1]
        vector_files.read(json.dumps(document))
        for field in vector_files.HEADER:
            with self.subTest(field=field):
                cut = {key: value for key, value in document.items() if key != field}
                if field == "format_version":
                    # Without the field a file is a kat.json layout, which has no header
                    # rule; the checker still reports it.
                    self.assertIn("no format_version", vector_files.header_problems(cut))
                    continue
                with self.assertRaisesRegex(vector_files.FormatError, f"no {field}"):
                    vector_files.read(json.dumps(cut))

    def test_the_reader_fails_on_a_header_after_the_cases(self):
        document = json.loads((VECTORS / "hash_roles.json").read_text())
        moved = {key: value for key, value in document.items() if key != "source"}
        moved["source"] = document["source"]
        with self.assertRaisesRegex(vector_files.FormatError, "follows a list"):
            vector_files.read(json.dumps(moved))

    def test_the_reader_fails_on_an_unknown_format_version(self):
        document = json.loads((VECTORS / "hash_roles.json").read_text())
        for version in (2, -1, "1", True):
            with self.subTest(version=version):
                with self.assertRaises(vector_files.FormatError):
                    vector_files.read(json.dumps({**document, "format_version": version}))

    def test_the_generator_and_the_reader_agree_on_the_version(self):
        self.assertEqual(generate_zip_vectors.FORMAT_VERSION, vector_files.FORMAT_VERSION)


class Migration(unittest.TestCase):
    """vector-testing-10: the reader maps the layouts before and after bonsai#49 to one K."""

    def test_both_layouts_give_the_same_secret(self):
        before, after = vector_files.read(BEFORE_49), vector_files.read(AFTER_49)
        self.assertEqual((before["format_version"], after["format_version"]), (0, 0))
        self.assertEqual(before["cases"][0]["secret"], after["cases"][0]["secret"])
        self.assertEqual(len(before["cases"][0]["secret"]), 40)
        current = vector_files.read((VECTORS / "kat.json").read_bytes())
        fixture = next(case for case in current["cases"]
                       if case["name"] == "fixture-key-message-130")
        self.assertEqual(fixture["secret"], before["cases"][0]["secret"])
        self.assertEqual(fixture["public_key"], before["cases"][0]["public_key"])
        self.assertEqual(fixture["pk_seed"], before["cases"][0]["pk_seed"])

    def test_the_old_names_are_not_read_in_version_1(self):
        document = json.loads((VECTORS / "positive.json").read_text())
        case = dict(document["cases"][0])
        secret = case.pop("secret")
        case.update(sk_seed=secret[:40], sk_prf=secret[40:])
        document["cases"] = [case]
        with self.assertRaisesRegex(vector_files.FormatError, "version 0 only"):
            vector_files.read(json.dumps(document))


class Generator(unittest.TestCase):
    """vector-testing-12: the generator imports nothing from the crate or the rest of host/,
    and two runs write the same files."""

    def test_the_generator_imports_the_standard_library_and_itself(self):
        own = {Path(name).stem for name in generate_zip_vectors.GENERATOR_FILES}
        for name in generate_zip_vectors.GENERATOR_FILES:
            with self.subTest(file=name):
                imported = set()
                for node in ast.walk(ast.parse((ROOT / name).read_text())):
                    if isinstance(node, ast.Import):
                        imported |= {alias.name.split(".")[0] for alias in node.names}
                    elif isinstance(node, ast.ImportFrom):
                        imported.add(node.module.split(".")[0])
                outside = imported - own - set(sys.stdlib_module_names)
                self.assertEqual(outside, set())
                self.assertNotIn("subprocess", imported)

    @unittest.skipUnless(SCHEDULED, "scheduled: set BONSAI_SCHEDULED=1")
    def test_two_runs_write_identical_files(self):
        outputs = []
        with tempfile.TemporaryDirectory() as folder:
            for workers in (2, 8):
                out = Path(folder) / str(workers)
                subprocess.run([sys.executable, ROOT / "host" / "generate_zip_vectors.py",
                                "--out", out, "--workers", str(workers)], check=True)
                outputs.append(check_vectors.load(out))
        self.assertEqual(outputs[0], outputs[1])
        self.assertEqual(outputs[0], check_vectors.load(VECTORS))


def flipped(name):
    """A copy of vectors/ with one byte of one signature changed in `name`."""
    folder = Path(tempfile.mkdtemp())
    files = check_vectors.load(VECTORS)
    if name.endswith(".json"):
        document = files[name].decode()
        first = json.loads(document)["cases"][0]["signature"]
        changed = first[:100] + ("0" if first[100] != "0" else "1") + first[101:]
        assert document.count(first) == 1
        files[name] = document.replace(first, changed).encode()
    else:
        data = bytearray(files[name])
        data[100] ^= 1
        files[name] = bytes(data)
    for file, data in files.items():
        (folder / file).write_bytes(data)
    return folder


class NegativeControl(unittest.TestCase):
    """vector-testing-13: every vector checker fails on a copy of the files with one byte of
    one signature changed. The header check reads no signature, so it is not one of them."""

    TARGETS = ("positive.json", "kat.json", "130.sig")
    # The test modules that read each file.
    MODULES = {"positive.json": (test_vector_files,),
               "kat.json": (test_reference, test_vectors),
               "130.sig": (test_reference, test_vectors)}

    def test_the_checkers_pass_the_files_as_they_are(self):
        files = check_vectors.load(VECTORS)
        self.assertEqual(check_vectors.verdict_problems(files), [])
        self.assertEqual(check_vectors.sums_problems(files), [])
        self.assertEqual(check_vector_change.check(files, files), [])

    def test_every_checker_fails_on_a_changed_signature(self):
        original = check_vectors.load(VECTORS)
        crate = check_vectors.crate_verifier()
        for target in self.TARGETS:
            folder = flipped(target)
            files = check_vectors.load(folder)
            with self.subTest(target=target, checker="verdicts"):
                self.assertTrue(check_vectors.verdict_problems(files))
                if crate:
                    problems = check_vectors.verdict_problems(files, crate)
                    self.assertTrue(any(": crate " in problem for problem in problems))
            with self.subTest(target=target, checker="sums"):
                self.assertTrue(check_vectors.sums_problems(files))
            with self.subTest(target=target, checker="change guard"):
                self.assertTrue(check_vector_change.check(original, files))
            for module in self.MODULES[target]:
                with self.subTest(target=target, checker=module.__name__):
                    self.assertGreater(run_tests(module, folder), 0)

    @unittest.skipUnless(SCHEDULED, "scheduled: set BONSAI_SCHEDULED=1")
    def test_the_generator_check_fails_on_a_changed_signature(self):
        folder = flipped("positive.json")
        code = subprocess.run([sys.executable, ROOT / "host" / "generate_zip_vectors.py",
                               "--check", "--out", folder]).returncode
        self.assertEqual(code, 1)


if __name__ == "__main__":
    unittest.main()
