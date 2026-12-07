"""The clean-room reference against the vectors, the documents and the crate.

Fast tests run in CI. Set BONSAI_SCHEDULED=1 for the slow ones, and
BONSAI_RELEASE_0_3_0_VECTORS to the vectors/ directory of zpq-blake2-160 0.3.0 for the release
check.
"""
import ast
import json
import os
import re
import subprocess
import tempfile
import tomllib
import unittest
from pathlib import Path

import generate_vectors
import generate_zip_vectors
import reference as ref
import verify as host_verify

ROOT = Path(__file__).resolve().parents[1]
VECTORS = ROOT / "vectors"
SCHEDULED = os.environ.get("BONSAI_SCHEDULED") == "1"
RELEASE_0_3_0 = os.environ.get("BONSAI_RELEASE_0_3_0_VECTORS")

# The signature ZIP (valar-bonsai-draft ccab55b9), "Parameters": paramHash.
ZIP_PARAM_HASH = ("8c3d4d624b3141230979eac28fa52c798daaaf3c01e75f24ff2ff9c24becaf39"
                  "6d4439e0cc028c3da2d2f9523d31e76cf5342011da26fae838790323e945e459")


def kat():
    return json.loads((VECTORS / "kat.json").read_text())


def table_of(kat_json):
    return ref.TABLES[kat_json["hash_table"]["name"]]


def fields(case):
    return tuple(bytes.fromhex(case[k]) for k in ("public_key", "message", "signature"))


def crate_verifier():
    """The crate's `verify` binary: BONSAI_VERIFY_BIN, or the one `cargo test` built."""
    named = os.environ.get("BONSAI_VERIFY_BIN")
    candidates = [Path(named)] if named else [ROOT / "target" / profile / "verify"
                                              for profile in ("debug", "release")]
    return next((path for path in candidates if path.is_file()), None)


def crate_verdicts(binary, triples):
    """The crate binary's exit code for each (public key, message, signature)."""
    codes = []
    with tempfile.TemporaryDirectory() as folder:
        paths = [Path(folder) / name for name in ("pk", "msg", "sig")]
        for triple in triples:
            for path, data in zip(paths, triple):
                path.write_bytes(data)
            codes.append(subprocess.run([binary, *paths], capture_output=True, timeout=10).returncode)
    return codes


class ReferenceVerifier(unittest.TestCase):
    """scheme-testing-1: the reference decides every vector as labelled."""

    def test_every_case_as_labelled(self):
        cases = kat()["cases"]
        table = table_of(kat())
        self.assertTrue(any(case["valid"] for case in cases))
        self.assertTrue(any(not case["valid"] for case in cases))
        for case in cases:
            with self.subTest(case=case["name"]):
                self.assertEqual(ref.verify(table, *fields(case)), case["valid"])

    def test_fixtures(self):
        table = table_of(kat())
        key = (VECTORS / "pk.bin").read_bytes()
        for number in range(130, 140):
            with self.subTest(number=number):
                self.assertTrue(ref.verify(table, key, (VECTORS / f"{number}.msg").read_bytes(),
                                           (VECTORS / f"{number}.sig").read_bytes()))

    def test_vectors_fail_under_the_other_parent_hash(self):
        """A signature from one Bonsai revision must fail under the other, so that silently
        mixing 0.3.0 and 0.4.0 shows."""
        data = kat()
        other = next(t for t in ref.TABLES.values() if t is not table_of(data))
        self.assertNotEqual(ref.parameter_block(other), ref.parameter_block(table_of(data)))
        for case in data["cases"]:
            if case["valid"]:
                with self.subTest(case=case["name"]):
                    self.assertFalse(ref.verify(other, *fields(case)))
                    if "secret" in case:
                        mode = {"regular": ref.REGULAR, "custody": ref.HIGH_VOLUME}[case["mode"]]
                        seeds = ref.derive_secrets(other, bytes.fromhex(case["secret"]), mode)
                        self.assertNotIn(seeds[0].hex(), (case["derived_sk_seed"],
                                                          case["derived_sk_prf"]))


class Reasons(unittest.TestCase):
    """scheme-testing-53: every case names the check that decides it, and the reference and
    host/verify.py report that check."""

    def test_every_case_names_its_check(self):
        data = kat()
        table = table_of(data)
        for case in data["cases"]:
            with self.subTest(case=case["name"]):
                triple = fields(case)
                self.assertEqual(ref.verify_reason(table, *triple)[1], case["reason"])
                self.assertEqual(host_verify.verify_detailed(*triple)[1], case["reason"])
                self.assertEqual(case["valid"], case["reason"] == "ok")

    def test_the_set_covers_every_check(self):
        reasons = {case["reason"] for case in kat()["cases"]}
        expected = {"ok", "pk-length", "sig-length", "root-mismatch"}
        for layer in range(ref.LAYERS):
            expected |= {f"layer{layer}-digit-hash-top-bit", f"layer{layer}-digit-hash-digit-sum"}
        self.assertEqual(reasons, expected)
        names = {case["name"]: case for case in kat()["cases"]}
        self.assertEqual(len(names["public-key-one-byte-long"]["public_key"]), 2 * 41)
        reground = [case for name, case in names.items() if name.startswith("reground-")]
        self.assertGreaterEqual(len(reground), 12)
        self.assertTrue(all(case["reason"] == "root-mismatch" for case in reground))


class HighCounters(unittest.TestCase):
    """scheme-testing-54: key-holder signatures with high counters verify, and reversing the
    counter bytes breaks them."""

    def test_high_counters_verify_and_reversed_bytes_reject(self):
        data = kat()
        table = table_of(data)
        cases = [case for case in data["cases"] if case["name"].startswith("counter-at-least-")]
        self.assertEqual(len(cases), len(generate_vectors.HIGH_COUNTERS))
        for case, (layer, start) in zip(cases, generate_vectors.HIGH_COUNTERS):
            with self.subTest(case=case["name"]):
                key, message, signature = fields(case)
                trace = {}
                self.assertTrue(ref.verify_reason(table, key, message, signature, trace)[0])
                at = ref.layer_offset(layer)
                counter = int.from_bytes(signature[at:at + 4], "big")
                tree, leaf = ref.positions(trace["position"])[layer]
                value = bytes.fromhex(trace["layers"][layer - 1]["root"] if layer
                                      else trace["fors_public_key"])
                hashes = ref.Hashes(table, key[:ref.N])
                self.assertEqual(ref.smallest_counter(hashes, layer, tree, leaf, value,
                                                      start=start)[0], counter)
                reversed_ = signature[:at] + signature[at:at + 4][::-1] + signature[at + 4:]
                self.assertFalse(ref.verify(table, key, message, reversed_))
                self.assertFalse(host_verify.verify(key, message, reversed_))


class Documents(unittest.TestCase):
    """Each table's parameter block hashes to the constant its document publishes."""

    def test_signature_zip_table(self):
        block = ref.parameter_block(ref.SIGNATURE_ZIP)
        self.assertEqual(len(block), 167)
        self.assertEqual(ref.parameter_hash(ref.SIGNATURE_ZIP).hex(), ZIP_PARAM_HASH)

    def test_parents_blake2s_table(self):
        block = ref.parameter_block(ref.PARENTS_BLAKE2S)
        self.assertEqual(len(block), 182)
        self.assertEqual(block[-15:], b"\x00\x00\x00\x0bBLAKE2s-256")
        spec = (ROOT / "docs" / "spec.md").read_text()
        published = re.search(r"BLAKE2b-512\(P\) is `([0-9a-f]{128})`", spec).group(1)
        self.assertEqual(ref.parameter_hash(ref.PARENTS_BLAKE2S).hex(), published)

    def test_tables_differ_only_in_the_parent_hash(self):
        zip_roles = ref.SIGNATURE_ZIP.roles()
        main_roles = ref.PARENTS_BLAKE2S.roles()
        changed = {role for role in zip_roles if zip_roles[role] != main_roles[role]}
        self.assertEqual(changed, {"parent", "parameters_name_parent"})


class HonestIntermediates(unittest.TestCase):
    """scheme-testing-2, the parts that need no tree: every recorded intermediate of an honest
    case follows from its inputs under the reference."""

    def test_every_intermediate(self):
        data = kat()
        table = table_of(data)
        honest = [case for case in data["cases"] if "secret" in case]
        self.assertEqual({case["mode"] for case in honest}, {"regular", "custody"})
        for case in honest:
            with self.subTest(case=case["name"]):
                public_key, message, signature = fields(case)
                secret, pk_seed = bytes.fromhex(case["secret"]), bytes.fromhex(case["pk_seed"])
                mode = {"regular": ref.REGULAR, "custody": ref.HIGH_VOLUME}[case["mode"]]
                sk_seed, sk_prf = ref.derive_secrets(table, secret, mode)
                self.assertEqual((sk_seed.hex(), sk_prf.hex()),
                                 (case["derived_sk_seed"], case["derived_sk_prf"]))
                self.assertEqual(public_key[:ref.N], pk_seed)

                def position(counter):
                    value = ref.randomizer(table, sk_prf, pk_seed, message, counter)
                    return value, ref.split_digest(
                        ref.message_digest(table, value, public_key, message))[1]

                counter = case["randomizer_counter"]
                value, chosen = position(counter)
                self.assertEqual(value, signature[:ref.N])
                if mode == ref.HIGH_VOLUME:
                    self.assertEqual(counter, 0)
                else:
                    self.assertEqual(chosen & ref.REGULAR_POSITION_MASK, 0)
                    self.assertTrue(all(position(c)[1] & ref.REGULAR_POSITION_MASK
                                        for c in range(counter)))

                trace = {}
                self.assertEqual(ref.verify_reason(table, public_key, message, signature, trace),
                                 (True, "ok"))
                self.assertEqual(trace["fors_indices"], case["fors_leaves"])
                self.assertEqual(trace["position"], case["hypertree_index"])
                self.assertEqual(trace["fors_public_key"], case["fors_public_key"])
                self.assertEqual([layer["counter"] for layer in trace["layers"]],
                                 case["one_time_counters"])
                self.assertEqual([layer["root"] for layer in trace["layers"]], case["layer_roots"])
                if mode == ref.REGULAR:
                    expected = []
                    for layer, (tree, _) in enumerate(ref.positions(trace["position"])):
                        for height in range(ref.LIVE_HEIGHTS[layer], ref.HEIGHTS[layer]):
                            node = ref.address(layer, tree, ref.TREE, 0, height, 1)
                            expected.append(
                                ref.derived_sibling(table, sk_prf, pk_seed, node).hex())
                    self.assertEqual(expected, case["omitted_siblings"])


class Provenance(unittest.TestCase):
    """scheme-testing-51: kat.json names the reference and the table that wrote it."""

    def test_kat_json_records_the_generator(self):
        data = kat()
        table = table_of(data)
        self.assertEqual(data["hash_table"], {"name": table.name, "source": table.source,
                                              **table.roles()})
        self.assertEqual(data["parameter_block"], ref.parameter_block(table).hex())
        self.assertEqual(data["parameter_block_blake2b"], ref.parameter_hash(table).hex())
        version = tomllib.loads((ROOT / "Cargo.toml").read_text())["package"]["version"]
        self.assertEqual(data["crate_version"], version)
        self.assertEqual(data["generator"], {
            name: generate_vectors.git_blob(ROOT / name)
            for name in generate_vectors.GENERATOR_FILES})

    def test_the_generator_imports_nothing_from_the_crate(self):
        """vector-testing-12: the reference and the generator use the standard library and
        each other only."""
        allowed = {"argparse", "dataclasses", "hashlib", "json", "struct", "sys", "tempfile",
                   "tomllib", "concurrent", "pathlib", "reference"}
        for name in generate_vectors.GENERATOR_FILES:
            tree = ast.parse((ROOT / name).read_text())
            imported = set()
            for node in ast.walk(tree):
                if isinstance(node, ast.Import):
                    imported |= {alias.name.split(".")[0] for alias in node.names}
                elif isinstance(node, ast.ImportFrom):
                    imported.add(node.module.split(".")[0])
            with self.subTest(file=name):
                self.assertLessEqual(imported, allowed)


@unittest.skipUnless(SCHEDULED, "scheduled: set BONSAI_SCHEDULED=1")
class Regeneration(unittest.TestCase):
    """scheme-testing-2 and vector-testing-1: the reference signer reproduces every file under
    vectors/ byte for byte, high-volume keys included."""

    def test_the_generator_reproduces_every_file(self):
        data = kat()
        files = generate_zip_vectors.generate(data["hash_table"]["name"], data["crate_version"],
                                              None)
        self.assertEqual(sorted(files), sorted(path.name for path in VECTORS.iterdir()))
        for name, contents in files.items():
            with self.subTest(file=name):
                self.assertEqual(contents, (VECTORS / name).read_bytes())


@unittest.skipUnless(RELEASE_0_3_0, "release gate: set BONSAI_RELEASE_0_3_0_VECTORS")
class Release030(unittest.TestCase):
    """scheme-testing-3 and -61, against the published zpq-blake2-160 0.3.0 vectors."""

    def setUp(self):
        self.released = Path(RELEASE_0_3_0)
        self.kat = json.loads((self.released / "kat.json").read_text())

    def test_the_signature_zip_table_reproduces_0_3_0(self):
        """Switching only the parent-hash entry reproduces the 0.3.0 files."""
        files = generate_vectors.generate(ref.SIGNATURE_ZIP.name, "0.3.0", None)
        released = sorted(path.name for path in self.released.iterdir())
        # 0.3.0 predates ledger-bench.txt; kat.json is compared by value below.
        for name in released:
            if name != "kat.json":
                with self.subTest(file=name):
                    self.assertEqual(files[name], (self.released / name).read_bytes())
        ours = json.loads(files["kat.json"])
        for key in ("scheme", "key_label", "parameter_block", "parameter_block_blake2b"):
            self.assertEqual(ours[key], self.kat[key])
        mine = {case["name"]: case for case in ours["cases"]}
        for theirs in self.kat["cases"]:
            theirs = dict(theirs)
            if "sk_seed" in theirs:
                # Before bonsai#49 the two key-generation inputs had their own fields.
                theirs["secret"] = theirs.pop("sk_seed") + theirs.pop("sk_prf")
            with self.subTest(case=theirs["name"]):
                self.assertEqual({key: mine[theirs["name"]][key] for key in theirs}, theirs)

    def test_main_rejects_every_0_3_0_signature(self):
        """scheme-testing-61: the main verifier rejects 0.3.0 signatures, the same inputs give
        another public key, and the CHANGELOG says recovery does not carry over."""
        binary = crate_verifier()
        if binary is None:
            self.skipTest("build the crate's verify binary first")
        valid = [fields(case) for case in self.kat["cases"] if case["valid"]]
        self.assertTrue(all(code == 1 for code in crate_verdicts(binary, valid)))
        self.assertNotEqual((self.released / "pk.bin").read_bytes(),
                            (VECTORS / "pk.bin").read_bytes())
        changelog = (ROOT / "CHANGELOG.md").read_text()
        self.assertIn("Restore 0.3.0 keys with the original implementation", changelog)


if __name__ == "__main__":
    unittest.main()
