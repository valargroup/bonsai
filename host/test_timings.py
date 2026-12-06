"""The archived timing samples carry their provenance, and only a run that reproduces the reference
signatures counts as a measurement of the current construction."""
import contextlib
import csv
import io
import sys
import tempfile
import unittest
from pathlib import Path
from time import perf_counter
from unittest import mock

import check_ledger_timings as check
from verify import SIGNATURE_BYTES

DOCS = Path(__file__).resolve().parents[1] / "docs"
COLUMNS = ["device", "message", "setup_s", "sign_s", "signature_sha256", *check.PROVENANCE]


def samples(name):
    with (DOCS / name).open(newline="") as source:
        return list(csv.DictReader(source))


def write_run(path, status, signature_hash, extra=()):
    """One synthetic run: messages 130 through 159, then the `extra` messages, each with the hash
    that `signature_hash` gives it."""
    with path.open("w", newline="") as out:
        writer = csv.writer(out)
        writer.writerow(COLUMNS)
        for message in [*check.MESSAGES, *extra]:
            writer.writerow(["Nano S+", message, "11.1", "12.5", signature_hash(message),
                             "0" * 40, "a" * 64, "1.7.0", "usb", status])


def run_check(path):
    with mock.patch.object(sys, "argv", ["check_ledger_timings.py", str(path)]):
        with contextlib.redirect_stdout(io.StringIO()):
            return check.main()


class ArchivedSamples(unittest.TestCase):
    def test_every_archived_row_carries_its_provenance(self):
        for name in ("custody-timings.csv", "hardware-timings.csv", "ledger-timings.csv"):
            rows = samples(name)
            self.assertTrue(rows, name)
            for line, row in enumerate(rows, 2):
                for column in check.PROVENANCE:
                    self.assertTrue(row.get(column), f"{name} line {line} lacks {column}")
                self.assertIn(row["status"], check.STATUSES, f"{name} line {line}")

    def test_a_ledger_run_is_current_only_if_it_reproduces_the_reference(self):
        hashes = check.reference_hashes()
        for run in check.read_runs(DOCS / "ledger-timings.csv"):
            current = run[0]["status"] == "current"
            self.assertEqual(current, check.reproduces(run, hashes) == len(run), run[0])

    def test_the_measured_ledger_builds_are_historical(self):
        # The 7,860-byte build of December 2 and the December 4 build before the v1 labels.
        builds = {"a3746593ab5810418d4bed620473bd83a0674d3f58a11fe2ce68333d7e6195fe",
                  "24df0550e274097f279097caf31a42aaa3b948950b3e25f23c7838c8dc0efb27",
                  "63b81177e38d2d8779054533ec7921b01f44e7faa669acd10f1e4b0569d1d64a"}
        hashes = check.reference_hashes()
        runs = [run for run in check.read_runs(DOCS / "ledger-timings.csv")
                if run[0]["app_hash"] in builds]
        self.assertEqual(len(runs), 3)
        for run in runs:
            self.assertEqual(run[0]["status"], "historical")
            self.assertEqual(check.reproduces(run, hashes), 0)

    def test_custody_rows_of_another_signature_size_are_historical(self):
        rows = samples("custody-timings.csv")
        self.assertTrue(any(row["signature_bytes"] != str(SIGNATURE_BYTES) for row in rows))
        for row in rows:
            if row["signature_bytes"] != str(SIGNATURE_BYTES):
                self.assertEqual(row["status"], "historical", row)

    def test_earlier_profile_rows_are_historical(self):
        self.assertEqual({row["status"] for row in samples("hardware-timings.csv")},
                         {"historical"})


class LedgerTimingCheck(unittest.TestCase):
    def setUp(self):
        directory = tempfile.TemporaryDirectory()
        self.addCleanup(directory.cleanup)
        self.path = Path(directory.name) / "run.csv"
        self.hashes = check.reference_hashes()

    def test_a_current_run_that_reproduces_the_reference_passes(self):
        write_run(self.path, "current", self.hashes.get)
        self.assertEqual(run_check(self.path), 0)

    def test_one_different_signature_fails_a_current_run(self):
        write_run(self.path, "current",
                  lambda message: "0" * 64 if message == "159" else self.hashes[message])
        self.assertEqual(run_check(self.path), 1)

    def test_a_historical_run_never_passes(self):
        write_run(self.path, "historical", self.hashes.get)
        self.assertEqual(run_check(self.path), 1)

    def test_a_named_vector_counts_by_its_checked_in_hash(self):
        # A run may also sign a checked-in vector by name, such as a spend message. Its reference
        # is the vector's line in SHA256SUMS.
        sums = self.path.with_name("SHA256SUMS")
        sums.write_text(check.SUMS.read_text() + f"{'c' * 64}  spend-test.sig\n")
        with mock.patch.object(check, "SUMS", sums):
            hashes = check.reference_hashes()
            write_run(self.path, "current", hashes.get, extra=["spend-test"])
            self.assertEqual(run_check(self.path), 0)
            write_run(self.path, "current",
                      lambda message: "d" * 64 if message == "spend-test" else hashes[message],
                      extra=["spend-test"])
            self.assertEqual(run_check(self.path), 1)

    def test_a_message_without_a_reference_fails_a_current_run(self):
        write_run(self.path, "current", lambda message: self.hashes.get(message, "e" * 64),
                  extra=["unknown"])
        self.assertEqual(run_check(self.path), 1)

    def test_samples_without_provenance_are_rejected(self):
        with self.path.open("w", newline="") as out:
            writer = csv.writer(out)
            writer.writerow(COLUMNS[:5])
            for message in check.MESSAGES:
                writer.writerow(["Nano S+", message, "11.1", "12.5", self.hashes[message]])
        with self.assertRaisesRegex(ValueError, "provenance"):
            check.read_runs(self.path)

    def test_an_empty_provenance_field_is_rejected(self):
        write_run(self.path, "current", self.hashes.get)
        self.path.write_text(self.path.read_text().replace(",1.7.0,", ",,", 1))
        with self.assertRaisesRegex(ValueError, "empty provenance"):
            check.read_runs(self.path)

    def test_a_run_missing_a_message_is_rejected(self):
        write_run(self.path, "current", self.hashes.get)
        lines = self.path.read_text().splitlines(keepends=True)
        self.path.write_text("".join(lines[:-1]))
        with self.assertRaisesRegex(ValueError, "130 through 159"):
            check.read_runs(self.path)


class MeasuredRun(unittest.TestCase):
    def test_measure_ledger_records_the_provenance_that_the_check_requires(self):
        import measure_ledger
        vectors = measure_ledger.VECTORS
        # The checked-in signatures, keyed by message number and by message bytes. The stand-in
        # device returns no signature for any other message.
        signatures = {}
        for path in vectors.glob("*.sig"):
            signatures[path.with_suffix(".msg").read_bytes()] = path.read_bytes()
            if path.stem.isdigit():
                signatures[int(path.stem)] = path.read_bytes()

        # Each stand-in device response arrives one second after its request.
        def setup_key(app, key_number):
            app.last_response = perf_counter() + 1
            return (vectors / "pk.bin").read_bytes(), None

        def sign(app, pk, top, cache, message):
            app.last_response = perf_counter() + 1
            return signatures.get(message, b"")

        with tempfile.TemporaryDirectory() as directory:
            output = Path(directory) / "run.csv"
            argv = ["measure_ledger.py", "--emulator-port", "1", "--app-hash", "b" * 64,
                    str(output)]
            with mock.patch.multiple(measure_ledger, setup_key=setup_key, sign=sign,
                                     SpeculosTransport=mock.DEFAULT), \
                    mock.patch.object(sys, "argv", argv), \
                    contextlib.redirect_stdout(io.StringIO()):
                measure_ledger.main()
            [run] = check.read_runs(output)
            self.assertEqual(run_check(output), 1)
        first = run[0]
        self.assertRegex(first["revision"], "^[0-9a-f]{40}(-dirty)?$")
        self.assertEqual((first["app_hash"], first["os_version"], first["transport"],
                          first["status"]), ("b" * 64, "speculos", "speculos", "current"))
        # The stand-in device reproduces only the signatures checked in under vectors/.
        self.assertEqual(check.reproduces(run, check.reference_hashes()),
                         len(list(vectors.glob("*.sig"))))


if __name__ == "__main__":
    unittest.main()
