"""scheme-testing-28 and -29: an independent checker of the signing rules and a public
auditor of one-time keys.

The fast tests use kat.json. The scheduled tests read signatures from the crate's
signing_samples example, which `cargo test` builds.
"""
import json
import os
import subprocess
import unittest
from pathlib import Path

import check_signatures
import check_signers
import reference as ref
from test_reference import SCHEDULED, fields, kat, table_of

ROOT = Path(__file__).resolve().parents[1]
HONEST = ("fixture-key-message-130", "empty-message", "32-byte-message", "long-message",
          "custody-high-position")


def cases():
    return {case["name"]: case for case in kat()["cases"]}


class Fast(unittest.TestCase):
    def test_honest_cases_follow_the_rules(self):
        table = table_of(kat())
        for name in ("empty-message", "32-byte-message"):
            case = cases()[name]
            mode = ref.HIGH_VOLUME if case["mode"] == "custody" else ref.REGULAR
            with self.subTest(case=name):
                self.assertEqual(check_signers.check(table, mode, bytes.fromhex(case["secret"]),
                                                     *fields(case)), [])

    def test_the_checker_flags_a_second_counter(self):
        case, twin = cases()["second-counter-in-layer-0"], cases()["32-byte-message"]
        violations = check_signers.check(table_of(kat()), ref.REGULAR,
                                         bytes.fromhex(twin["secret"]), *fields(case))
        self.assertEqual(len(violations), 1)
        self.assertIn("layer 0 counter", violations[0])

    def test_the_auditor_passes_honest_cases_and_flags_the_twin(self):
        honest = [fields(cases()[name]) for name in HONEST[1:3]]
        self.assertEqual(check_signatures.audit(honest), [])
        both = honest + [fields(cases()["second-counter-in-layer-0"])]
        violations = check_signatures.audit(both)
        self.assertEqual(len(violations), 2, violations)
        self.assertTrue(any("not minimal" in v for v in violations))
        self.assertTrue(any("2 digit sets" in v for v in violations))


def samples(mode, count, first=0):
    built = [ROOT / "target" / profile / "examples" / "signing_samples"
             for profile in ("release", "debug")]
    binary = os.environ.get("BONSAI_SAMPLES_BIN") or next(p for p in built if p.exists())
    out = subprocess.run([binary, mode, str(count), str(first)], check=True,
                         capture_output=True, text=True).stdout
    return [json.loads(line) for line in out.splitlines()]


@unittest.skipUnless(SCHEDULED, "scheduled: set BONSAI_SCHEDULED=1")
class Scheduled(unittest.TestCase):
    def test_64_signatures_per_profile_follow_the_rules(self):
        table = ref.PARENTS_BLAKE2S
        for mode, number in (("regular", ref.REGULAR), ("custody", ref.HIGH_VOLUME)):
            for item in samples(mode, 64):
                triple = [bytes.fromhex(item[k]) for k in ("public_key", "message", "signature")]
                with self.subTest(mode=mode, message=item["message"]):
                    self.assertEqual(check_signers.check(table, number,
                                                         bytes.fromhex(item["secret"]), *triple), [])

    def test_the_checker_flags_each_dishonest_signer(self):
        table = ref.PARENTS_BLAKE2S
        secret, seed = bytes(range(40)), bytes(range(40, 60))
        key = ref.SigningKey(table, ref.REGULAR, secret, seed)
        message = b"dishonest"
        bent = [key.sign(message, randomizer_skip=1)]
        for layer in range(ref.LAYERS):
            first = {"seen": False}

            def second(digest, first=first):
                if ref.digit_check(digest) is not None:
                    return False
                if first["seen"]:
                    return True
                first["seen"] = True
                return False
            bent.append(key.sign(message, counter_rules={layer: second}))
        for signature in bent:
            self.assertTrue(check_signers.check(table, ref.REGULAR, secret, key.public_key,
                                                message, signature))

    def test_the_auditor_finds_no_violation_with_shared_top_keys(self):
        items = samples("regular", 513)
        triples = [tuple(bytes.fromhex(item[k]) for k in ("public_key", "message", "signature"))
                   for item in items]
        tops = [check_signatures.one_time_signatures(*t)[2][:3] for t in triples]
        self.assertLess(len(set(tops)), len(tops))
        self.assertEqual(check_signatures.audit(triples), [])


if __name__ == "__main__":
    unittest.main()
