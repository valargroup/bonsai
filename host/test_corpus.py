"""scheme-testing-4: the crate's `verify` binary, host/verify.py and the clean-room reference
give the expected verdict on every case of a seeded corpus.

The corpus holds every kat.json case and, for one regular and one high-volume signature, edits
at the wire-format boundaries, seeded edits inside each section, edits whose counters are
reground so they reach the root comparison, constant fills, prefixes and suffixes. Every edit
of a valid signature must be rejected. BONSAI_SCHEDULED=1 adds 3,000 more seeded edits.
"""
import hashlib
import json
import os
import unittest
from pathlib import Path

import reference as ref
from test_reference import SCHEDULED, crate_verdicts, crate_verifier, fields, table_of
from verify import verify as host_verify

VECTORS = Path(__file__).resolve().parents[1] / "vectors"

# Field boundaries of the signature encoding: R, the FORS proofs, then per layer the counter,
# the chain values and the path.
BOUNDARY_OFFSETS = (0, 19, 20, 40, 3979, 3980, 3983, 3984, 5043, 5044, 5203, 5204, 6267, 6268,
                    6427, 6428, 7491, 7492, 7811)


def sections():
    out = [(0, ref.N)]
    out += [(ref.N + t * ref.FORS_PROOF_BYTES, ref.N + (t + 1) * ref.FORS_PROOF_BYTES)
            for t in range(ref.FORS_TREES)]
    for layer, height in enumerate(ref.HEIGHTS):
        start = ref.layer_offset(layer)
        out += [(start, start + ref.COUNTER_BYTES), (start + ref.COUNTER_BYTES,
                                                     start + ref.WOTS_BYTES),
                (start + ref.WOTS_BYTES, start + ref.WOTS_BYTES + height * ref.N)]
    return out


class Rng:
    """Seeded choices from SHAKE-256, the same on every Python version."""

    def __init__(self, seed):
        self.data, self.at = hashlib.shake_256(seed).digest(1 << 20), 0

    def below(self, bound):
        value = int.from_bytes(self.data[self.at:self.at + 4], "big") % bound
        self.at += 4
        return value


def flip(data, at, bit=None):
    changed = bytearray(data)
    changed[at] ^= 1 << (at % 8 if bit is None else bit)
    return bytes(changed)


def corpus(table, rounds):
    """(name, (public key, message, signature), expected verdict)."""
    data = json.loads((VECTORS / "kat.json").read_text())
    for case in data["cases"]:
        yield case["name"], fields(case), case["valid"]
    honest = {case["mode"]: fields(case) for case in data["cases"] if "secret" in case}
    rng = Rng(b"ZPQ-B2SB-160 verifier corpus")
    for profile in ("regular", "custody"):
        key, message, signature = honest[profile]
        for at in BOUNDARY_OFFSETS:
            yield f"{profile}-byte-{at}", (key, message, flip(signature, at)), False
        for start, end in sections():
            at = rng.below(end - start) + start
            yield f"{profile}-seeded-{at}", (key, message, flip(signature, at, rng.below(8))), False
        # An edit in the FORS part and in each layer's chains, with every counter above it
        # reground, so that only the root comparison rejects it.
        reground_at = (ref.N, ref.layer_offset(1) + 4)
        if rounds:
            reground_at += (ref.layer_offset(0) + 4, ref.layer_offset(2) + 4)
        for at in reground_at:
            reground, reason = ref.regrind(table, key, message, flip(signature, at))
            assert reason == "root-mismatch", reason
            yield f"{profile}-reground-{at}", (key, message, reground), False
        for fill in (0x00, 0x01, 0x7F, 0x80, 0xFF):
            yield f"{profile}-fill-{fill}", (key, message, bytes([fill]) * ref.SIGNATURE_BYTES), False
        for length in (0, 1, ref.N, ref.layer_offset(0), ref.SIGNATURE_BYTES - 1):
            yield f"{profile}-prefix-{length}", (key, message, signature[:length]), False
        yield f"{profile}-suffix", (key, message, signature + b"\0"), False
        yield f"{profile}-message-suffix", (key, message + b"\0", signature), False
        yield f"{profile}-key-prefix", (key[:-1], message, signature), False
        yield f"{profile}-key-suffix", (key + b"\0", message, signature), False
        for _ in range(rounds):
            start, end = sections()[rng.below(len(sections()))]
            at = rng.below(end - start) + start
            yield f"{profile}-round-{at}", (key, message, flip(signature, at, rng.below(8))), False


class Corpus(unittest.TestCase):
    rounds = 0

    def test_three_verifiers_give_the_expected_verdict(self):
        table = table_of(json.loads((VECTORS / "kat.json").read_text()))
        cases = list(corpus(table, self.rounds))
        self.assertGreaterEqual(len(cases), 150)
        for name, triple, expected in cases:
            with self.subTest(case=name):
                self.assertEqual(ref.verify(table, *triple), expected, "reference")
                self.assertEqual(host_verify(*triple), expected, "host/verify.py")
        binary = crate_verifier()
        if binary is None:
            self.skipTest("the crate's verify binary is not built: run cargo test first")
        codes = crate_verdicts(binary, [triple for _, triple, _ in cases])
        for (name, _, expected), code in zip(cases, codes):
            with self.subTest(case=name):
                self.assertEqual(code, 0 if expected else 1, "the crate's verify binary")


@unittest.skipUnless(SCHEDULED, "scheduled: set BONSAI_SCHEDULED=1")
class ScheduledCorpus(Corpus):
    rounds = 1500


if __name__ == "__main__":
    unittest.main()
