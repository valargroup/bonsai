import hmac
import json
import unittest
from pathlib import Path

from verify import (FORS_TREES, FORS_HEIGHT, HEIGHTS, WOTS_BYTES, WOTS_DIGIT_SUM, NODE_BYTES, address,
                    binding_digest, verify, wots_digits)

VECTORS = Path(__file__).resolve().parents[1] / "vectors"


class Vectors(unittest.TestCase):
    def test_fixture_signatures(self):
        key = (VECTORS / "pk.bin").read_bytes()
        for i in range(130, 140):
            with self.subTest(i=i):
                self.assertTrue(verify(key, (VECTORS / f"{i}.msg").read_bytes(),
                                       (VECTORS / f"{i}.sig").read_bytes()))

    def test_labelled_cases(self):
        """Agree with the Rust reference on every case, valid or not."""
        cases = json.loads((VECTORS / "kat.json").read_text())["cases"]
        self.assertTrue(any(case["valid"] for case in cases))
        self.assertTrue(any(not case["valid"] for case in cases))
        # Keep the boundary cases in the published vector set.
        for rule in ("wrong-inner-message", "custody-high-position", "pruned-sibling-changed",
                     "high-bit-bottom", "high-bit-middle", "high-bit-top",
                     *(f"digit-sum-wrong-in-layer-{n}" for n in range(3)),
                     "second-counter-in-layer-0"):
            self.assertIn(rule, [case["name"] for case in cases])
        for case in cases:
            with self.subTest(case=case["name"]):
                accepted = verify(*(bytes.fromhex(case[field])
                                    for field in ("public_key", "message", "signature")))
                self.assertEqual(accepted, case["valid"])

    def test_honest_counters_are_the_smallest(self):
        """Signers must use the smallest qualifying counter. Verifiers do not check it."""
        cases = json.loads((VECTORS / "kat.json").read_text())["cases"]
        honest = [case for case in cases if "one_time_counters" in case]
        self.assertGreaterEqual(len(honest), 5)
        for case in honest:
            pk_seed = bytes.fromhex(case["pk_seed"])
            signed = [case["fors_public_key"], *case["layer_roots"][:-1]]
            index = case["hypertree_index"]
            for layer, height in enumerate(reversed(HEIGHTS)):
                tree, leaf = divmod(index, 1 << height)
                index = tree
                node = bytes.fromhex(signed[layer])

                def qualifies(counter):
                    digits = wots_digits(pk_seed, layer, tree, leaf, node, counter.to_bytes(4, "big"))
                    return digits is not None and sum(digits) == WOTS_DIGIT_SUM

                counter = case["one_time_counters"][layer]
                with self.subTest(case=case["name"], layer=layer):
                    self.assertTrue(qualifies(counter))
                    self.assertFalse(any(qualifies(c) for c in range(counter)))

    def test_pruned_nodes_follow_the_specification(self):
        cases = json.loads((VECTORS / "kat.json").read_text())["cases"]
        for case in cases:
            if case.get("mode") != "regular":
                continue
            pk, message, raw_prf = (bytes.fromhex(case[k]) for k in ("public_key", "message", "sk_prf"))
            self.assertEqual(binding_digest(pk, message).hex(), case["buff_digest"])
            prf = hmac.digest(raw_prf, b"ZPQ-SHA2-160/7860/key/v1" + bytes([0, 1]), "sha512")[:NODE_BYTES]
            expected = []
            position = case["hypertree_index"]
            self.assertEqual(position & 0xfe008080, 0)
            signature = bytes.fromhex(case["signature"])
            offset = NODE_BYTES * (1 + FORS_TREES * (1 + FORS_HEIGHT))
            for layer, (live, full) in enumerate(((7, 8), (7, 8), (9, 16))):
                position >>= full
                offset += WOTS_BYTES
                for height in range(live, full):
                    node_address = address(layer, position, 2, 0, height, 1)
                    transcript = pk[:NODE_BYTES] + b"ZPQ-SHA2-160/pruned-node/v3" + node_address
                    sibling = hmac.digest(prf, transcript, "sha512")[:NODE_BYTES]
                    start = offset + height * NODE_BYTES
                    self.assertEqual(signature[start:start + NODE_BYTES], sibling)
                    expected.append(sibling.hex())
                offset += full * NODE_BYTES
            self.assertEqual(expected, case["omitted_siblings"])
