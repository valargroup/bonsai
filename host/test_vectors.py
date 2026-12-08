import hashlib
import json
import struct
import unittest
from pathlib import Path

from verify import (DIGEST_LABEL, FORS_TREES, FORS_HEIGHT, HEIGHTS, MESSAGE_LABEL, WOTS_BYTES,
                    WOTS_CHAINS, WOTS_COUNTER_BYTES, WOTS_DIGIT_SUM, WOTS_LABEL, NODE_BYTES, address,
                    message_digest, message_hash, verify, wots_digits)

VECTORS = Path(__file__).resolve().parents[1] / "vectors"

# Signer parameters that a verifier does not need, written out again from the specification.
GRIND_BITS = 0
# Live heights the parameter block binds, top first like HEIGHTS: the smallest top live height and the
# live height of each lower layer in a key that prunes.
PRUNED_LIVE_HEIGHTS = (9, 8, 7)
PRUNING_SIZES = range(9, 17)
HIGH_VOLUME = 16
WOTS_DIGIT_BITS = 3
WOTS_LEADING_ZERO_BITS = 1
PRUNED_NODE_LABEL = b"ZPQ-B2SB-160/pruned-node/v1"
KEY_LABEL = b"ZPQ-B2SB-160/key/v1"


def live_heights(b):
    """Built height of each layer, top first, for pruning size b."""
    return HEIGHTS if b == HIGH_VOLUME else (b, *PRUNED_LIVE_HEIGHTS[1:])


def position_mask(b):
    """Position bits a key of pruning size b leaves zero, as the specification writes the mask."""
    return (((1 << (16 - b)) - 1) << (18 + b)) | (0x0_0002_0180 if b < HIGH_VOLUME else 0)


def parameter_block():
    """The block that key derivation hashes, built from the specification's table."""
    def integer(value):
        return struct.pack(">I", value)

    layers = b"".join(integer(full) + integer(live)
                      for full, live in zip(reversed(HEIGHTS), reversed(PRUNED_LIVE_HEIGHTS)))
    return (b"".join(map(integer, (NODE_BYTES, FORS_TREES, FORS_HEIGHT, GRIND_BITS, len(HEIGHTS))))
            + layers
            + b"".join(map(integer, (WOTS_DIGIT_BITS, WOTS_CHAINS, WOTS_DIGIT_SUM, WOTS_LEADING_ZERO_BITS,
                                     WOTS_COUNTER_BYTES)))
            + b"".join(integer(len(label)) + label
                       for label in (MESSAGE_LABEL, DIGEST_LABEL, WOTS_LABEL, PRUNED_NODE_LABEL, b"BLAKE2s-256")))


def derive_secret(secret, b, role):
    """SK.seed (role 0) or SK.prf (role 1) from the 40-byte secret and the pruning size b."""
    assert b in PRUNING_SIZES
    message = KEY_LABEL + bytes([b, role]) + hashlib.blake2b(parameter_block()).digest()
    return hashlib.blake2b(message, key=secret, digest_size=64).digest()[:NODE_BYTES]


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
        for rule in ("signature-for-another-message", "high-volume-high-position", "pruning-size-12", "pruned-sibling-changed",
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
        self.assertGreaterEqual(len(honest), 6)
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

    def test_key_derivation_follows_the_specification(self):
        kat = json.loads((VECTORS / "kat.json").read_text())
        self.assertEqual(kat["scheme"], "ZPQ-B2SB-160")
        block = parameter_block()
        self.assertEqual(len(block), 182)
        self.assertEqual(block.hex(), kat["parameter_block"])
        self.assertEqual(hashlib.blake2b(block).hexdigest(), kat["parameter_block_blake2b"])
        self.assertEqual(KEY_LABEL.decode(), kat["key_label"])
        derived = [case for case in kat["cases"] if "derived_sk_seed" in case]
        self.assertEqual({case["pruning_size"] for case in derived}, {9, 12, 16})
        for case in derived:
            b = case["pruning_size"]
            with self.subTest(case=case["name"]):
                secret = bytes.fromhex(case["secret"])
                self.assertEqual(len(secret), 40)
                for role, expected in enumerate(("derived_sk_seed", "derived_sk_prf")):
                    self.assertEqual(derive_secret(secret, b, role).hex(), case[expected])

    def test_pruned_nodes_follow_the_specification(self):
        cases = json.loads((VECTORS / "kat.json").read_text())["cases"]
        for case in cases:
            b = case.get("pruning_size")
            if b is None:
                continue
            if b == HIGH_VOLUME:
                self.assertNotIn("omitted_siblings", case)
                continue
            pk = bytes.fromhex(case["public_key"])
            secret = bytes.fromhex(case["secret"])
            prf = derive_secret(secret, b, 1)
            expected = []
            position = case["hypertree_index"]
            self.assertEqual(position & position_mask(b), 0)
            signature = bytes.fromhex(case["signature"])
            offset = NODE_BYTES * (1 + FORS_TREES * (1 + FORS_HEIGHT))
            for layer, (live, full) in enumerate(zip(reversed(live_heights(b)), reversed(HEIGHTS))):
                position >>= full
                offset += WOTS_BYTES
                for height in range(live, full):
                    node_address = address(layer, position, 2, 0, height, 1)
                    transcript = pk[:NODE_BYTES] + PRUNED_NODE_LABEL + node_address
                    sibling = hashlib.blake2b(transcript, key=prf, digest_size=64).digest()[:NODE_BYTES]
                    start = offset + height * NODE_BYTES
                    self.assertEqual(signature[start:start + NODE_BYTES], sibling)
                    expected.append(sibling.hex())
                offset += full * NODE_BYTES
            self.assertEqual(expected, case["omitted_siblings"])

    def test_randomizers_follow_the_specification(self):
        """Each honest randomizer is keyed BLAKE2b over its recorded counter, and that counter is the first
        one whose position the key's pruning size lets it sign."""
        cases = json.loads((VECTORS / "kat.json").read_text())["cases"]
        honest = [case for case in cases if "randomizer_counter" in case]
        self.assertEqual({case["pruning_size"] for case in honest}, {9, 12, 16})
        for case in honest:
            pk, message, signature, secret = (bytes.fromhex(case[k]) for k in (
                "public_key", "message", "signature", "secret"))
            b = case["pruning_size"]
            prf = derive_secret(secret, b, 1)
            def randomizer(counter):
                transcript = pk[:NODE_BYTES] + MESSAGE_LABEL + message + counter.to_bytes(4, "big")
                return hashlib.blake2b(transcript, key=prf, digest_size=64).digest()[:NODE_BYTES]

            def position(counter):
                return message_digest(randomizer(counter), pk, message) & ((1 << sum(HEIGHTS)) - 1)

            counter = case["randomizer_counter"]
            with self.subTest(case=case["name"]):
                self.assertEqual(randomizer(counter), signature[:NODE_BYTES])
                self.assertEqual(position(counter), case["hypertree_index"])
                self.assertEqual(position(counter) & position_mask(b), 0)
                self.assertTrue(all(position(c) & position_mask(b) for c in range(counter)))
                if b == HIGH_VOLUME:
                    self.assertEqual(counter, 0)

    def test_position_masks(self):
        """The mask formula against the bit layout of the live heights: at each layer, the leaf bits from its
        live height up to its full height."""
        for b in PRUNING_SIZES:
            expected, shift = 0, 0
            for live, full in zip(reversed(live_heights(b)), reversed(HEIGHTS)):
                expected |= ((1 << (full - live)) - 1) << (shift + live)
                shift += full
            with self.subTest(b=b):
                self.assertEqual(position_mask(b), expected)
        # Seven top bits, the middle layer's top bit and the bottom layer's top two bits at size 9.
        self.assertEqual(position_mask(9), 0x3_F802_0180)
        self.assertEqual(position_mask(12), 0x3_C002_0180)
        self.assertEqual(position_mask(15), 0x2_0002_0180)
        self.assertEqual(position_mask(16), 0)

    def test_empty_message_digest_layout(self):
        pk = bytes(range(40))
        randomizer = bytes(range(20))
        first = b"ZPQ-B2SB-160/FORS/v1" + randomizer + pk
        second = b"ZPQ-B2SB-160/DGST/v1" + randomizer + pk[:20] + hashlib.blake2b(first).digest() + bytes(4)
        self.assertEqual((len(first), len(second)), (80, 128))
        self.assertEqual(message_hash(randomizer, pk, b""), hashlib.blake2b(second).digest())
