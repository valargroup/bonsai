import hashlib
import json
import struct
import unittest
from concurrent.futures import ProcessPoolExecutor
from itertools import repeat
from pathlib import Path

from verify import (DIGEST_LABEL, FORS_TREES, FORS_HEIGHT, HEIGHTS, MESSAGE_LABEL, WOTS_BYTES,
                    WOTS_CHAINS, WOTS_COUNTER_BYTES, WOTS_DIGIT_SUM, NODE_BYTES, address,
                    chain, message_digest, message_hash, tree_hashes, verify, wots_digits)

VECTORS = Path(__file__).resolve().parents[1] / "vectors"

# Signer parameters that a verifier does not need, written out again from the specification.
GRIND_BITS = 0
LIVE_HEIGHTS = (9, 7, 7)  # Top first, like HEIGHTS.
WOTS_DIGIT_BITS = 3
WOTS_LEADING_ZERO_BITS = 1
PRUNED_NODE_LABEL = b"ZPQ-B2SB-160/pruned-node/v1"
KEY_LABEL = b"ZPQ-B2SB-160/key/v2"
PRUNED_POSITION_BITS = 0xFE008080  # Position bits that select an omitted subtree of a regular key.


def parameter_block():
    """The block that key derivation hashes, built from the specification's table."""
    def integer(value):
        return struct.pack(">I", value)

    layers = b"".join(integer(full) + integer(live)
                      for full, live in zip(reversed(HEIGHTS), reversed(LIVE_HEIGHTS)))
    return (b"".join(map(integer, (NODE_BYTES, FORS_TREES, FORS_HEIGHT, GRIND_BITS, len(HEIGHTS))))
            + layers
            + b"".join(map(integer, (WOTS_DIGIT_BITS, WOTS_CHAINS, WOTS_DIGIT_SUM, WOTS_LEADING_ZERO_BITS,
                                     WOTS_COUNTER_BYTES)))
            + b"".join(integer(len(label)) + label
                       for label in (MESSAGE_LABEL, DIGEST_LABEL, PRUNED_NODE_LABEL, b"BLAKE2s-256")))


def derive_secret(secret, mode, role):
    """SK.seed (role 0), SK.prf (role 1) or the public seed S (role 2) from the 40-byte secret.
    Regular mode is 0, custody 1."""
    message = KEY_LABEL + bytes([mode, role]) + hashlib.blake2b(parameter_block()).digest()
    return hashlib.blake2b(message, key=secret, digest_size=64).digest()[:NODE_BYTES]


def derived_sibling(sk_prf, seed, layer, tree, level):
    """The derived right sibling at `level` of a regular key's tree."""
    transcript = seed + PRUNED_NODE_LABEL + address(layer, tree, 2, 0, level, 1)
    return hashlib.blake2b(transcript, key=sk_prf, digest_size=64).digest()[:NODE_BYTES]


def top_leaves(sk_seed, seed, start, end):
    """One-time public keys `start` to `end - 1` of the top tree, from SK.seed and the public
    seed. It takes bytes, not hash functions, so that worker processes can run it."""
    hash256, hash512 = tree_hashes(seed)
    layer = len(HEIGHTS) - 1

    def leaf(index):
        ends = (chain(hash256, layer, 0, index, i,
                      hash256(address(layer, 0, 5, index, i), sk_seed), 0, 7)
                for i in range(WOTS_CHAINS))
        return hash512(address(layer, 0, 1, index), b"".join(ends))

    return [leaf(index) for index in range(start, end)]


def top_subtree_root(hash256, leaves):
    """The node of the top tree above `leaves`, which start at leaf 0."""
    layer, nodes = len(HEIGHTS) - 1, leaves
    for level in range(1, len(leaves).bit_length()):
        nodes = [hash256(address(layer, 0, 2, 0, level, i), nodes[2 * i] + nodes[2 * i + 1])
                 for i in range(len(nodes) // 2)]
    return nodes[0]


def regular_public_key(secret):
    """A regular key's public key from its secret, built as section 4 of the specification
    describes: the 512 live top leaves, then the seven derived right siblings above them."""
    sk_seed, sk_prf, seed = (derive_secret(secret, 0, role) for role in range(3))
    hash256, _ = tree_hashes(seed)
    layer, height, live = len(HEIGHTS) - 1, HEIGHTS[0], LIVE_HEIGHTS[0]
    node = top_subtree_root(hash256, top_leaves(sk_seed, seed, 0, 1 << live))
    for level in range(live, height):
        sibling = derived_sibling(sk_prf, seed, layer, 0, level)
        node = hash256(address(layer, 0, 2, 0, level + 1, 0), node + sibling)
    return seed + node


def custody_public_key(secret):
    """A custody key's public key from its secret: the root of all 65,536 top leaves, built in
    batches across processes."""
    sk_seed, _, seed = (derive_secret(secret, 1, role) for role in range(3))
    hash256, _ = tree_hashes(seed)
    leaves, batch = 1 << HEIGHTS[0], 1 << 10
    starts = range(0, leaves, batch)
    with ProcessPoolExecutor() as pool:
        batches = pool.map(top_leaves, repeat(sk_seed), repeat(seed), starts,
                           (start + batch for start in starts))
        return seed + top_subtree_root(hash256, [leaf for part in batches for leaf in part])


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
        for rule in ("signature-for-another-message", "custody-high-position", "pruned-sibling-changed",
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
            hash256, _ = tree_hashes(bytes.fromhex(case["public_key"])[:NODE_BYTES])
            signed = [case["fors_public_key"], *case["layer_roots"][:-1]]
            index = case["hypertree_index"]
            for layer, height in enumerate(reversed(HEIGHTS)):
                tree, leaf = divmod(index, 1 << height)
                index = tree
                node = bytes.fromhex(signed[layer])

                def qualifies(counter):
                    digits = wots_digits(hash256, layer, tree, leaf, node, counter.to_bytes(4, "big"))
                    return digits is not None and sum(digits) == WOTS_DIGIT_SUM

                counter = case["one_time_counters"][layer]
                with self.subTest(case=case["name"], layer=layer):
                    self.assertTrue(qualifies(counter))
                    self.assertFalse(any(qualifies(c) for c in range(counter)))

    def test_key_derivation_follows_the_specification(self):
        kat = json.loads((VECTORS / "kat.json").read_text())
        self.assertEqual(kat["scheme"], "ZPQ-B2SB-160")
        block = parameter_block()
        self.assertEqual(len(block), 158)
        self.assertEqual(block.hex(), kat["parameter_block"])
        self.assertEqual(hashlib.blake2b(block).hexdigest(), kat["parameter_block_blake2b"])
        self.assertEqual(KEY_LABEL.decode(), kat["key_label"])
        derived = [case for case in kat["cases"] if "derived_sk_seed" in case]
        self.assertEqual({case["mode"] for case in derived}, {"regular", "custody"})
        for case in derived:
            mode = {"regular": 0, "custody": 1}[case["mode"]]
            with self.subTest(case=case["name"]):
                secret = bytes.fromhex(case["secret"])
                self.assertEqual(len(secret), 2 * NODE_BYTES)
                for role, expected in enumerate(("derived_sk_seed", "derived_sk_prf",
                                                 "derived_pk_seed")):
                    self.assertEqual(derive_secret(secret, mode, role).hex(), case[expected])
                # The public key starts with the derived public seed: no input supplies it.
                self.assertEqual(derive_secret(secret, mode, 2).hex(), case["public_key"][:40])
                self.assertNotIn("pk_seed", case)

    def test_each_mode_derives_its_own_public_seed(self):
        """The same secret gives each mode its own public seed."""
        cases = json.loads((VECTORS / "kat.json").read_text())["cases"]
        inputs = {case["secret"]: set() for case in cases if "secret" in case}
        for case in cases:
            if "secret" in case:
                inputs[case["secret"]].add((case["mode"], case["public_key"][:40]))
        both = [modes for modes in inputs.values()
                if {mode for mode, _ in modes} == {"regular", "custody"}]
        self.assertTrue(both)
        for modes in both:
            self.assertEqual(len({seed for _, seed in modes}), 2)

    def test_regular_public_keys_follow_the_specification(self):
        """Rebuilds every regular public key in the vectors from its secret alone."""
        cases = json.loads((VECTORS / "kat.json").read_text())["cases"]
        keys = {case["secret"]: case["public_key"]
                for case in cases if case.get("mode") == "regular"}
        self.assertEqual(len(keys), 3)
        for secret, public_key in keys.items():
            with self.subTest(secret=secret):
                self.assertEqual(regular_public_key(bytes.fromhex(secret)).hex(), public_key)

    def test_custody_public_keys_follow_the_specification(self):
        """Rebuilds every custody public key in the vectors from its secret alone. Its secret
        also has regular cases, so this checks both modes of one secret."""
        cases = json.loads((VECTORS / "kat.json").read_text())["cases"]
        keys = {case["secret"]: case["public_key"]
                for case in cases if case.get("mode") == "custody"}
        self.assertEqual(len(keys), 1)
        for secret, public_key in keys.items():
            with self.subTest(secret=secret):
                self.assertEqual(custody_public_key(bytes.fromhex(secret)).hex(), public_key)

    def test_pruned_nodes_follow_the_specification(self):
        cases = json.loads((VECTORS / "kat.json").read_text())["cases"]
        for case in cases:
            if case.get("mode") != "regular":
                continue
            pk, message, secret = (bytes.fromhex(case[k]) for k in ("public_key", "message", "secret"))
            prf = derive_secret(secret, 0, 1)
            expected = []
            position = case["hypertree_index"]
            self.assertEqual(position & PRUNED_POSITION_BITS, 0)
            signature = bytes.fromhex(case["signature"])
            offset = NODE_BYTES * (1 + FORS_TREES * (1 + FORS_HEIGHT))
            for layer, (live, full) in enumerate(zip(reversed(LIVE_HEIGHTS), reversed(HEIGHTS))):
                position >>= full
                offset += WOTS_BYTES
                for height in range(live, full):
                    sibling = derived_sibling(prf, pk[:NODE_BYTES], layer, position, height)
                    start = offset + height * NODE_BYTES
                    self.assertEqual(signature[start:start + NODE_BYTES], sibling)
                    expected.append(sibling.hex())
                offset += full * NODE_BYTES
            self.assertEqual(expected, case["omitted_siblings"])

    def test_randomizers_follow_the_specification(self):
        """Each honest randomizer is keyed BLAKE2b over its recorded counter, and that counter is the first
        one whose position the key can sign: zero for custody, the first live position otherwise."""
        cases = json.loads((VECTORS / "kat.json").read_text())["cases"]
        honest = [case for case in cases if "randomizer_counter" in case]
        self.assertEqual({case["mode"] for case in honest}, {"regular", "custody"})
        for case in honest:
            pk, message, signature, secret = (bytes.fromhex(case[k]) for k in (
                "public_key", "message", "signature", "secret"))
            mode = {"regular": 0, "custody": 1}[case["mode"]]
            prf = derive_secret(secret, mode, 1)
            def randomizer(counter):
                transcript = pk[:NODE_BYTES] + MESSAGE_LABEL + message + counter.to_bytes(4, "big")
                return hashlib.blake2b(transcript, key=prf, digest_size=64).digest()[:NODE_BYTES]

            def position(counter):
                return message_digest(randomizer(counter), pk, message) & 0xFFFFFFFF

            counter = case["randomizer_counter"]
            with self.subTest(case=case["name"]):
                self.assertEqual(randomizer(counter), signature[:NODE_BYTES])
                self.assertEqual(position(counter), case["hypertree_index"])
                if mode == 1:
                    self.assertEqual(counter, 0)
                else:
                    self.assertEqual(position(counter) & PRUNED_POSITION_BITS, 0)
                    self.assertTrue(all(position(c) & PRUNED_POSITION_BITS for c in range(counter)))

    def test_empty_message_digest_layout(self):
        pk = bytes(range(40))
        randomizer = bytes(range(20))
        first = b"ZPQ-B2SB-160/FORS/v1" + randomizer + pk
        second = b"ZPQ-B2SB-160/DGST/v1" + randomizer + pk[:20] + hashlib.blake2b(first).digest() + bytes(4)
        self.assertEqual((len(first), len(second)), (80, 128))
        self.assertEqual(message_hash(randomizer, pk, b""), hashlib.blake2b(second).digest())
