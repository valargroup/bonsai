"""The ZIP vector files positive.json, negative.json and hash_roles.json against the clean-room
reference, the project's Python verifier and hashlib.

vector-testing-1 to -6 and -31. The full regeneration, which reproduces every byte, is the
scheduled Regeneration test in test_reference.py.
"""
import hashlib
import json
import unittest
from pathlib import Path

import reference as ref
import vector_files
import verify as host_verify

VECTORS = Path(__file__).resolve().parents[1] / "vectors"
BASE = "regular-32-byte-message"
HIGH_STARTS = (1 << 8, 1 << 16, 1 << 24, 1 << 31, 0xFFFF_0000)
MODES = {"regular": ref.REGULAR, "custody": ref.HIGH_VOLUME}

# The protocol ZIP (valargroup/zips 04b9a6c1, "Signed message"): len || ctx for format 0 and
# scheme 1, copied from its table.
SPEND_PREFIXES = {
    "mainnet": "13" "5a434153482f50512f4f55542f6d61696e" "00" "01",
    "testnet": "13" "5a434153482f50512f4f55542f74657374" "00" "01",
    "regtest": "16" "5a434153482f50512f4f55542f72656774657374" "00" "01",
}


def read(name):
    return vector_files.read((VECTORS / name).read_bytes())


def table_of(contents):
    return ref.TABLES[contents["header"]["hash_table"]["name"]]


def by_name(contents):
    return {case["name"]: case for case in contents["cases"]}


def triple(case):
    return case["public_key"], case["message"], case["signature"]


def one_time_public_key(hashes, sk_seed, layer, tree, leaf):
    """ZIP "Key generation", one-time keys, from SK.seed without building a tree."""
    ends = []
    for index in range(ref.CHAINS):
        value = hashes.f(ref.address(layer, tree, ref.WOTS_SECRET, leaf, index), sk_seed)
        ends.append(hashes.chain(layer, tree, leaf, index, value, 0, ref.STEPS))
    return hashes.chain_ends(ref.address(layer, tree, ref.WOTS_PUBLIC_KEY, leaf), b"".join(ends))


class Intermediates(unittest.TestCase):
    """vector-testing-1: every honest positive records the ZIP intermediates, and the reference
    reproduces each one from K, S, mode and the message."""

    def test_every_intermediate_of_every_honest_case(self):
        contents = read("positive.json")
        table = table_of(contents)
        honest = [case for case in contents["cases"] if case["honest"]]
        self.assertEqual({case["mode"] for case in honest}, set(MODES))
        for case in honest:
            with self.subTest(case=case["name"]):
                self.check(table, case)

    def check(self, table, case):
        public_key, message, signature = triple(case)
        mode, secret, pk_seed = MODES[case["mode"]], case["secret"], case["pk_seed"]
        self.assertEqual(public_key[:ref.N], pk_seed)
        sk_seed, sk_prf = ref.derive_secrets(table, secret, mode)
        self.assertEqual((case["derived_sk_seed"], case["derived_sk_prf"]),
                         (sk_seed.hex(), sk_prf.hex()))

        # Signing step 1: every candidate up to the first a signer of this mode takes.
        candidates = case["randomizer_candidates"]
        self.assertEqual(len(candidates), case["randomizer_counter"] + 1)
        for counter, (value, position) in enumerate(candidates):
            expected = ref.randomizer(table, sk_prf, pk_seed, message, counter)
            digest = ref.message_digest(table, expected, public_key, message)
            self.assertEqual((value, position),
                             (expected.hex(), ref.split_digest(digest)[1]), counter)
            qualifies = mode == ref.HIGH_VOLUME or position & ref.REGULAR_POSITION_MASK == 0
            self.assertEqual(qualifies, counter == case["randomizer_counter"], counter)
        randomizer = bytes.fromhex(case["randomizer"])
        self.assertEqual(randomizer, signature[:ref.N])
        self.assertEqual(case["first_stage"],
                         ref.first_stage(table, randomizer, public_key, message).hex())
        digest = ref.message_digest(table, randomizer, public_key, message)
        self.assertEqual(case["digest"], digest.hex())
        indices, position = ref.split_digest(digest)
        self.assertEqual((case["fors_indices"], case["position"]), (indices, position))

        # Signing step 2: FORS secrets, leaves, roots and public key.
        hashes = ref.Hashes(table, pk_seed)
        tree, leaf = ref.positions(position)[0]
        roots = []
        for t, index in enumerate(indices):
            x = (t << ref.FORS_HEIGHT) + index
            secret_value = hashes.f(ref.address(0, tree, ref.FORS_SECRET, leaf, 0, x), sk_seed)
            at = ref.N + t * ref.FORS_PROOF_BYTES
            self.assertEqual(signature[at:at + ref.N], secret_value)
            self.assertEqual(case["fors_secrets"][t], secret_value.hex())
            node = hashes.f(ref.address(0, tree, ref.FORS_NODE, leaf, 0, x), secret_value)
            self.assertEqual(case["fors_leaf_nodes"][t], node.hex())
            path = [signature[at + ref.N * (j + 1):at + ref.N * (j + 2)]
                    for j in range(ref.FORS_HEIGHT)]
            roots.append(hashes.root_from_path(
                node, x, path, lambda height, i: ref.address(0, tree, ref.FORS_NODE, leaf,
                                                             height, i)))
        self.assertEqual(case["fors_roots"], [root.hex() for root in roots])
        value = hashes.fors_roots(ref.address(0, tree, ref.FORS_ROOTS, leaf), b"".join(roots))
        self.assertEqual(case["fors_public_key"], value.hex())

        # Signing step 3, layer by layer.
        layers = case["layers"]
        self.assertEqual(len(layers), ref.LAYERS)
        for layer, ((tree, leaf), recorded) in enumerate(zip(ref.positions(position), layers)):
            self.assertEqual((recorded["layer"], recorded["tree"], recorded["leaf"]),
                             (layer, tree, leaf))
            self.assertEqual(recorded["signed_value"], value.hex())
            counter, digit_hash = ref.smallest_counter(hashes, layer, tree, leaf, value)
            self.assertEqual((recorded["counter"], recorded["digit_hash"]),
                             (counter, digit_hash.hex()))
            at = ref.layer_offset(layer)
            self.assertEqual(signature[at:at + ref.COUNTER_BYTES], ref.be32(counter))
            self.assertEqual(recorded["digits"], ref.digits_of(digit_hash))
            key = one_time_public_key(hashes, sk_seed, layer, tree, leaf)
            self.assertEqual(recorded["one_time_public_key"], key.hex())
            path_at = at + ref.WOTS_BYTES
            path = [signature[path_at + ref.N * j:path_at + ref.N * (j + 1)]
                    for j in range(ref.HEIGHTS[layer])]
            live = ref.LIVE_HEIGHTS[layer] if mode == ref.REGULAR else ref.HEIGHTS[layer]
            derived = [ref.derived_sibling(table, sk_prf, pk_seed,
                                           ref.address(layer, tree, ref.TREE, 0, height, 1))
                       for height in range(live, ref.HEIGHTS[layer])]
            self.assertEqual(recorded["derived_siblings"], [node.hex() for node in derived])
            self.assertEqual(path[live:], derived)
            value = hashes.root_from_path(
                key, leaf, path, lambda height, i: ref.address(layer, tree, ref.TREE, 0,
                                                               height, i))
            self.assertEqual(recorded["root"], value.hex())
        self.assertEqual(value, public_key[ref.N:])


class Positives(unittest.TestCase):
    """vector-testing-2, -4, -5 and -6: the positive cases cover the edges the ZIP names."""

    def setUp(self):
        self.contents = read("positive.json")
        self.table = table_of(self.contents)
        self.cases = by_name(self.contents)

    def test_every_case_verifies_under_the_reference_and_host_verify(self):
        for case in self.contents["cases"]:
            with self.subTest(case=case["name"]):
                self.assertTrue(case["valid"])
                self.assertEqual(ref.verify_reason(self.table, *triple(case)), (True, "ok"))
                self.assertEqual(host_verify.verify_detailed(*triple(case)), (True, "ok"))

    def test_message_lengths_reach_every_blake2b_block_edge(self):
        """vector-testing-2: I hashes 80 + |M| bytes and the keyed randomizer 44 + |M| bytes
        after its key block."""
        lengths = {len(case["message"]) for case in self.contents["cases"] if case["honest"]}
        self.assertTrue({0, 1} <= lengths)
        self.assertTrue({128, 129, 256, 257} <= {80 + length for length in lengths})
        self.assertTrue({128, 129} <= {44 + length for length in lengths})
        self.assertTrue({1 << 16, 1 << 20} <= lengths)
        for length in (1 << 16, 1 << 20):
            raw = json.loads((VECTORS / "positive.json").read_text())["cases"]
            stored = next(case for case in raw if case.get("message_length") == length)
            self.assertNotIn("message", stored)

    def test_spend_messages_follow_the_protocol_zip(self):
        """vector-testing-2: the 52-byte Mainnet and Testnet and 55-byte Regtest messages."""
        for network, prefix in SPEND_PREFIXES.items():
            with self.subTest(network=network):
                case = self.cases[f"regular-{network}-spend-message"]
                self.assertTrue(case["honest"])
                message = case["message"]
                self.assertEqual(len(message), {"regtest": 55}.get(network, 52))
                self.assertEqual(message[:-32].hex(), prefix)
                self.assertEqual(message[0], len(message) - 33)

    def test_high_counters_in_every_layer(self):
        """vector-testing-4: the first qualifying counter at or above each start verifies."""
        for start in HIGH_STARTS:
            for layer in range(ref.LAYERS):
                with self.subTest(start=start, layer=layer):
                    case = self.cases[f"regular-counter-at-least-{start:#x}-in-layer-{layer}"]
                    self.assertFalse(case["honest"])
                    self.assertEqual(case["rule"], {"layer": layer, "counter_at_least": start})
                    counters = self.counters(case, smallest_from={layer: start})
                    self.assertGreaterEqual(counters[layer], start)

    def test_second_counters_and_second_randomizer(self):
        """vector-testing-5: valid signatures that no signer may write."""
        for layer in range(ref.LAYERS):
            with self.subTest(layer=layer):
                case = self.cases[f"regular-second-counter-in-layer-{layer}"]
                self.assertFalse(case["honest"])
                honest = self.counters(self.cases[BASE], smallest_from={})
                counters = self.counters(case, smallest_from={layer: honest[layer] + 1})
                self.assertEqual(counters[:layer] + counters[layer + 1:],
                                 honest[:layer] + honest[layer + 1:])
        case = self.cases["regular-second-randomizer"]
        self.assertFalse(case["honest"])
        secret, pk_seed = case["secret"], case["pk_seed"]
        _, sk_prf = ref.derive_secrets(self.table, secret, ref.REGULAR)
        qualifying = []
        counter = 0
        while len(qualifying) < 2:
            value = ref.randomizer(self.table, sk_prf, pk_seed, case["message"], counter)
            digest = ref.message_digest(self.table, value, case["public_key"], case["message"])
            if ref.split_digest(digest)[1] & ref.REGULAR_POSITION_MASK == 0:
                qualifying.append(value)
            counter += 1
        self.assertEqual(case["signature"][:ref.N], qualifying[1])
        self.counters(case, smallest_from={})

    def counters(self, case, smallest_from):
        """Each layer's counter, checked to be the smallest qualifying one at or above the
        start smallest_from gives for that layer, or 0."""
        trace = {}
        self.assertEqual(ref.verify_reason(self.table, *triple(case), trace), (True, "ok"))
        hashes = ref.Hashes(self.table, case["public_key"][:ref.N])
        counters = []
        for layer, (tree, leaf) in enumerate(ref.positions(trace["position"])):
            value = bytes.fromhex(trace["layers"][layer - 1]["root"] if layer
                                  else trace["fors_public_key"])
            expected, _ = ref.smallest_counter(hashes, layer, tree, leaf, value,
                                               start=smallest_from.get(layer, 0))
            self.assertEqual(trace["layers"][layer]["counter"], expected, layer)
            counters.append(expected)
        return counters

    def test_key_and_mode_edges(self):
        """vector-testing-6."""
        for mode in MODES:
            for label, byte in (("zero", 0), ("0xff", 0xFF)):
                case = self.cases[f"{mode}-all-{label}-inputs"]
                self.assertEqual((case["mode"], case["secret"], case["pk_seed"]),
                                 (mode, bytes([byte]) * 40, bytes([byte]) * 20))
        base = self.cases[BASE]
        swapped = self.cases["regular-secret-halves-swapped"]
        self.assertEqual(swapped["secret"], base["secret"][20:] + base["secret"][:20])
        self.assertEqual(swapped["pk_seed"], base["pk_seed"])
        self.assertNotEqual(swapped["public_key"], base["public_key"])
        custody = self.cases["custody-32-byte-message"]
        self.assertEqual((custody["secret"], custody["pk_seed"], custody["message"]),
                         (base["secret"], base["pk_seed"], base["message"]))
        self.assertNotEqual(custody["public_key"], base["public_key"])
        positions = {
            "all-pruned-bits-set": lambda j: j & ref.REGULAR_POSITION_MASK
            == ref.REGULAR_POSITION_MASK,
            "inside-the-live-range": lambda j: j & ref.REGULAR_POSITION_MASK == 0,
            "top-leaf-above-65000": lambda j: j >> 16 > 65000,
        }
        for name, holds in positions.items():
            with self.subTest(position=name):
                case = self.cases[f"custody-{name}"]
                self.assertEqual((case["mode"], case["randomizer_counter"]), ("custody", 0))
                self.assertTrue(holds(case["position"]))


class Negatives(unittest.TestCase):
    """vector-testing-3, -4, -5 and -6: every negative names the first check that fails, and
    the reference and host/verify.py both report it."""

    def setUp(self):
        self.contents = read("negative.json")
        self.table = table_of(self.contents)
        self.cases = by_name(self.contents)

    def test_every_case_names_the_check_that_rejects_it(self):
        codes = {"pk-length", "sig-length", "root-mismatch"}
        for layer in range(ref.LAYERS):
            codes |= {f"layer{layer}-digit-hash-top-bit", f"layer{layer}-digit-hash-digit-sum"}
        self.assertEqual({case["reason"] for case in self.contents["cases"]}, codes)
        for case in self.contents["cases"]:
            with self.subTest(case=case["name"]):
                self.assertFalse(case["valid"])
                self.assertEqual(ref.verify_reason(self.table, *triple(case)),
                                 (False, case["reason"]))
                self.assertEqual(host_verify.verify_detailed(*triple(case)),
                                 (False, case["reason"]))

    def test_two_fifths_reach_the_root_comparison(self):
        cases = self.contents["cases"]
        root = [case for case in cases if case["reason"] == "root-mismatch"]
        self.assertGreaterEqual(5 * len(root), 2 * len(cases))
        reground = [case for case in cases if case["name"].endswith("-reground")]
        self.assertGreaterEqual(len(reground), 30)
        self.assertTrue(all(case["reason"] == "root-mismatch" for case in reground))

    def test_reversed_counter_bytes(self):
        """vector-testing-4: each high-counter signature with one layer's counter bytes
        reversed."""
        positives = by_name(read("positive.json"))
        for start in HIGH_STARTS:
            for layer in range(ref.LAYERS):
                name = f"regular-counter-at-least-{start:#x}-in-layer-{layer}"
                with self.subTest(case=name):
                    case, source = self.cases[f"{name}-reversed"], positives[name]
                    at = ref.layer_offset(layer)
                    original = source["signature"]
                    self.assertEqual(case["signature"], original[:at]
                                     + original[at:at + 4][::-1] + original[at + 4:])
                    self.assertNotEqual(case["signature"], original)

    def test_digit_rules_with_matching_chains(self):
        """vector-testing-5: the nine signer-made digit-hash violations. Each layer's chain
        values match the bent digits, so they rebuild the honest one-time public key."""
        positives = by_name(read("positive.json"))
        base = positives[BASE]
        rules = {"digit-sum-231": (0, 231), "digit-sum-233": (0, 233),
                 "top-bit-set-sum-232": (1, 232)}
        for layer in range(ref.LAYERS):
            for rule, (top, total) in rules.items():
                with self.subTest(layer=layer, rule=rule):
                    case = self.cases[f"layer{layer}-{rule}"]
                    self.assertEqual(case["public_key"], base["public_key"])
                    self.assertEqual(case["reason"], f"layer{layer}-digit-hash-"
                                     + ("top-bit" if top else "digit-sum"))
                    recorded = base["layers"][layer]
                    value = bytes.fromhex(recorded["signed_value"])
                    tree, leaf = recorded["tree"], recorded["leaf"]
                    at = ref.layer_offset(layer)
                    counter = int.from_bytes(case["signature"][at:at + 4], "big")
                    hashes = ref.Hashes(self.table, case["public_key"][:ref.N])
                    digit_hash = hashes.digit_hash(layer, tree, leaf, value, counter)
                    digits = ref.digits_of(digit_hash)
                    self.assertEqual((ref.bits(digit_hash, 0, 1), sum(digits)), (top, total))
                    ends = []
                    for index, digit in enumerate(digits):
                        chain_at = at + 4 + ref.N * index
                        ends.append(hashes.chain(layer, tree, leaf, index,
                                                 case["signature"][chain_at:chain_at + ref.N],
                                                 digit, ref.STEPS))
                    key = hashes.chain_ends(ref.address(layer, tree, ref.WOTS_PUBLIC_KEY, leaf),
                                            b"".join(ends))
                    self.assertEqual(key.hex(), recorded["one_time_public_key"])

    def test_signatures_do_not_verify_under_the_other_mode(self):
        """vector-testing-6: one secret and public seed in both modes give unrelated keys."""
        positives = by_name(read("positive.json"))
        regular, custody = positives[BASE], positives["custody-32-byte-message"]
        under_custody = self.cases["regular-signature-under-the-custody-key"]
        self.assertEqual(triple(under_custody), (custody["public_key"], regular["message"],
                                                 regular["signature"]))
        under_regular = self.cases["custody-signature-under-the-regular-key"]
        self.assertEqual(triple(under_regular), (regular["public_key"], custody["message"],
                                                 custody["signature"]))


class HashRoles(unittest.TestCase):
    """vector-testing-31: each hash call of the ZIP's hash table, recomputed with hashlib and
    with the reference."""

    FUNCTIONS = {"BLAKE2s-256": hashlib.blake2s, "BLAKE2b-512": hashlib.blake2b}
    # The ZIP's hash table: which table entry each role uses.
    TABLE_ENTRY = {"F": "f", "H": "parent", "T18": "fors_roots", "T53": "chain_ends",
                   "digit": "digit", "I": "message", "D": "message", "P": "parameters",
                   "secret seed": "keyed", "randomizer": "keyed", "derived sibling": "keyed"}

    def setUp(self):
        self.contents = read("hash_roles.json")
        self.table = table_of(self.contents)
        self.entries = self.contents["entries"]

    def test_every_role_is_present(self):
        self.assertEqual({entry["role"] for entry in self.entries}, set(self.TABLE_ENTRY))

    def test_hashlib_gives_every_output(self):
        roles = self.contents["header"]["hash_table"]
        for entry in self.entries:
            with self.subTest(entry=entry["name"]):
                data = bytes.fromhex(entry["input"])
                self.assertEqual(data, b"".join(bytes.fromhex(value)
                                                for _, value in entry["parts"]))
                self.assertEqual(entry["input_bytes"], len(data))
                self.assertEqual(entry["function"], roles[self.TABLE_ENTRY[entry["role"]]])
                function = self.FUNCTIONS[entry["function"]]
                key = bytes.fromhex(entry["key"]) if "key" in entry else b""
                digest = function(data, key=key).digest()
                self.assertEqual(entry["output"], digest.hex())
                if "first20" in entry:
                    self.assertEqual(entry["first20"], digest[:ref.N].hex())

    def test_block_edges(self):
        lengths = {role: {entry["input_bytes"] for entry in self.entries if entry["role"] == role}
                   for role in self.TABLE_ENTRY}
        self.assertTrue({127, 128, 129, 255, 256, 257} <= lengths["I"])
        self.assertTrue({128, 129, 256, 257} <= lengths["randomizer"])
        self.assertEqual(lengths["D"], {128})
        self.assertEqual(lengths["P"], {len(ref.parameter_block(self.table))})

    def test_the_reference_gives_every_output(self):
        table = self.table
        for entry in self.entries:
            with self.subTest(entry=entry["name"]):
                parts = [bytes.fromhex(value) for _, value in entry["parts"]]
                expected = bytes.fromhex(entry.get("first20", entry["output"]))
                key = bytes.fromhex(entry.get("key", ""))
                self.assertEqual(self.reference(table, entry["role"], parts, key), expected)

    @staticmethod
    def reference(table, role, parts, key):
        if role == "I":
            return ref.first_stage(table, parts[1], parts[2], parts[3])
        if role == "D":
            return ref.unkeyed(table.message, b"".join(parts))
        if role == "P":
            assert parts == [ref.parameter_block(table)]
            return ref.parameter_hash(table)
        if role == "secret seed":
            return ref.derive_secrets(table, key, parts[1][0])[parts[2][0]]
        if role == "randomizer":
            return ref.randomizer(table, key, parts[0], parts[2], int.from_bytes(parts[3], "big"))
        if role == "derived sibling":
            return ref.derived_sibling(table, key, parts[0], parts[2])
        if role == "digit":
            label, seed, node_address, value, counter = parts
            layer, tree = node_address[0], int.from_bytes(node_address[1:9], "big")
            leaf = int.from_bytes(node_address[10:14], "big")
            return ref.Hashes(table, seed).digit_hash(layer, tree, leaf, value,
                                                      int.from_bytes(counter, "big"))
        hashes = ref.Hashes(table, parts[0])
        node_address = parts[2]
        if role == "F":
            return hashes.f(node_address, parts[3])
        if role == "H":
            return hashes.parent(node_address, parts[3], parts[4])
        if role == "T18":
            return hashes.fors_roots(node_address, parts[3])
        return hashes.chain_ends(node_address, parts[3])


if __name__ == "__main__":
    unittest.main()
