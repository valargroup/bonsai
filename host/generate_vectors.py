"""Writes every file under vectors/ from the clean-room reference in reference.py.

    python3 host/generate_vectors.py                 # rewrite vectors/ for this checkout
    python3 host/generate_vectors.py --check         # regenerate and compare, write nothing
    python3 host/generate_vectors.py --table signature-zip --out DIR

The generator imports nothing from the crate. kat.json records the hash table it used, the
crate version and the git blob IDs of the generator files, so a test can tell which reference
wrote the vectors. A change to any vector byte is a finding to review, never a routine
regeneration: the crate's tests reproduce every value here from the key inputs.
"""
import argparse
import hashlib
import json
import sys
import tempfile
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path

import reference as ref

HOST = Path(__file__).resolve().parent
ROOT = HOST.parent
GENERATOR_FILES = ("host/generate_vectors.py", "host/reference.py")
N = ref.N


# Key inputs. The Ledger fixtures restart the byte counter for each 20-byte block.
def ledger_inputs(number, roles):
    counter = number.to_bytes(4, "little")

    def byte(role, i):
        return role ^ counter[i % 4] ^ ((29 * i) & 0xFF)

    secret = bytes(byte(roles[i // N], i % N) for i in range(2 * N))
    return secret, bytes(byte(roles[2], i) for i in range(N))


def fixture_inputs(key_number):
    return ledger_inputs(key_number, [role ^ 0xC0 for role in (5, 6, 7)])


def fixture_message(number):
    """The numbered message the Ledger firmware signs."""
    return b"ZPQ-B2SB-160 fixture message no." + number.to_bytes(4, "big")


COUNTING_INPUTS = (bytes(range(2 * N)), bytes(range(2 * N, 3 * N)))
ZERO_INPUTS = (bytes(2 * N), bytes(N))


def top_bit_clear(digest):
    return ref.bits(digest, 0, ref.LEADING_ZERO_BITS) == 0


def digit_sum(digest):
    return sum(ref.digits_of(digest))


def wrong_sum(digest):
    """A clear leading bit and any digit sum but 232."""
    return top_bit_clear(digest) and digit_sum(digest) != ref.DIGIT_SUM


def high_bit(digest):
    """The leading bit set and the digits at sum 232."""
    return not top_bit_clear(digest) and digit_sum(digest) == ref.DIGIT_SUM


class SecondValid:
    """Accepts the second valid digit hash it sees, passing over the first."""

    def __init__(self):
        self.seen = False

    def __call__(self, digest):
        if ref.digit_check(digest) is not None:
            return False
        if self.seen:
            return True
        self.seen = True
        return False


def bent_rules(options):
    rules = dict(options.get("starts", {}))
    for layer, rule in options.get("rules", {}).items():
        rules[layer] = {"wrong-sum": wrong_sum, "high-bit": high_bit, "second": SecondValid()}[rule]
    return rules


# scheme-testing-54: (layer, counter) pairs; the layer signs with the first qualifying counter
# at or above the counter, so the signature uses the high counter bytes.
HIGH_COUNTERS = ((0, 1 << 8), (1, 1 << 16), (2, 1 << 24), (0, 1 << 31), (1, 0xFFFF_0000))

# scheme-testing-56: how many messages the extreme randomizer and counter searches try.
RANDOMIZER_MESSAGES = 4000
COUNTER_MESSAGES = 120


def extreme_message(kind, number):
    return f"ZPQ-B2SB-160 {kind} search message {number}".encode()


def randomizer_counts_job(job):
    """The randomizer candidate a regular key accepts for each message of a range."""
    key, numbers = job
    key = built(key)
    return [(number, key.first_randomizer(extreme_message("randomizer", number))[0])
            for number in numbers]


def counter_job(job):
    """Signs messages of a range and returns each one's signature and trace."""
    key, numbers = job
    key = built(key)
    out = []
    for number in numbers:
        trace = {}
        out.append((number, key.sign(extreme_message("counter", number), trace), trace))
    return key.public_key, out


def function_answers(table):
    """scheme-testing-55: one known answer per hash call of the ZIP's hash table, the variable
    ones at BLAKE2s and BLAKE2b block-edge input lengths."""
    seed, other = stream("function seed", N), stream("function node", 2 * N)
    hashes = ref.Hashes(table, seed)
    chain_address = ref.address(1, 0x0102, ref.CHAIN, 0x33, 52, 6)
    out = [
        {"function": "F", "pk_seed": seed.hex(), "address": chain_address.hex(),
         "value": other[:N].hex(), "output": hashes.f(chain_address, other[:N]).hex()},
    ]
    parent_address = ref.address(2, 0, ref.TREE, 0, 9, 1)
    out.append({"function": "parent", "pk_seed": seed.hex(), "address": parent_address.hex(),
                "left": other[:N].hex(), "right": other[N:].hex(),
                "output": hashes.parent(parent_address, other[:N], other[N:]).hex()})
    for count, kind, call in ((ref.FORS_TREES, ref.FORS_ROOTS, hashes.fors_roots),
                              (ref.CHAINS, ref.WOTS_PUBLIC_KEY, hashes.chain_ends)):
        nodes = stream(f"function nodes {count}", count * N)
        node_address = ref.address(0, 0x00AB_CDEF, kind, 0x7F)
        out.append({"function": f"T{count}", "pk_seed": seed.hex(), "address": node_address.hex(),
                    "nodes": nodes.hex(), "output": call(node_address, nodes).hex()})
    for layer, tree, leaf, counter in ((0, 0x00AB_CDEF, 0x7F, 0), (2, 0, 0x1FF, 0xFFFF_FFFF)):
        out.append({"function": "digit", "pk_seed": seed.hex(), "layer": layer, "tree": tree,
                    "leaf": leaf, "value": other[:N].hex(), "counter": counter,
                    "output": hashes.digit_hash(layer, tree, leaf, other[:N], counter).hex()})
    public_key = seed + other[N:]
    randomizer_value = other[:N]
    for length in (47, 48, 49, 175, 176, 177):
        message = stream(f"function message {length}", length)
        out.append({"function": "I", "randomizer": randomizer_value.hex(),
                    "public_key": public_key.hex(), "message": message.hex(),
                    "output": ref.first_stage(table, randomizer_value, public_key, message).hex()})
    out.append({"function": "D", "randomizer": randomizer_value.hex(),
                "public_key": public_key.hex(), "message": "",
                "output": ref.message_digest(table, randomizer_value, public_key, b"").hex()})
    out.append({"function": "P", "input": ref.parameter_block(table).hex(),
                "output": ref.parameter_hash(table).hex()})
    secret = stream("function secret", 2 * N)
    for mode in (ref.REGULAR, ref.HIGH_VOLUME):
        sk_seed, sk_prf = ref.derive_secrets(table, secret, mode)
        out.append({"function": "derivation", "secret": secret.hex(), "mode": mode,
                    "sk_seed": sk_seed.hex(), "sk_prf": sk_prf.hex()})
    sk_prf = stream("function prf", N)
    for length in (83, 84, 85, 211, 212, 213):
        message = stream(f"function randomizer message {length}", length)
        out.append({"function": "randomizer", "sk_prf": sk_prf.hex(), "pk_seed": seed.hex(),
                    "message": message.hex(), "counter": 0x0102_0304,
                    "output": ref.randomizer(table, sk_prf, seed, message, 0x0102_0304).hex()})
    out.append({"function": "sibling", "sk_prf": sk_prf.hex(), "pk_seed": seed.hex(),
                "address": parent_address.hex(),
                "output": ref.derived_sibling(table, sk_prf, seed, parent_address).hex()})
    return out


def built(key):
    """A built SigningKey, or its inputs (table, mode, secret, pk_seed) to build here."""
    if isinstance(key, ref.SigningKey):
        return key
    table, mode, secret, pk_seed = key
    return ref.SigningKey(ref.TABLES[table], mode, secret, pk_seed)


def signing_job(job):
    """Signs each request with one key, given as built() takes it. A request is (message,
    options); options name a rule bend for a vector generator. Returns the public key and, per
    request, the signature and the trace."""
    key, requests = job
    key = built(key)
    out = []
    for message, options in requests:
        trace = {}
        signature = key.sign(message, trace, counter_rules=bent_rules(options))
        out.append((signature, trace))
    return key.public_key, out


# scheme-testing-14: the first and last leaf of the first and last FORS tree.
FORS_EDGES = tuple((tree, leaf) for tree in (0, ref.FORS_TREES - 1)
                   for leaf in (0, (1 << ref.FORS_HEIGHT) - 1))


def fors_edge_job(key):
    """For each FORS edge, the first message whose honest digest under `key` selects that leaf
    in that tree, signed. Returns the public key and, per edge, the message, signature and
    trace."""
    key = built(key)
    found, number = {}, 0
    while len(found) < len(FORS_EDGES):
        message = b"ZPQ-B2SB-160 FORS edge message " + number.to_bytes(4, "big")
        indices, _ = ref.split_digest(key.first_randomizer(message)[2])
        for tree, leaf in FORS_EDGES:
            if indices[tree] == leaf:
                found.setdefault((tree, leaf), message)
        number += 1
    out = []
    for edge in FORS_EDGES:
        trace = {}
        signature = key.sign(found[edge], trace)
        out.append((found[edge], signature, trace))
    return key.public_key, out


def custody_message(key):
    """The first fixture message whose high-volume randomizer selects a position with bit 31
    set. A high-volume signer takes candidate 0."""
    number = 0
    while True:
        message = fixture_message(number)
        value = ref.randomizer(key.table, key.sk_prf, key.pk_seed, message, 0)
        _, position = ref.split_digest(
            ref.message_digest(key.table, value, key.public_key, message))
        if position >= 1 << 31:
            return message
        number += 1


def stream(label, count):
    """Deterministic bytes for generated inputs: SHAKE-256 of an ASCII label."""
    return hashlib.shake_256(label.encode()).digest(count)


# scheme-testing-2: message lengths at the BLAKE2b block edges of I (80 + |M| at 128 and
# 256 bytes), of the keyed randomizer (44 + |M| at 128 bytes) and beyond.
EDGE_LENGTHS = (47, 48, 49, 83, 84, 85, 175, 176, 177, 211, 212, 213, 303, 304, 305)
RANDOM_CASES = 20


def random_case(number):
    """Seeded random inputs, profile and message. Every fifth case is high-volume."""
    data = stream(f"ZPQ-B2SB-160 reference random case {number}", 2 * N + N + 2)
    length = int.from_bytes(data[3 * N:], "big") % 400
    mode = ref.HIGH_VOLUME if number % 5 == 4 else ref.REGULAR
    message = stream(f"ZPQ-B2SB-160 reference random message {number}", length)
    return (data[:2 * N], data[2 * N:3 * N]), mode, message


def edge_message(length):
    return stream(f"ZPQ-B2SB-160 reference message of {length} bytes", length)


def honest_fields(table, case, trace):
    """The intermediates an honest case records, in the order kat.json lists them."""
    secret, pk_seed = case["inputs"]
    mode = case["mode"]
    seed, prf = ref.derive_secrets(ref.TABLES[table], secret, mode)
    fields = [("mode", json.dumps("custody" if mode == ref.HIGH_VOLUME else "regular"))]
    if mode == ref.REGULAR:
        siblings = [s for layer in trace["layers"] for s in layer["derived_siblings"]]
        fields.append(("omitted_siblings", json.dumps(siblings)))
    fields += [
        ("secret", json.dumps(secret.hex())),
        ("pk_seed", json.dumps(pk_seed.hex())),
        ("derived_sk_seed", json.dumps(seed.hex())),
        ("derived_sk_prf", json.dumps(prf.hex())),
        ("randomizer_counter", str(trace["randomizer_counter"])),
        ("fors_leaves", json.dumps(trace["fors_indices"])),
        ("hypertree_index", str(trace["position"])),
        ("fors_public_key", json.dumps(trace["fors_public_key"])),
        ("one_time_counters", json.dumps([layer["counter"] for layer in trace["layers"]])),
        ("layer_roots", json.dumps([layer["root"] for layer in trace["layers"]])),
    ]
    return fields


def git_blob(path):
    """The git blob ID of a file, as `git hash-object` gives it."""
    data = path.read_bytes()
    return hashlib.sha1(b"blob %d\0" % len(data) + data).hexdigest()


def crate_version():
    import tomllib
    return tomllib.loads((ROOT / "Cargo.toml").read_text())["package"]["version"]


def kat_json(table, version, cases, signatures, functions):
    """kat.json in the layout the crate's tests read."""
    table = ref.TABLES[table]
    block = ref.parameter_block(table)
    header = [
        ("scheme", json.dumps("ZPQ-B2SB-160")),
        ("format_version", "1"),
        ("public_key_bytes", str(ref.PUBLIC_KEY_BYTES)),
        ("signature_bytes", str(ref.SIGNATURE_BYTES)),
        ("key_label", json.dumps(ref.KEY_LABEL.decode())),
        ("parameter_block", json.dumps(block.hex())),
        ("parameter_block_blake2b", json.dumps(ref.parameter_hash(table).hex())),
        ("crate_version", json.dumps(version)),
        ("source", json.dumps(table.source)),
        ("hash_table", json.dumps({"name": table.name, "source": table.source, **table.roles()})),
        ("generator", json.dumps({name: git_blob(ROOT / name) for name in GENERATOR_FILES})),
    ]
    out = "{\n" + "".join(f'  "{name}": {value},\n' for name, value in header) + '  "cases": [\n'
    for number, case in enumerate(cases):
        fields = [
            ("name", json.dumps(case["name"])),
            ("comment", json.dumps(case["comment"])),
            ("valid", "true" if case["valid"] else "false"),
            ("public_key", json.dumps(case["public_key"].hex())),
            ("message", json.dumps(case["message"].hex())),
            ("signature", json.dumps(case["signature"].hex())),
            ("reason", json.dumps(case["reason"])),
        ] + case.get("fields", [])
        body = ",\n".join(f'      "{name}": {value}' for name, value in fields)
        comma = "" if number + 1 == len(cases) else ","
        out += "    {\n" + body + "\n    }" + comma + "\n"
    out += "  ],\n  \"signatures\": [\n"
    out += ",\n".join("    " + json.dumps(entry) for entry in signatures)
    out += "\n  ],\n  \"functions\": [\n"
    out += ",\n".join("    " + json.dumps(entry) for entry in functions)
    return out + "\n  ]\n}\n"


SWAPPED_INPUTS = (COUNTING_INPUTS[0][N:] + COUNTING_INPUTS[0][:N], COUNTING_INPUTS[1])

REGROUND_COMMENT = (" Every layer's counter is then replaced by the smallest that qualifies for "
                    "the value that layer now signs, so only the root comparison rejects it.")
FIRST_WOTS = N + ref.FORS_TREES * ref.FORS_PROOF_BYTES
REGROUND_EDITS = [
    ("reground-randomizer-changed", "One bit of the randomizer changed.", 0),
    ("reground-fors-secret-changed", "One bit of the first FORS secret changed.", N),
    ("reground-fors-path-changed", "One bit of the first FORS sibling changed.", 2 * N),
    *((f"reground-chain-changed-in-layer-{layer}",
       f"One bit of the first chain value of layer {layer} changed.",
       ref.layer_offset(layer) + ref.COUNTER_BYTES) for layer in range(ref.LAYERS)),
    *((f"reground-path-changed-in-layer-{layer}",
       f"One bit of the first hypertree sibling of layer {layer} changed.",
       ref.layer_offset(layer) + ref.WOTS_BYTES) for layer in range(ref.LAYERS)),
]


def reground(table, public_key, message, signature):
    signature, reason = ref.regrind(ref.TABLES[table], public_key, message, signature)
    assert reason == "root-mismatch", reason
    return signature


def custody_position_messages(key):
    """scheme-testing-56: the first message whose high-volume position has all nine pruned
    bits set, one inside the live range and one with a top leaf above 65,000."""
    wanted = {
        "all-pruned-bits-set": lambda position: position & ref.REGULAR_POSITION_MASK
        == ref.REGULAR_POSITION_MASK,
        "inside-the-live-range": lambda position: position & ref.REGULAR_POSITION_MASK == 0,
        "top-leaf-above-65000": lambda position: position >> 16 > 65000,
    }
    found, number = {}, 0
    while len(found) < len(wanted):
        message = extreme_message("custody position", number)
        value = ref.randomizer(key.table, key.sk_prf, key.pk_seed, message, 0)
        _, position = ref.split_digest(
            ref.message_digest(key.table, value, key.public_key, message))
        for name, test in wanted.items():
            if test(position):
                found.setdefault(name, message)
        number += 1
    return [(name, found[name]) for name in wanted]


DIGIT_SUM_COMMENT = (
    "Signed with a counter whose digits do not add up to 232 in one hypertree layer (0 is the "
    "bottom layer). Every hash in the signature is consistent and it recovers the right root, "
    "so only the digit-sum rule rejects it.")
SECOND_COUNTER_COMMENT = (
    "Valid, and verifiers must accept it. Same key and message as 32-byte-message, but the "
    "bottom layer uses the second qualifying counter instead of the smallest. Signers must "
    "never produce this: together with 32-byte-message it deliberately releases a second "
    "digit set from one one-time key of a public test key.")


def generate(table, version, workers):
    """Every vector file, by name."""
    tables = ref.TABLES[table]
    message32 = bytes(range(32))
    long_message = bytes(i * 7 % 256 for i in range(300))
    ff_inputs = (b"\xff" * 2 * N, b"\xff" * N)
    randoms = [random_case(number) for number in range(RANDOM_CASES)]
    # Every regular key is built in a worker; a high-volume key is built here with its
    # 2^16 leaves spread over the pool, then sent to a worker to sign.
    regular = {
        "fixtures": fixture_inputs(0), "counting": COUNTING_INPUTS, "zero": ZERO_INPUTS,
        "ff": ff_inputs, **{f"bench-{i}": ledger_inputs(i, [9, 10, 11]) for i in range(10)},
        "swapped": SWAPPED_INPUTS,
        **{f"random-{n}": inputs for n, (inputs, mode, _) in enumerate(randoms)
           if mode == ref.REGULAR},
    }
    high_volume = {
        "counting": COUNTING_INPUTS, "zero": ZERO_INPUTS, "ff": ff_inputs,
        **{f"random-{n}": inputs for n, (inputs, mode, _) in enumerate(randoms)
           if mode == ref.HIGH_VOLUME},
    }
    bench_messages = [b"keystone pq signature benchmark "[:28] + i.to_bytes(4, "big")
                      for i in range(10)]
    requests = {
        ("regular", "fixtures"): [(fixture_message(n), {}) for n in range(130, 140)],
        ("regular", "counting"): [
            (b"", {}), (message32, {}), (b"another message", {}),
            *((message32, {"rules": {layer: "wrong-sum"}}) for layer in range(3)),
            *((message32, {"rules": {layer: "high-bit"}}) for layer in range(3)),
            (message32, {"rules": {0: "second"}}),
            *((edge_message(length), {}) for length in EDGE_LENGTHS),
            *((message32, {"starts": {layer: start}}) for layer, start in HIGH_COUNTERS),
        ],
        ("regular", "swapped"): [(message32, {})],
        ("regular", "zero"): [(long_message, {}), (message32, {})],
        ("regular", "ff"): [(message32, {})],
        **{("regular", f"bench-{i}"): [(bench_messages[i], {})] for i in range(10)},
        ("custody", "counting"): [(edge_message(length), {}) for length in EDGE_LENGTHS],
        ("custody", "zero"): [(message32, {})],
        ("custody", "ff"): [(message32, {})],
        **{(("custody" if mode else "regular"), f"random-{n}"): [(message, {})]
           for n, (_, mode, message) in enumerate(randoms)},
    }
    with ProcessPoolExecutor(workers) as pool:
        built = {name: ref.SigningKey(tables, ref.HIGH_VOLUME, *inputs, leaf_map=pool.map)
                 for name, inputs in high_volume.items()}
        custody_msg = custody_message(built["counting"])
        requests[("custody", "counting")].insert(0, (custody_msg, {}))
        position_messages = custody_position_messages(built["counting"])
        requests[("custody", "counting")] += [(message, {}) for _, message in position_messages]
        futures = {}
        for (profile, name), wanted in requests.items():
            key = (built[name] if profile == "custody"
                   else (table, ref.REGULAR, *regular[name]))
            futures[(profile, name)] = pool.submit(signing_job, (key, wanted))
        counting_regular = (table, ref.REGULAR, *COUNTING_INPUTS)
        chunks = [range(start, min(start + 250, RANDOMIZER_MESSAGES))
                  for start in range(0, RANDOMIZER_MESSAGES, 250)]
        randomizer_futures = [pool.submit(randomizer_counts_job, (counting_regular, chunk))
                              for chunk in chunks]
        counter_futures = [pool.submit(counter_job, (counting_regular, range(start, start + 10)))
                           for start in range(0, COUNTER_MESSAGES, 10)]
        edges = {profile: pool.submit(fors_edge_job, built_key)
                 for profile, built_key in (("regular", (table, ref.REGULAR, *COUNTING_INPUTS)),
                                            ("custody", built["counting"]))}
        results = {name: future.result() for name, future in futures.items()}
        edge_results = {profile: future.result() for profile, future in edges.items()}
        tries = [pair for future in randomizer_futures for pair in future.result()]
        first_try = min(number for number, counter in tries if counter == 0)
        slowest = max(tries, key=lambda pair: (pair[1], -pair[0]))[0]
        extreme_sigs = pool.submit(signing_job, (counting_regular, [
            (extreme_message("randomizer", first_try), {}),
            (extreme_message("randomizer", slowest), {})])).result()
        counted = [entry for future in counter_futures for entry in future.result()[1]]

    files = {}
    fixture_key, fixture_sigs = results[("regular", "fixtures")]
    files["pk.bin"] = fixture_key
    sums = ""
    for n, (signature, _) in zip(range(130, 140), fixture_sigs):
        files[f"{n}.msg"] = fixture_message(n)
        files[f"{n}.sig"] = signature
        sums += f"{hashlib.sha256(signature).hexdigest()}  {n}.sig\n"
    files["SHA256SUMS"] = sums.encode()
    bench = ""
    for i in range(10):
        public_key, [(signature, _)] = results[("regular", f"bench-{i}")]
        bench += f"{public_key.hex()} {hashlib.sha256(signature).hexdigest()}\n"
    files["ledger-bench.txt"] = bench.encode()

    counting_key, counting = results[("regular", "counting")]
    (empty, empty_trace), (honest32, honest32_trace), (another, _) = counting[:3]
    wrong_sums, high_bits = counting[3:6], counting[6:9]
    second_counter = counting[9][0]
    edge_sigs = counting[10:10 + len(EDGE_LENGTHS)]
    high_counter_sigs = counting[10 + len(EDGE_LENGTHS):]
    zero_key, [(long_sig, long_trace), _] = results[("regular", "zero")]
    custody_key, custody_sigs = results[("custody", "counting")]
    custody_signature, custody_trace = custody_sigs[0]
    position_sigs = custody_sigs[1 + len(EDGE_LENGTHS):]
    custody_edge_sigs = custody_sigs[1:1 + len(EDGE_LENGTHS)]

    cases = []

    def honest(name, comment, inputs, mode, public_key, message, signature, trace):
        case = {"name": name, "comment": comment, "valid": True, "public_key": public_key,
                "message": message, "signature": signature, "inputs": inputs, "mode": mode}
        case["fields"] = honest_fields(table, case, trace)
        cases.append(case)

    def invalid(name, comment, public_key, message, signature):
        cases.append({"name": name, "comment": comment, "valid": False,
                      "public_key": public_key, "message": message, "signature": signature})

    honest("fixture-key-message-130",
           "The first message of the Ledger research firmware, also stored as 130.sig.",
           fixture_inputs(0), ref.REGULAR, fixture_key, fixture_message(130), *fixture_sigs[0])
    honest("empty-message", "A message of no bytes.", COUNTING_INPUTS, ref.REGULAR,
           counting_key, b"", empty, empty_trace)
    honest("32-byte-message", "A message the size of a transaction digest.", COUNTING_INPUTS,
           ref.REGULAR, counting_key, message32, honest32, honest32_trace)
    honest("long-message", "A 300-byte message under all-zero seeds.", ZERO_INPUTS,
           ref.REGULAR, zero_key, long_message, long_sig, long_trace)

    invalid("signature-for-another-message",
            "A valid signature of a different message under the same key.",
            counting_key, message32, another)
    for layer, (signature, _) in enumerate(wrong_sums):
        invalid(f"digit-sum-wrong-in-layer-{layer}", DIGIT_SUM_COMMENT, counting_key, message32,
                signature)
    for name, (signature, _) in zip(("high-bit-bottom", "high-bit-middle", "high-bit-top"),
                                    high_bits):
        invalid(name, "All digits sum to 232, but the leading digest bit is set in this layer.",
                counting_key, message32, signature)

    first_wots = N + ref.FORS_TREES * ref.FORS_PROOF_BYTES
    for name, comment, at in [
        ("randomizer-changed", "One bit of the randomizer changed.", 0),
        ("fors-secret-changed", "One bit of the first FORS secret changed.", N),
        ("fors-path-changed", "One bit of the first FORS sibling changed.", 2 * N),
        ("one-time-counter-changed", "One bit of the bottom layer's counter changed.",
         first_wots + ref.COUNTER_BYTES - 1),
        ("one-time-signature-changed",
         "One bit of the first chain value of the bottom layer changed.",
         first_wots + ref.COUNTER_BYTES),
        ("hypertree-path-changed", "One bit of the first hypertree sibling changed.",
         first_wots + ref.WOTS_BYTES),
        ("pruned-sibling-changed", "One bit of the last byte, in the last omitted sibling of "
         "the top authentication path, changed.", ref.SIGNATURE_BYTES - 1),
    ]:
        changed = bytearray(honest32)
        changed[at] ^= 1
        invalid(name, comment, counting_key, message32, bytes(changed))

    other = bytearray(message32)
    other[31] ^= 1
    invalid("message-changed",
            "A valid signature checked against a message that differs in one bit.",
            counting_key, bytes(other), honest32)
    invalid("signature-one-byte-short", "A valid signature without its last byte.",
            counting_key, message32, honest32[:-1])
    invalid("signature-one-byte-long", "A valid signature followed by one extra byte.",
            counting_key, message32, honest32 + b"\0")
    for name, comment, at in [
        ("public-seed-changed", "One bit of the public seed changed.", 0),
        ("public-root-changed", "One bit of the public root changed.", ref.PUBLIC_KEY_BYTES - 1),
    ]:
        changed = bytearray(counting_key)
        changed[at] ^= 1
        invalid(name, comment, bytes(changed), message32, honest32)
    invalid("public-key-one-byte-short",
            "A valid signature checked against a public key without its last byte.",
            counting_key[:-1], message32, honest32)
    invalid("another-key",
            "A valid signature checked against the public key of the all-zero seeds.",
            zero_key, message32, honest32)
    cases.append({"name": "second-counter-in-layer-0", "comment": SECOND_COUNTER_COMMENT,
                  "valid": True, "public_key": counting_key, "message": message32,
                  "signature": second_counter})
    honest("custody-high-position", "Full top tree, position bit 31 set.", COUNTING_INPUTS,
           ref.HIGH_VOLUME, custody_key, custody_msg, custody_signature, custody_trace)

    # scheme-testing-53: a public key one byte long, and edits whose counters a forger
    # regrinds, so that only the root comparison rejects them.
    invalid("public-key-one-byte-long",
            "A valid signature checked against its public key followed by one extra byte.",
            counting_key + b"\0", message32, honest32)
    for name, comment, at in REGROUND_EDITS:
        changed = bytearray(honest32)
        changed[at] ^= 1
        invalid(name, comment + REGROUND_COMMENT, counting_key, message32,
                reground(table, counting_key, message32, bytes(changed)))
    invalid("reground-message-changed", "A valid signature checked against a message that "
            "differs in one bit." + REGROUND_COMMENT, counting_key, bytes(other),
            reground(table, counting_key, bytes(other), honest32))
    seed_changed = bytes([counting_key[0] ^ 1]) + counting_key[1:]
    invalid("reground-public-seed-changed", "One bit of the public seed changed."
            + REGROUND_COMMENT, seed_changed, message32,
            reground(table, seed_changed, message32, honest32))
    invalid("reground-another-key", "A valid signature checked against the public key of the "
            "all-zero seeds." + REGROUND_COMMENT, zero_key, message32,
            reground(table, zero_key, message32, honest32))

    # scheme-testing-54: the key holder signs with a high counter in one layer.
    for (layer, start), (signature, trace) in zip(HIGH_COUNTERS, high_counter_sigs):
        counter = trace["layers"][layer]["counter"]
        assert counter >= start
        cases.append({"name": f"counter-at-least-{start:#x}-in-layer-{layer}",
                      "comment": f"Valid, and verifiers must accept it. Same key and message "
                      f"as 32-byte-message, but layer {layer} uses the first qualifying counter "
                      f"at or above {start:#x}. Signers must never produce this.",
                      "valid": True, "public_key": counting_key, "message": message32,
                      "signature": signature})

    for case in cases:
        accepted, reason = ref.verify_reason(tables, case["public_key"], case["message"],
                                             case["signature"])
        assert accepted == case["valid"], case["name"]
        case["reason"] = reason

    # Honest signatures the crate must reproduce byte for byte, recorded by their SHA-256.
    signatures = []

    def record(name, profile, inputs, message, result, **extra):
        public_key, signature, trace = result
        signatures.append({
            "name": name, "mode": profile, "secret": inputs[0].hex(), "pk_seed": inputs[1].hex(),
            "message": message.hex(), "public_key": public_key.hex(),
            "signature_sha256": hashlib.sha256(signature).hexdigest(),
            "randomizer_counter": trace["randomizer_counter"],
            "one_time_counters": [layer["counter"] for layer in trace["layers"]],
            **extra,
        })

    for profile, (key, sigs) in (("regular", (counting_key, edge_sigs)),
                                 ("custody", (custody_key, custody_edge_sigs))):
        for length, (signature, trace) in zip(EDGE_LENGTHS, sigs):
            record(f"{profile}-{length}-byte-message", profile, COUNTING_INPUTS,
                   edge_message(length), (key, signature, trace))
    for name, inputs in (("zero", ZERO_INPUTS), ("ff", ff_inputs)):
        for profile in ("regular", "custody"):
            public_key, sigs = results[(profile, name)]
            record(f"{profile}-all-{'zero' if name == 'zero' else '0xff'}-inputs", profile,
                   inputs, message32, (public_key, *sigs[-1]))
    for number, (inputs, mode, message) in enumerate(randoms):
        profile = "custody" if mode else "regular"
        public_key, [(signature, trace)] = results[(profile, f"random-{number}")]
        record(f"random-{number}", profile, inputs, message, (public_key, signature, trace))

    # scheme-testing-56: generator-chosen edge cases.
    swapped_key, [(swapped_sig, swapped_trace)] = results[("regular", "swapped")]
    record("regular-swapped-secret-halves", "regular", SWAPPED_INPUTS, message32,
           (swapped_key, swapped_sig, swapped_trace))
    for (name, message), (signature, trace) in zip(position_messages, position_sigs):
        record(f"custody-{name}", "custody", COUNTING_INPUTS, message,
               (custody_key, signature, trace))
    extreme_key, [(first_sig, first_trace), (slow_sig, slow_trace)] = extreme_sigs
    record("regular-randomizer-first-try", "regular", COUNTING_INPUTS,
           extreme_message("randomizer", first_try), (extreme_key, first_sig, first_trace))
    record(f"regular-slowest-randomizer-of-{RANDOMIZER_MESSAGES}", "regular", COUNTING_INPUTS,
           extreme_message("randomizer", slowest), (extreme_key, slow_sig, slow_trace))
    for layer in range(ref.LAYERS):
        def count(entry):
            return entry[2]["layers"][layer]["counter"], entry[0]
        for which, entry in (("smallest", min(counted, key=count)),
                             ("largest", max(counted, key=lambda e: (count(e)[0], -e[0])))):
            number, signature, trace = entry
            record(f"regular-{which}-counter-in-layer-{layer}-of-{COUNTER_MESSAGES}", "regular",
                   COUNTING_INPUTS, extreme_message("counter", number),
                   (extreme_key, signature, trace))
    for profile, (public_key, edges) in edge_results.items():
        for (tree, leaf), (message, signature, trace) in zip(FORS_EDGES, edges):
            record(f"{profile}-fors-tree-{tree}-leaf-{leaf}", profile, COUNTING_INPUTS, message,
                   (public_key, signature, trace), fors_edge={"tree": tree, "leaf": leaf})

    files["kat.json"] = kat_json(table, version, cases, signatures,
                                 function_answers(tables)).encode()
    return files


def main():
    parser = argparse.ArgumentParser(description=__doc__,
                                     formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--table", choices=sorted(ref.TABLES), default=ref.PARENTS_BLAKE2S.name)
    parser.add_argument("--crate-version", help="default: the version in Cargo.toml")
    parser.add_argument("--out", type=Path, default=ROOT / "vectors")
    parser.add_argument("--workers", type=int, default=None)
    parser.add_argument("--check", action="store_true",
                        help="compare with the files in --out and write nothing")
    args = parser.parse_args()
    files = generate(args.table, args.crate_version or crate_version(), args.workers)
    if args.check:
        stale = [name for name, data in sorted(files.items())
                 if not (args.out / name).is_file() or (args.out / name).read_bytes() != data]
        for name in stale:
            print(f"{args.out / name} differs from the generator's output", file=sys.stderr)
        return 1 if stale else 0
    args.out.mkdir(parents=True, exist_ok=True)
    for name, data in sorted(files.items()):
        (args.out / name).write_bytes(data)
    return 0


if __name__ == "__main__":
    sys.exit(main())
