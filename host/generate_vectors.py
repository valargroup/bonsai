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
    rules = {}
    for layer, rule in options.get("rules", {}).items():
        rules[layer] = {"wrong-sum": wrong_sum, "high-bit": high_bit, "second": SecondValid()}[rule]
    return rules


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


def kat_json(table, version, cases, signatures):
    """kat.json in the layout the crate's tests read."""
    table = ref.TABLES[table]
    block = ref.parameter_block(table)
    header = [
        ("scheme", json.dumps("ZPQ-B2SB-160")),
        ("public_key_bytes", str(ref.PUBLIC_KEY_BYTES)),
        ("signature_bytes", str(ref.SIGNATURE_BYTES)),
        ("key_label", json.dumps(ref.KEY_LABEL.decode())),
        ("parameter_block", json.dumps(block.hex())),
        ("parameter_block_blake2b", json.dumps(ref.parameter_hash(table).hex())),
        ("crate_version", json.dumps(version)),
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
        ] + case.get("fields", [])
        body = ",\n".join(f'      "{name}": {value}' for name, value in fields)
        comma = "" if number + 1 == len(cases) else ","
        out += "    {\n" + body + "\n    }" + comma + "\n"
    out += "  ],\n  \"signatures\": [\n"
    out += ",\n".join("    " + json.dumps(entry) for entry in signatures)
    return out + "\n  ]\n}\n"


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
        ],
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
        futures = {}
        for (profile, name), wanted in requests.items():
            key = (built[name] if profile == "custody"
                   else (table, ref.REGULAR, *regular[name]))
            futures[(profile, name)] = pool.submit(signing_job, (key, wanted))
        edges = {profile: pool.submit(fors_edge_job, built_key)
                 for profile, built_key in (("regular", (table, ref.REGULAR, *COUNTING_INPUTS)),
                                            ("custody", built["counting"]))}
        results = {name: future.result() for name, future in futures.items()}
        edge_results = {profile: future.result() for profile, future in edges.items()}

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
    zero_key, [(long_sig, long_trace), _] = results[("regular", "zero")]
    custody_key, custody_sigs = results[("custody", "counting")]
    custody_signature, custody_trace = custody_sigs[0]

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

    for profile, (key, sigs) in (("regular", (counting_key, counting[10:])),
                                 ("custody", (custody_key, custody_sigs[1:]))):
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

    for profile, (public_key, edges) in edge_results.items():
        for (tree, leaf), (message, signature, trace) in zip(FORS_EDGES, edges):
            record(f"{profile}-fors-tree-{tree}-leaf-{leaf}", profile, COUNTING_INPUTS, message,
                   (public_key, signature, trace), fors_edge={"tree": tree, "leaf": leaf})

    files["kat.json"] = kat_json(table, version, cases, signatures).encode()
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
