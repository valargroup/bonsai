"""Writes the ZIP vector files under vectors/ from the clean-room reference in reference.py.

    python3 host/generate_zip_vectors.py                 # rewrite every file under vectors/
    python3 host/generate_zip_vectors.py --check         # regenerate and compare, write nothing

The ZIP vector files are positive.json, negative.json and hash_roles.json. One run also runs
the generator of generate_vectors.py, which writes kat.json, pk.bin, the fixture messages and
signatures and ledger-bench.txt, and then writes SHA256SUMS over every other file: the ten lines
that generate_vectors.py writes for the fixture signatures come first, byte for byte, and the
other files follow in name order. Run this script, not generate_vectors.py, to rewrite vectors/.

Each ZIP vector file opens with the format version 1 header that vector_files.py reads. The
generator's files are GENERATOR_FILES. They import the Python standard library and each other
only: nothing from the crate, and nothing else from host/, not even the reader.
"""
import argparse
import hashlib
import json
import sys
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path

import generate_vectors as gv
import reference as ref

ROOT = gv.ROOT
N = ref.N
GENERATOR_FILES = ("host/generate_zip_vectors.py", "host/generate_vectors.py",
                   "host/reference.py")
ZIP_FILES = ("positive.json", "negative.json", "hash_roles.json")
FORMAT_VERSION = 1

# vector-testing-9: the ZIP text each hash table follows.
ZIP_SOURCES = {
    "signature-zip": "valargroup/zips ccab55b98425eb34f8cbd4b19be266400642209d",
    "parents-blake2s": "valargroup/zips ccab55b98425eb34f8cbd4b19be266400642209d with the "
                       "tree-node hash H of valargroup/zips#46, as docs/spec.md gives it",
}

MESSAGE32 = bytes(range(32))
BASE = "regular-32-byte-message"

# vector-testing-2: I hashes 80 + |M| bytes, so |M| = 48, 49, 176 and 177 put its input at
# 128, 129, 256 and 257 bytes. The keyed randomizer hashes 44 + |M| bytes after its key block,
# so |M| = 84 and 85 put its data at 128 and 129 bytes.
EDGE_LENGTHS = (0, 1, 48, 49, 84, 85, 176, 177)
PATTERN_LENGTHS = (1 << 16, 1 << 20)

# vector-testing-2: the protocol ZIP's signed message len || ctx || digest (valargroup/zips
# 04b9a6c1, "Signed message"), with ctx = "ZCASH/PQ/OUT/" || network || format 0 || scheme 1.
SPEND_DIGEST = gv.stream("ZPQ-B2SB-160 spend message digest", 32)
SPEND_NETWORKS = (("mainnet", b"main"), ("testnet", b"test"), ("regtest", b"regtest"))


def spend_message(network):
    context = b"ZCASH/PQ/OUT/" + network + bytes([0, 1])
    return bytes([len(context)]) + context + SPEND_DIGEST


# vector-testing-5: the nine rules a key holder breaks in one layer, each with chain values
# that match the bent digits, so that only the digit-hash check rejects the signature.
DIGIT_RULES = {"digit-sum-231": "a clear top bit and digits that sum to 231",
               "digit-sum-233": "a clear top bit and digits that sum to 233",
               "top-bit-set-sum-232": "its top bit set and digits that sum to 232"}


def counter_rule(rule):
    """The counter rule a vector generator names for one layer: an integer to search from,
    "second" for the second qualifying counter, or one of DIGIT_RULES. An honest signer uses
    none."""
    if isinstance(rule, int):
        return rule
    if rule == "second":
        return gv.SecondValid()
    sums = {"digit-sum-231": (True, 231), "digit-sum-233": (True, 233),
            "top-bit-set-sum-232": (False, 232)}
    clear, total = sums[rule]
    return lambda digest: gv.top_bit_clear(digest) == clear and gv.digit_sum(digest) == total


def sign_job(job):
    """Signs each request with one key, given as generate_vectors.built() takes it. A request
    is (message, {layer: rule}, randomizer candidates to skip). Returns the public key and,
    per request, the signature and the trace."""
    key, requests = job
    key = gv.built(key)
    out = []
    for message, rules, skip in requests:
        trace = {}
        signature = key.sign(message, trace, randomizer_skip=skip,
                             counter_rules={layer: counter_rule(rule)
                                            for layer, rule in rules.items()})
        out.append((signature, trace))
    return key.public_key, out


def pattern(length):
    """A long message: byte i is i mod 251."""
    return bytes(i % 251 for i in range(length))


def message_fields(message):
    if len(message) in PATTERN_LENGTHS:
        assert message == pattern(len(message))
        return {"message_length": len(message),
                "message_sha256": hashlib.sha256(message).hexdigest()}
    return {"message": message.hex()}


def intermediates(table, inputs, mode, public_key, message, trace):
    """vector-testing-1: every value the ZIP's signing steps compute, in signing order."""
    secret, pk_seed = inputs
    sk_seed, sk_prf = ref.derive_secrets(table, secret, mode)
    candidates = []
    for counter in range(trace["randomizer_counter"] + 1):
        value = ref.randomizer(table, sk_prf, pk_seed, message, counter)
        _, position = ref.split_digest(ref.message_digest(table, value, public_key, message))
        candidates.append([value.hex(), position])
    assert candidates[-1] == [trace["randomizer"], trace["position"]]
    if mode == ref.REGULAR:
        assert all(position & ref.REGULAR_POSITION_MASK for _, position in candidates[:-1])
    tree, leaf = ref.positions(trace["position"])[0]
    hashes = ref.Hashes(table, pk_seed)
    leaves = [hashes.f(ref.address(0, tree, ref.FORS_NODE, leaf, 0,
                                   (t << ref.FORS_HEIGHT) + index), bytes.fromhex(secret_hex)).hex()
              for t, (index, secret_hex) in enumerate(zip(trace["fors_indices"],
                                                          trace["fors_secrets"]))]
    return {
        "derived_sk_seed": sk_seed.hex(),
        "derived_sk_prf": sk_prf.hex(),
        "randomizer_candidates": candidates,
        "randomizer_counter": trace["randomizer_counter"],
        "randomizer": trace["randomizer"],
        "first_stage": trace["first_stage"],
        "digest": trace["digest"],
        "fors_indices": trace["fors_indices"],
        "position": trace["position"],
        "fors_secrets": trace["fors_secrets"],
        "fors_leaf_nodes": leaves,
        "fors_roots": trace["fors_roots"],
        "fors_public_key": trace["fors_public_key"],
        "layers": trace["layers"],
    }


def header(table, version):
    tables = ref.TABLES[table]
    return {
        "scheme": "ZPQ-B2SB-160",
        "format_version": FORMAT_VERSION,
        "key_label": ref.KEY_LABEL.decode(),
        "parameter_block": ref.parameter_block(tables).hex(),
        "parameter_block_blake2b": ref.parameter_hash(tables).hex(),
        "crate_version": version,
        "source": ZIP_SOURCES[table],
        "hash_table": {"name": tables.name, "source": tables.source, **tables.roles()},
        "generator": {name: gv.git_blob(ROOT / name) for name in GENERATOR_FILES},
    }


def dump(head, name, entries):
    """A JSON object with one header field per line and one entry field per line."""
    out = "{\n" + "".join(f"  {json.dumps(key)}: {json.dumps(value)},\n"
                          for key, value in head.items())
    rendered = []
    for entry in entries:
        body = ",\n".join(f"      {json.dumps(key)}: {json.dumps(value)}"
                          for key, value in entry.items())
        rendered.append("    {\n" + body + "\n    }")
    return (out + f"  {json.dumps(name)}: [\n" + ",\n".join(rendered) + "\n  ]\n}\n").encode()


POSITIVE_NOTES = (
    "Every case verifies. An honest case (honest: true) is what a signer that follows the ZIP "
    "writes for mode, secret (K), pk_seed (S) and message, and it records every intermediate of "
    "the ZIP's signing steps. A case with honest: false verifies but breaks a signer rule that "
    "rule names; verifiers MUST accept it and signers MUST NOT write it. "
    "randomizer_candidates lists [R, J] for every randomizer candidate from 0 to "
    "randomizer_counter. fors_leaf_nodes are F of each FORS secret; layers lists, per layer from "
    "the bottom, the signed value, counter, digit hash, digits, one-time public key, root and "
    "derived siblings. A case without message has message_length bytes, byte i being i mod 251, "
    "with SHA-256 message_sha256. Mode custody is the ZIP's high-volume profile (mode byte 1).")

NEGATIVE_NOTES = (
    "No case verifies. reason names the first check of the ZIP's Verification section that "
    "fails; the ZIP defines no rejection codes. When bit 0 of a digit hash is one, the digit "
    "sum is not examined. A -reground case has every layer's counter replaced by the smallest "
    "that qualifies for the value that layer then signs, so only the root comparison rejects it. "
    "derived_from names the positive case whose signature was changed.")

REASONS = {
    "pk-length": "Verification step 1: the public key is not 40 bytes",
    "sig-length": "Verification step 1: the signature is not 7,812 bytes",
    "layerN-digit-hash-top-bit": "Verification step 4: bit 0 of the digit hash of layer N is one",
    "layerN-digit-hash-digit-sum": "Verification step 4: bit 0 of the digit hash of layer N is "
                                   "zero and its digits do not sum to 232",
    "root-mismatch": "Verification step 5: the final V differs from PK.root",
}

HASH_ROLE_NOTES = (
    "One entry per call of the ZIP's hash table, at each block edge the call reaches. input is "
    "the parts concatenated; output is the whole digest of function over input, under key when "
    "the entry has one (RFC 7693 keyed mode); first20 is the value the scheme uses.")


def hash_role_entries(table):
    """vector-testing-31: input bytes and output of each hash call of the ZIP's hash table."""
    tables = ref.TABLES[table]
    seed = gv.stream("ZPQ-B2SB-160 hash role public seed", N)
    values = gv.stream("ZPQ-B2SB-160 hash role values", ref.CHAINS * N)
    root = gv.stream("ZPQ-B2SB-160 hash role root", N)
    public_key = seed + root
    randomizer = gv.stream("ZPQ-B2SB-160 hash role randomizer", N)
    secret = gv.stream("ZPQ-B2SB-160 hash role secret", 2 * N)
    sk_prf = gv.stream("ZPQ-B2SB-160 hash role prf", N)
    entries = []

    def entry(name, role, function, parts, key=None, first20=True):
        data = b"".join(value for _, value in parts)
        constructor = {"BLAKE2s-256": hashlib.blake2s, "BLAKE2b-512": hashlib.blake2b}[function]
        digest = (constructor(data, key=key) if key else constructor(data)).digest()
        item = {"name": name, "role": role, "function": function, "input_bytes": len(data),
                "parts": [[label, value.hex()] for label, value in parts]}
        if key:
            item["key"] = key.hex()
        item["input"] = data.hex()
        item["output"] = digest.hex()
        if first20:
            item["first20"] = digest[:N].hex()
        entries.append(item)

    def padded(function):
        block = ref.FUNCTIONS[function][1]
        return [("S", seed), (f"zeros({block - N})", bytes(block - N))]

    leaf, chain, step, x = 0x5A, 52, 6, (17 << ref.FORS_HEIGHT) + 1023
    for name, node_address in (
            ("chain step", ref.address(1, 0x0102, ref.CHAIN, leaf, chain, step)),
            ("one-time key secret", ref.address(1, 0x0102, ref.WOTS_SECRET, leaf, chain)),
            ("FORS secret", ref.address(0, 0x00AB_CDEF, ref.FORS_SECRET, leaf, 0, x)),
            ("FORS leaf", ref.address(0, 0x00AB_CDEF, ref.FORS_NODE, leaf, 0, x))):
        entry(f"F, {name}", "F", tables.f,
              padded(tables.f) + [("A", node_address), ("X", values[:N])])
    for name, node_address in (
            ("hypertree node", ref.address(2, 0, ref.TREE, 0, 16, 0)),
            ("FORS node", ref.address(0, 0x00AB_CDEF, ref.FORS_NODE, leaf, 10, 17))):
        entry(f"H, {name}", "H", tables.parent, padded(tables.parent)
              + [("A", node_address), ("L", values[:N]), ("R", values[N:2 * N])])
    entry("T over the 18 FORS roots", "T18", tables.fors_roots, padded(tables.fors_roots)
          + [("A", ref.address(0, 0x00AB_CDEF, ref.FORS_ROOTS, leaf)),
             ("X", values[:ref.FORS_TREES * N])])
    entry("T over the 53 chain ends", "T53", tables.chain_ends, padded(tables.chain_ends)
          + [("A", ref.address(1, 0x0102, ref.WOTS_PUBLIC_KEY, leaf)), ("X", values)])
    for counter in (0, 0xFFFF_FFFF):
        entry(f"digit hash, counter {counter:#x}", "digit", tables.digit,
              [("digitLabel", ref.DIGIT_LABEL), ("S", seed),
               ("A", ref.address(2, 0, ref.CHAIN, 0x1FF)), ("V", values[:N]),
               ("be32(c)", ref.be32(counter))])
    for length in (0, 47, 48, 49, 175, 176, 177):
        message = gv.stream(f"ZPQ-B2SB-160 hash role message {length}", length)
        entry(f"I, {80 + length}-byte input", "I", tables.message,
              [("msgLabel", ref.MSG_LABEL), ("R", randomizer), ("PK", public_key), ("M", message)],
              first20=False)
    inner = ref.FUNCTIONS[tables.message][0](ref.MSG_LABEL + randomizer + public_key).digest()
    entry("D, 128-byte input", "D", tables.message,
          [("dgstLabel", ref.DGST_LABEL), ("R", randomizer), ("S", seed), ("I", inner),
           ("zeros(4)", bytes(4))], first20=False)
    entry("P", "P", tables.parameters, [("P", ref.parameter_block(tables))], first20=False)
    for mode in (ref.REGULAR, ref.HIGH_VOLUME):
        for role in (0, 1):
            entry(f"secret seed, mode {mode}, role {role}", "secret seed", tables.keyed,
                  [("keyLabel", ref.KEY_LABEL), ("mode", bytes([mode])), ("role", bytes([role])),
                   ("paramHash", ref.parameter_hash(tables))], key=secret)
    for length in (0, 83, 84, 85, 211, 212, 213):
        message = gv.stream(f"ZPQ-B2SB-160 hash role randomizer message {length}", length)
        entry(f"randomizer, {44 + length}-byte data", "randomizer", tables.keyed,
              [("S", seed), ("msgLabel", ref.MSG_LABEL), ("M", message),
               ("be32(c)", ref.be32(0x0102_0304))], key=sk_prf)
    entry("derived sibling", "derived sibling", tables.keyed,
          [("S", seed), ("siblingLabel", ref.SIBLING_LABEL),
           ("A", ref.address(1, 0x0102, ref.TREE, 0, 7, 1))], key=sk_prf)
    return entries


def flip(data, at):
    changed = bytearray(data)
    changed[at] ^= 1
    return bytes(changed)


def patch(data, at, value):
    changed = bytearray(data)
    changed[at:at + len(value)] = value
    return bytes(changed)


def generate_zip_files(table, version, workers):
    """positive.json, negative.json and hash_roles.json, by name."""
    tables = ref.TABLES[table]
    ff_inputs = (b"\xff" * 2 * N, b"\xff" * N)
    inputs = {"counting": gv.COUNTING_INPUTS, "zero": gv.ZERO_INPUTS, "ff": ff_inputs,
              "swapped": gv.SWAPPED_INPUTS}

    # Requests per (profile, key): (case name, message, {layer: rule}, randomizer skip).
    honest_regular = [
        *((f"regular-{length}-byte-message", gv.edge_message(length), {}, 0)
          for length in EDGE_LENGTHS),
        *((f"regular-{network}-spend-message", spend_message(context), {}, 0)
          for network, context in SPEND_NETWORKS),
        *((f"regular-{length}-byte-pattern", pattern(length), {}, 0)
          for length in PATTERN_LENGTHS),
        (BASE, MESSAGE32, {}, 0),
    ]
    dishonest = [
        *((f"regular-second-counter-in-layer-{layer}", MESSAGE32, {layer: "second"}, 0)
          for layer in range(ref.LAYERS)),
        ("regular-second-randomizer", MESSAGE32, {}, 1),
        *((f"regular-counter-at-least-{start:#x}-in-layer-{layer}", MESSAGE32, {layer: start}, 0)
          for start in (1 << 8, 1 << 16, 1 << 24, 1 << 31, 0xFFFF_0000)
          for layer in range(ref.LAYERS)),
    ]
    bent = [(f"layer{layer}-{rule}", MESSAGE32, {layer: rule}, 0)
            for layer in range(ref.LAYERS) for rule in DIGIT_RULES]
    requests = {
        ("regular", "counting"): honest_regular + dishonest + bent,
        ("custody", "counting"): [("custody-32-byte-message", MESSAGE32, {}, 0)],
        **{(profile, name): [(f"{profile}-all-{label}-inputs", MESSAGE32, {}, 0)]
           for profile in ("regular", "custody") for name, label in (("zero", "zero"),
                                                                     ("ff", "0xff"))},
        ("regular", "swapped"): [("regular-secret-halves-swapped", MESSAGE32, {}, 0)],
    }
    with ProcessPoolExecutor(workers) as pool:
        built = {name: ref.SigningKey(tables, ref.HIGH_VOLUME, *inputs[name], leaf_map=pool.map)
                 for name in ("counting", "zero", "ff")}
        for name, message in gv.custody_position_messages(built["counting"]):
            requests[("custody", "counting")].append((f"custody-{name}", message, {}, 0))
        futures = []
        for (profile, name), wanted in requests.items():
            key = built[name] if profile == "custody" else (table, ref.REGULAR, *inputs[name])
            for start in range(0, len(wanted), 4):
                chunk = wanted[start:start + 4]
                futures.append((profile, name, chunk, pool.submit(
                    sign_job, (key, [(message, rules, skip) for _, message, rules, skip in chunk]))))
        signed = {}
        for profile, name, chunk, future in futures:
            public_key, results = future.result()
            for (case, message, rules, skip), (signature, trace) in zip(chunk, results):
                signed[case] = {"profile": profile, "key": name, "public_key": public_key,
                                "message": message, "signature": signature, "trace": trace,
                                "rules": rules, "skip": skip}

    def positive(case, comment, honest=True, rule=None):
        found = signed[case]
        mode = ref.HIGH_VOLUME if found["profile"] == "custody" else ref.REGULAR
        accepted, reason = ref.verify_reason(tables, found["public_key"], found["message"],
                                             found["signature"])
        assert accepted and reason == "ok", case
        item = {"name": case, "comment": comment, "valid": True, "honest": honest,
                "mode": found["profile"], "secret": inputs[found["key"]][0].hex(),
                "pk_seed": inputs[found["key"]][1].hex(), "public_key": found["public_key"].hex(),
                **message_fields(found["message"]), "signature": found["signature"].hex()}
        if rule:
            item["rule"] = rule
        if honest:
            item.update(intermediates(tables, inputs[found["key"]], mode, found["public_key"],
                                      found["message"], found["trace"]))
        return item

    positives = []
    edge_comments = {
        0: "An empty message.", 1: "A one-byte message.",
        48: "I hashes 128 bytes, exactly one BLAKE2b block.",
        49: "I hashes 129 bytes, one byte into its second block.",
        84: "The randomizer hashes 128 bytes after its key block, exactly two BLAKE2b blocks.",
        85: "The randomizer hashes 129 bytes after its key block.",
        176: "I hashes 256 bytes, exactly two BLAKE2b blocks.",
        177: "I hashes 257 bytes, one byte into its third block.",
    }
    for length in EDGE_LENGTHS:
        positives.append(positive(f"regular-{length}-byte-message", edge_comments[length]))
    for network, _ in SPEND_NETWORKS:
        message = signed[f"regular-{network}-spend-message"]["message"]
        positives.append(positive(
            f"regular-{network}-spend-message",
            f"The {len(message)}-byte message the protocol ZIP signs for a {network.title()} "
            "spend of format 0 and scheme 1: len || ctx || a 32-byte signature digest."))
    for length in PATTERN_LENGTHS:
        positives.append(positive(f"regular-{length}-byte-pattern",
                                  f"A {length // 1024} KiB message stored as its pattern."))
    positives.append(positive(BASE, "A 32-byte message. The negative cases change this "
                                    "signature."))
    positives.append(positive("custody-32-byte-message",
                              "The secret and public seed of regular-32-byte-message in the "
                              "custody mode: another key."))
    position_comments = {
        "all-pruned-bits-set": "A custody position with all nine bits set that a regular key "
                               "prunes.",
        "inside-the-live-range": "A custody position that a regular key could also sign.",
        "top-leaf-above-65000": "A custody position whose top-tree leaf is above 65,000.",
    }
    for name, comment in position_comments.items():
        positives.append(positive(f"custody-{name}", comment))
    for profile in ("regular", "custody"):
        for label, comment in (("zero", "All-zero secret and public seed."),
                               ("0xff", "All-0xff secret and public seed.")):
            positives.append(positive(f"{profile}-all-{label}-inputs", comment))
    positives.append(positive("regular-secret-halves-swapped",
                              "The two 20-byte halves of the counting secret swapped: another "
                              "key."))
    for layer in range(ref.LAYERS):
        positives.append(positive(
            f"regular-second-counter-in-layer-{layer}",
            f"Layer {layer} uses the second qualifying counter instead of the smallest.",
            honest=False, rule={"layer": layer, "counter": "second qualifying"}))
    positives.append(positive(
        "regular-second-randomizer", "Uses the second randomizer candidate whose position a "
        "regular key can sign, instead of the first.", honest=False,
        rule={"randomizer": "second qualifying candidate"}))
    high_counters = [request for request in dishonest if "counter-at-least" in request[0]]
    for case, _, rules, _ in high_counters:
        [(layer, start)] = rules.items()
        counter = signed[case]["trace"]["layers"][layer]["counter"]
        assert counter >= start
        positives.append(positive(
            case, f"Layer {layer} uses the first qualifying counter at or above {start:#x}, "
            f"{counter:#x}, so its counter bytes are not those of a small number.",
            honest=False, rule={"layer": layer, "counter_at_least": start}))
    assert signed["regular-secret-halves-swapped"]["public_key"] != signed[BASE]["public_key"]
    assert signed["custody-32-byte-message"]["public_key"] != signed[BASE]["public_key"]

    negatives = []
    base_key, base_signature = signed[BASE]["public_key"], signed[BASE]["signature"]
    custody_key = signed["custody-32-byte-message"]["public_key"]
    zero_key = signed["regular-all-zero-inputs"]["public_key"]

    def negative(case, comment, public_key, message, signature, derived_from=BASE):
        accepted, reason = ref.verify_reason(tables, public_key, message, signature)
        assert not accepted, case
        item = {"name": case, "comment": comment, "valid": False, "reason": reason}
        if derived_from:
            item["derived_from"] = derived_from
        item.update({"public_key": public_key.hex(), **message_fields(message),
                     "signature": signature.hex()})
        negatives.append(item)
        return reason

    def with_reground(case, comment, public_key, message, signature, derived_from=BASE):
        """The change as it is, and, unless that already reaches the root comparison, the
        change with every counter reground."""
        reason = negative(case, comment, public_key, message, signature, derived_from)
        if reason != "root-mismatch":
            negative(f"{case}-reground", comment + " Counters reground.", public_key, message,
                     gv.reground(table, public_key, message, signature), derived_from)

    for case, public_key, signature in (
            ("public-key-39-bytes", base_key[:-1], base_signature),
            ("public-key-41-bytes", base_key + b"\0", base_signature),
            ("public-key-empty", b"", base_signature),
            ("public-key-20-bytes", base_key[:N], base_signature),
            ("signature-7811-bytes", base_key, base_signature[:-1]),
            ("signature-7813-bytes", base_key, base_signature + b"\0"),
            ("signature-empty", base_key, b""),
            ("signature-without-its-first-byte", base_key, base_signature[1:]),
            ("signature-7792-bytes", base_key, base_signature[:-N])):
        negative(case, "A length the verifier rejects first.", public_key, MESSAGE32, signature)
    for layer in range(ref.LAYERS):
        for rule in DIGIT_RULES:
            negative(f"layer{layer}-{rule}",
                     f"The key holder signs with a counter whose digit hash in layer {layer} "
                     f"has {DIGIT_RULES[rule]}, and chain values that match those digits. "
                     "Only the digit-hash check rejects it.",
                     base_key, MESSAGE32, signed[f"layer{layer}-{rule}"]["signature"])

    wots = [ref.layer_offset(layer) for layer in range(ref.LAYERS)]
    paths = [at + ref.WOTS_BYTES for at in wots]
    proof = ref.FORS_PROOF_BYTES
    changes = [
        ("randomizer-bit", "One bit of R changed.", base_key, MESSAGE32,
         flip(base_signature, 0)),
        ("message-bit", "One bit of the message changed.", base_key, flip(MESSAGE32, 0),
         base_signature),
        ("message-extended", "A zero byte appended to the message.", base_key,
         MESSAGE32 + b"\0", base_signature),
        ("message-truncated", "The last message byte removed.", base_key, MESSAGE32[:-1],
         base_signature),
        ("public-seed-bit", "One bit of S changed.", flip(base_key, 0), MESSAGE32,
         base_signature),
        ("public-root-bit", "One bit of PK.root changed.", flip(base_key, 2 * N - 1),
         MESSAGE32, base_signature),
        ("fors-secret-of-tree-0", "The FORS secret of tree 0 changed.", base_key, MESSAGE32,
         flip(base_signature, N)),
        ("fors-secret-of-tree-17", "The FORS secret of tree 17 changed.", base_key, MESSAGE32,
         flip(base_signature, N + 17 * proof)),
        ("fors-lowest-sibling-of-tree-0", "The lowest FORS sibling of tree 0 changed.",
         base_key, MESSAGE32, flip(base_signature, 2 * N)),
        ("fors-highest-sibling-of-tree-17", "The highest FORS sibling of tree 17 changed.",
         base_key, MESSAGE32, flip(base_signature, N + ref.FORS_TREES * proof - 1)),
        ("fors-proofs-0-and-1-swapped", "FORS proofs 0 and 1 exchanged.", base_key, MESSAGE32,
         base_signature[:N] + base_signature[N + proof:N + 2 * proof]
         + base_signature[N:N + proof] + base_signature[N + 2 * proof:]),
    ]
    for layer in range(ref.LAYERS):
        chains = wots[layer] + ref.COUNTER_BYTES
        changes += [
            (f"layer{layer}-chain-0", f"Chain value 0 of layer {layer} changed.", base_key,
             MESSAGE32, flip(base_signature, chains)),
            (f"layer{layer}-chain-52", f"Chain value 52 of layer {layer} changed.", base_key,
             MESSAGE32, flip(base_signature, chains + 53 * N - 1)),
            (f"layer{layer}-lowest-sibling", f"The lowest sibling of layer {layer} changed.",
             base_key, MESSAGE32, flip(base_signature, paths[layer])),
            (f"layer{layer}-highest-sibling",
             f"The highest sibling of layer {layer}, a derived sibling, changed.", base_key,
             MESSAGE32, flip(base_signature, paths[layer] + N * ref.HEIGHTS[layer] - 1)),
            (f"layer{layer}-chains-0-and-1-swapped",
             f"Chain values 0 and 1 of layer {layer} exchanged.", base_key, MESSAGE32,
             patch(patch(base_signature, chains, base_signature[chains + N:chains + 2 * N]),
                   chains + N, base_signature[chains:chains + N])),
        ]
    # The top layer's root is PK.root, so a change to any of its siblings reaches the root
    # comparison as it is. Heights 9 to 15 of a regular key are derived siblings.
    top = ref.LAYERS - 1
    for height in range(1, ref.HEIGHTS[top] - 1):
        changes.append((f"layer{top}-sibling-at-height-{height}",
                        f"The sibling at height {height} of layer {top} changed.", base_key,
                        MESSAGE32, flip(base_signature, paths[top] + N * height)))
    for case, comment, public_key, message, signature in changes:
        with_reground(case, comment, public_key, message, signature)

    # A forger's moves on one-time signatures.
    trace = {}
    ref.verify_reason(tables, base_key, MESSAGE32, base_signature, trace)
    hashes = ref.Hashes(tables, base_key[:N])
    for layer, (tree, leaf) in enumerate(ref.positions(trace["position"])):
        value = bytes.fromhex(trace["layers"][layer - 1]["root"] if layer
                              else trace["fors_public_key"])
        counter = trace["layers"][layer]["counter"]
        digits = ref.digits_of(hashes.digit_hash(layer, tree, leaf, value, counter))
        chain = next(i for i, digit in enumerate(digits) if digit < ref.STEPS)
        at = wots[layer] + ref.COUNTER_BYTES + N * chain
        advanced = hashes.chain(layer, tree, leaf, chain, base_signature[at:at + N],
                                digits[chain], digits[chain] + 1)
        with_reground(f"layer{layer}-chain-{chain}-advanced",
                      f"Chain value {chain} of layer {layer}, digit {digits[chain]}, hashed one "
                      "step further, as if its digit were one larger.", base_key, MESSAGE32,
                      patch(base_signature, at, advanced))
        second, _ = ref.smallest_counter(hashes, layer, tree, leaf, value, start=counter + 1)
        with_reground(f"layer{layer}-second-counter-with-the-first-chain-values",
                      f"The counter of layer {layer} replaced by the second qualifying counter, "
                      f"{second}, while the chain values stay those of the first, {counter}.",
                      base_key, MESSAGE32, patch(base_signature, wots[layer], ref.be32(second)))
        negative(f"layer{layer}-counter-plus-1", f"The counter of layer {layer} incremented.",
                 base_key, MESSAGE32, patch(base_signature, wots[layer], ref.be32(counter + 1)))

    # vector-testing-6: other keys and the other mode.
    with_reground("another-key", "Checked against the key of the all-zero inputs.", zero_key,
                  MESSAGE32, base_signature)
    with_reground("public-key-halves-swapped", "Checked against PK.root || S.",
                  base_key[N:] + base_key[:N], MESSAGE32, base_signature)
    with_reground("regular-signature-under-the-custody-key",
                  "Checked against the key of the same secret and public seed in the custody "
                  "mode.", custody_key, MESSAGE32, base_signature)
    with_reground("custody-signature-under-the-regular-key",
                  "custody-32-byte-message checked against the key of the same secret and "
                  "public seed in the regular mode.", base_key, MESSAGE32,
                  signed["custody-32-byte-message"]["signature"], "custody-32-byte-message")
    for case, signature in (("signature-all-zero", bytes(ref.SIGNATURE_BYTES)),
                            ("signature-all-0xff", b"\xff" * ref.SIGNATURE_BYTES)):
        with_reground(case, "A constant signature.", base_key, MESSAGE32, signature, None)
    with_reground("layers-0-and-1-swapped", "The layer 0 and layer 1 blocks exchanged.",
                  base_key, MESSAGE32,
                  base_signature[:wots[0]] + base_signature[wots[1]:wots[2]]
                  + base_signature[wots[0]:wots[1]] + base_signature[wots[2]:])

    # vector-testing-4: each high-counter signature with its counter bytes reversed.
    for case, _, rules, _ in high_counters:
        [layer] = rules
        signature = signed[case]["signature"]
        at = wots[layer]
        negative(f"{case}-reversed",
                 f"{case} with the four counter bytes of layer {layer} reversed.", base_key,
                 MESSAGE32,
                 patch(signature, at, signature[at:at + ref.COUNTER_BYTES][::-1]), case)

    root = sum(item["reason"] == "root-mismatch" for item in negatives)
    assert 5 * root >= 2 * len(negatives), (root, len(negatives))
    assert len({item["name"] for item in positives + negatives}) == len(positives + negatives)

    head = header(table, version)
    return {
        "positive.json": dump({**head, "notes": POSITIVE_NOTES}, "cases", positives),
        "negative.json": dump({**head, "notes": NEGATIVE_NOTES, "reasons": REASONS}, "cases",
                              negatives),
        "hash_roles.json": dump({**head, "notes": HASH_ROLE_NOTES}, "entries",
                                hash_role_entries(table)),
    }


def sha256sums(files):
    """The ten lines generate_vectors.py writes, then every other file but SHA256SUMS."""
    first = files["SHA256SUMS"].decode()
    listed = {line.split("  ", 1)[1] for line in first.splitlines()}
    rest = "".join(f"{hashlib.sha256(files[name]).hexdigest()}  {name}\n"
                   for name in sorted(files) if name != "SHA256SUMS" and name not in listed)
    return (first + rest).encode()


def generate(table, version, workers):
    """Every file under vectors/, by name."""
    files = gv.generate(table, version, workers)
    files.update(generate_zip_files(table, version, workers))
    files["SHA256SUMS"] = sha256sums(files)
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
    files = generate(args.table, args.crate_version or gv.crate_version(), args.workers)
    if args.check:
        stale = [name for name, data in sorted(files.items())
                 if not (args.out / name).is_file() or (args.out / name).read_bytes() != data]
        extra = sorted({path.name for path in args.out.iterdir()} - set(files))
        for name in stale:
            print(f"{args.out / name} differs from the generator's output", file=sys.stderr)
        for name in extra:
            print(f"{args.out / name} is not a file the generator writes", file=sys.stderr)
        return 1 if stale or extra else 0
    args.out.mkdir(parents=True, exist_ok=True)
    for name, data in sorted(files.items()):
        (args.out / name).write_bytes(data)
    return 0


if __name__ == "__main__":
    sys.exit(main())
