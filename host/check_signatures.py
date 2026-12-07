"""A public auditor of signatures: reads only public keys, messages and signatures.

    python3 host/check_signatures.py FILE...

Each FILE holds one JSON object per line with hex "public_key", "message" and "signature".
The auditor reports every one-time key (layer, tree, leaf of one public key) that signed two
values, or one value with two counters, and every counter for which a smaller counter would
have qualified. An honest signer produces neither.
"""
import json
import sys

import reference as ref

TABLE = ref.PARENTS_BLAKE2S


def one_time_signatures(public_key, message, signature, table=TABLE):
    """[(layer, tree, leaf, signed value, counter)] read from public data."""
    trace = {}
    ref.verify_reason(table, public_key, message, signature, trace)
    out = []
    for layer, (tree, leaf) in enumerate(ref.positions(trace["position"])):
        value = (trace["layers"][layer - 1]["root"] if layer else trace["fors_public_key"])
        at = ref.layer_offset(layer)
        counter = int.from_bytes(signature[at:at + ref.COUNTER_BYTES], "big")
        out.append((layer, tree, leaf, value, counter))
    return out


def smallest_counter_below(public_key, layer, tree, leaf, value, counter, table=TABLE):
    """The smallest qualifying counter below `counter`, or None."""
    hashes = ref.Hashes(table, public_key[:ref.N])
    value = bytes.fromhex(value)
    for candidate in range(counter):
        if ref.digit_check(hashes.digit_hash(layer, tree, leaf, value, candidate)) is None:
            return candidate
    return None


def audit(entries, table=TABLE):
    """Violations in (public key, message, signature) triples, as strings."""
    ledger, violations = {}, []
    for number, (public_key, message, signature) in enumerate(entries):
        for layer, tree, leaf, value, counter in one_time_signatures(public_key, message,
                                                                     signature, table):
            key = (public_key.hex(), layer, tree, leaf)
            ledger.setdefault(key, set()).add((value, counter))
            smaller = smallest_counter_below(public_key, layer, tree, leaf, value, counter, table)
            if smaller is not None:
                violations.append(f"signature {number}: layer {layer} counter {counter} is not "
                                  f"minimal; {smaller} qualifies")
    for (public_key, layer, tree, leaf), signed in sorted(ledger.items()):
        values = {value for value, _ in signed}
        if len(values) > 1:
            violations.append(f"one-time key {layer}/{tree}/{leaf} of {public_key[:16]} signed "
                              f"{len(values)} values")
        elif len(signed) > 1:
            violations.append(f"one-time key {layer}/{tree}/{leaf} of {public_key[:16]} signed "
                              f"one value with {len(signed)} digit sets")
    return violations


def main():
    entries = []
    for path in sys.argv[1:]:
        with open(path) as lines:
            for line in lines:
                item = json.loads(line)
                entries.append(tuple(bytes.fromhex(item[k])
                                     for k in ("public_key", "message", "signature")))
    violations = audit(entries)
    print("\n".join(violations) or "no violations")
    sys.exit(1 if violations else 0)


if __name__ == "__main__":
    main()
