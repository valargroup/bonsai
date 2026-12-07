"""Checks that no two hash calls of the ZIP's hash table can share an input.

    python3 host/check_hash_templates.py [--table NAME]

Each call is a template of fixed bytes and named free fields. RFC 7693 puts the key length in
BLAKE2's parameter block, so unkeyed hashing and keyed hashing with each key length are
different functions; only calls to the same function with the same key length can collide.
For every such pair the script reports how their inputs differ:

  length       the two inputs never have the same length;
  fixed@k      both templates fix byte k, to different values;
  conditional  equality needs a free field to equal a fixed pattern; the script prints the
               field and the pattern, and each such pair needs an argument.

The script leaves the layer and type bytes of every address free, so its verdicts do not rely
on address contents. Two calls of one template differ by their address or counter, which the
ZIP argues separately.
"""
import argparse
import itertools

import reference as ref

# Message lengths to try: every short length, and those that line I up with T and the parent.
MESSAGE_LENGTHS = list(range(0, 260)) + [430, 1130]


def fixed(data):
    return [("fixed", byte, None) for byte in data]


def free(name, length):
    return [("free", None, f"{name}[{i}]") for i in range(length)]


def seeded(function, address, data):
    """F, the parent hash and T: S padded with zeros to one block, the address, the data."""
    block = ref.FUNCTIONS[function][1]
    return free("S", ref.N) + fixed(bytes(block - ref.N)) + address + data


def templates(table, message_length):
    """{(function, key length): {call: template}} for one message length; key length 0 is
    unkeyed."""
    address, seed, message = free("A", 22), free("S", ref.N), free("M", message_length)
    calls = {
        "F": (table.f, 0, seeded(table.f, address, free("X", ref.N))),
        "parent": (table.parent, 0, seeded(table.parent, address, free("X", 2 * ref.N))),
        "T18": (table.fors_roots, 0, seeded(table.fors_roots, address,
                                            free("X", ref.FORS_TREES * ref.N))),
        "T53": (table.chain_ends, 0, seeded(table.chain_ends, address,
                                            free("X", ref.CHAINS * ref.N))),
        "digit": (table.digit, 0, fixed(ref.DIGIT_LABEL) + seed + address + free("V", ref.N)
                  + free("c", ref.COUNTER_BYTES)),
        "I": (table.message, 0, fixed(ref.MSG_LABEL) + free("R", ref.N) + seed
              + free("root", ref.N) + message),
        "D": (table.message, 0, fixed(ref.DGST_LABEL) + free("R", ref.N) + seed
              + free("I", 64) + fixed(bytes(4))),
        "P": (table.parameters, 0, fixed(ref.parameter_block(table))),
        "derivation": (table.keyed, 2 * ref.N, fixed(ref.KEY_LABEL) + free("mode", 1)
                       + free("role", 1) + free("paramHash", 64)),
        "randomizer": (table.keyed, ref.N, seed + fixed(ref.MSG_LABEL) + message
                       + free("c", ref.COUNTER_BYTES)),
        "sibling": (table.keyed, ref.N, seed + fixed(ref.SIBLING_LABEL) + address),
    }
    groups = {}
    for name, (function, key_length, template) in calls.items():
        groups.setdefault((function, key_length), {})[name] = template
    return groups


def compare(first, second):
    """("length" | "fixed@k" | "conditional", conditions). Each condition is (offset, call,
    field byte, value): the free byte of one call must equal the fixed byte of the other."""
    (name_a, a), (name_b, b) = first, second
    if len(a) != len(b):
        return "length", None
    conditions = []
    for at, (x, y) in enumerate(zip(a, b)):
        if x[0] == "fixed" and y[0] == "fixed" and x[1] != y[1]:
            return f"fixed@{at}", None
        if x[0] == "free" and y[0] == "fixed":
            conditions.append((at, name_a, x[2], y[1]))
        elif x[0] == "fixed" and y[0] == "free":
            conditions.append((at, name_b, y[2], x[1]))
    return "conditional", conditions


def summarise(conditions):
    """Groups byte conditions by field: 'T18.S[0..20 of input] == ...'."""
    groups = {}
    for at, call, name, value in conditions:
        groups.setdefault(f"{call}.{name.split('[')[0]}", []).append((at, value))
    parts = []
    for field, items in groups.items():
        need = bytes(value for _, value in items)
        shown = need.hex() if len(set(need)) > 1 else f"{need[:1].hex()} x {len(need)}"
        if len(need) > 4 and all(32 <= c < 127 for c in need):
            shown = repr(need.decode())
        parts.append(f"{field}[{items[0][0]}..{items[-1][0] + 1} of input] == {shown}")
    return "; ".join(parts)


def check(table):
    """{(call, call): ("separated", kinds) | ("conditional", {message length: summary})}."""
    separated, conditional = {}, {}
    for length in MESSAGE_LENGTHS:
        for group in templates(table, length).values():
            for (name_a, a), (name_b, b) in itertools.combinations(group.items(), 2):
                kind, conditions = compare((name_a, a), (name_b, b))
                if kind == "conditional":
                    conditional.setdefault((name_a, name_b), {})[length] = summarise(conditions)
                else:
                    separated.setdefault((name_a, name_b), set()).add(kind)
    out = {pair: ("separated", kinds) for pair, kinds in separated.items()
           if pair not in conditional}
    out.update({pair: ("conditional", lengths) for pair, lengths in conditional.items()})
    return out


def main():
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--table", choices=sorted(ref.TABLES), default="parents-blake2s")
    table = ref.TABLES[parser.parse_args().table]
    for (a, b), (verdict, detail) in sorted(check(table).items()):
        if verdict == "separated":
            print(f"separated   {a} vs {b}: {', '.join(sorted(detail))}")
        else:
            length, text = next(iter(detail.items()))
            lengths = f"|M| = {length}" if len(detail) == 1 else f"{len(detail)} lengths of M"
            print(f"CONDITIONAL {a} vs {b} ({lengths}): equal only if {text}")


if __name__ == "__main__":
    main()
