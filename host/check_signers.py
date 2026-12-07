"""Checks that a signer followed the signing rules, given the key's secret.

A conforming signer takes the first randomizer candidate whose position the key holds
(candidate 0 for a high-volume key) and, at each layer, the smallest qualifying counter.
"""
import check_signatures
import reference as ref


def check(table, mode, secret, public_key, message, signature):
    """Rule violations of one signature, as strings."""
    pk_seed = public_key[:ref.N]
    _, sk_prf = ref.derive_secrets(table, secret, mode)
    violations = []
    for counter in range(1 << 32):
        value = ref.randomizer(table, sk_prf, pk_seed, message, counter)
        digest = ref.message_digest(table, value, public_key, message)
        _, position = ref.split_digest(digest)
        if mode == ref.HIGH_VOLUME or position & ref.REGULAR_POSITION_MASK == 0:
            break
    if value != signature[:ref.N]:
        violations.append(f"randomizer is not candidate {counter}, the first eligible one")
    for layer, tree, leaf, signed, used in check_signatures.one_time_signatures(
            public_key, message, signature, table):
        smaller = check_signatures.smallest_counter_below(public_key, layer, tree, leaf,
                                                          signed, used, table)
        if smaller is not None:
            violations.append(f"layer {layer} counter {used} is not the smallest; {smaller} is")
    return violations
