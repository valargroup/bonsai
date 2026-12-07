"""Exact models behind the lifetime and search-rate figures of docs/spec.md and the ZIP.

    python3 host/model_checks.py

Prints the forger's chance per guess, in bits, for each profile and signature count, and the
mean number of one-time counters a signer tries per layer.
"""
from decimal import Decimal, localcontext
from itertools import product
from math import comb

D = Decimal

FORS_TREES = 18
FORS_LEAVES = 1 << 10
POSITIONS = 1 << 32
# A regular key signs at 2^23 positions: 7 + 7 + 9 live bits of 32.
LIVE_POSITIONS = {"regular": 1 << 23, "custody": POSITIONS}
CHAINS, DIGIT_VALUES, DIGIT_SUM = 53, 8, 232


def coverage(signatures, live, full, trees, leaves, precision=160):
    """The chance that one fresh digest lands on leaves that `signatures` earlier signatures
    already revealed, averaged over signing histories, by inclusion-exclusion over the trees
    a forger must cover. Each signature picks one of `live` positions uniformly and one leaf
    per tree; a fresh digest picks one of `full` positions."""
    with localcontext() as context:
        context.prec = precision
        total = D(0)
        for subset in range(trees + 1):
            # A signature misses every leaf of the subset when its position differs or when
            # all of the subset's leaves at that position differ.
            at_position = (1 - 1 / D(leaves)) ** subset
            miss = 1 - (1 - at_position) / live
            total += (-1) ** subset * comb(trees, subset) * miss ** signatures
        return total * live / full


def enumerate_small(signatures):
    """coverage() for two live positions of four and two binary trees, by enumerating every
    history and every fresh digest."""
    views = list(product(range(2), range(2), range(2)))
    covered = 0
    for history in product(views, repeat=signatures):
        for position, first, second in product(range(4), range(2), range(2)):
            seen = [(a, b) for p, a, b in history if p == position]
            if any(a == first for a, _ in seen) and any(b == second for _, b in seen):
                covered += 1
    return D(covered) / (len(views) ** signatures * 16)


def security_bits(profile, signatures):
    """-log2 of the forger's chance per guess."""
    with localcontext() as context:
        context.prec = 160
        chance = coverage(signatures, LIVE_POSITIONS[profile], POSITIONS, FORS_TREES, FORS_LEAVES)
        return -chance.ln() / D(2).ln()


def qualifying_digit_vectors():
    """Digit vectors of 53 base-8 digits that sum to 232, by dynamic programming."""
    ways = [1]
    for _ in range(CHAINS):
        expanded = [0] * (len(ways) + DIGIT_VALUES - 1)
        for previous, count in enumerate(ways):
            for digit in range(DIGIT_VALUES):
                expanded[previous + digit] += count
        ways = expanded
    assert sum(ways) == DIGIT_VALUES ** CHAINS
    return ways[DIGIT_SUM]


def counter_trials():
    """Mean counters tried per layer: a 160-bit G qualifies when its leading bit is zero, which
    leaves 8^53 equally likely digit vectors, and they sum to 232."""
    with localcontext() as context:
        context.prec = 40
        return D(2) ** 160 / qualifying_digit_vectors()


def main():
    print("profile,signatures,bits")
    for profile, exponents in (("regular", (21, 24, 26, 28)), ("custody", (28, 30, 32))):
        for exponent in exponents:
            print(f"{profile},2^{exponent},{security_bits(profile, 1 << exponent):.3f}")
    print(f"mean counter trials per layer,{counter_trials():.3f}")


if __name__ == "__main__":
    main()
