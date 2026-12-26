"""Reproduce the released Lite ICM frontier in LiteFrontier.lean.

Run from fv/ with Python 3. Use --mermaid to generate the PR charts.
All comparisons use integers, including at the 140-bit crossings. Only
display coordinates and logarithms use floats. Rows above 2^21 signatures
extrapolate the formula beyond the range of security_curve.
"""

import argparse
from math import log2

# Mode, log2 live count, standard signing budget, target, Lean's last140
MODES = [
    ("Custody", 21, 2**28, 1_000_000, 1_732_869),
    ("Regular", 17, 2**21, 100_000, 158_881),
]


def stirling_row(k):
    row = [1] + [0] * k
    for _ in range(k):
        row = [0] + [row[j - 1] + j * row[j] for j in range(1, k + 1)]
    return row


STIRLING = stirling_row(17)


def charge(live_bits, n):
    """ceil(2^154 * coverageBound 17 1024 L (2^26) n), with L = 2^live_bits."""
    # Clear the 17 powers of L in the Poisson moment. L/P cancels one L.
    # The residual exponent is 26 + 10*17 - 154 = 42.
    numerator = sum(s * n**j << (live_bits * (17 - j)) for j, s in enumerate(STIRLING))
    denominator = 1 << (42 + 16 * live_bits)
    return (numerator + denominator - 1) // denominator


def units(live_bits, n, extra=0):
    # Six query charges and one unit for wide errors, in 1/1024ths.
    return 6145 + charge(live_bits, n) + 1024 * extra


def bits(live_bits, n, extra=0):
    return 144 - log2(units(live_bits, n, extra) / 1024)


def crossing(live_bits, standard, extra=0):
    """Largest integer budget in the sweep with coefficient at most 16."""
    lo, hi = 0, standard + 1
    if units(live_bits, lo, extra) > 16 * 1024:
        return None
    while hi - lo > 1:
        mid = (hi + lo) // 2
        if units(live_bits, mid, extra) <= 16 * 1024:
            lo = mid
        else:
            hi = mid
    return lo


def mermaid():
    for name, live_bits, _, target, _ in MODES:
        budgets = [target * i // 10 for i in range(6, 21, 2)]
        labels = ", ".join(str(n // 1000) for n in budgets)
        values = ", ".join(f"{bits(live_bits, n):.2f}" for n in budgets)
        print(f'''```mermaid
xychart-beta
    title "Lite {name.lower()} • ICM lower bound"
    x-axis "Signatures per key (thousands)" [{labels}]
    y-axis "Security (bits)" 136 --> 144
    line [{values}]
    line [{", ".join(["140"] * len(budgets))}]
```
''')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--mermaid", action="store_true", help="print the PR charts")
    parser.add_argument("--extra", type=int, default=0, help="extra guesses per paid query")
    parser.add_argument("--budget", type=int, nargs="+", default=[], help="also evaluate these budgets")
    args = parser.parse_args()
    if min([args.extra, *args.budget]) < 0:
        parser.error("budgets and extra cost must be nonnegative")
    if args.mermaid:
        if args.extra or args.budget:
            parser.error("the PR charts use fixed budgets and zero extra cost")
        mermaid()
        return
    print("mode,signing_budget,charge,extra,bound_bits,meets_140,in_proof_range")
    for name, b, standard, target, last in MODES:
        assert crossing(b, standard) == last
        assert units(b, target, 9) <= 16 * 1024
        end = crossing(b, standard, args.extra)
        budgets = {1 << j for j in range(16, standard.bit_length())}
        budgets.update([target, *args.budget])
        if end is not None:
            budgets.update([end, end + 1])
        for n in sorted(budgets, reverse=True):
            passes = units(b, n, args.extra) <= 16 * 1024
            print(f"{name},{n},{charge(b, n)},{args.extra},{bits(b, n, args.extra):.6f},{passes},{n <= 2**21}")


if __name__ == "__main__":
    main()
