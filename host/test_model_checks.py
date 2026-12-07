"""scheme-testing-7: the exact models reproduce the published lifetime and search-rate figures."""
import re
import unittest
from decimal import Decimal
from pathlib import Path

import model_checks as model

SPEC = (Path(__file__).resolve().parents[1] / "docs" / "spec.md").read_text()


class Lifetime(unittest.TestCase):
    def test_inclusion_exclusion_matches_exhaustive_enumeration(self):
        for signatures in range(5):
            with self.subTest(signatures=signatures):
                self.assertEqual(model.coverage(signatures, 2, 4, 2, 2, 90),
                                 model.enumerate_small(signatures))

    def test_budget_figures_of_the_specification(self):
        """docs/spec.md "Signing budget" table, to one decimal place."""
        rows = re.findall(r"\| (Regular|Custody) \| 2\^(\d+)(?: \(budget\))? \| 2\^−([\d.]+) \|",
                          SPEC)
        self.assertEqual(len(rows), 7)
        for profile, exponent, bits in rows:
            with self.subTest(profile=profile, exponent=exponent):
                computed = model.security_bits(profile.lower(), 1 << int(exponent))
                self.assertEqual(round(computed, 1), Decimal(bits))

    def test_budgets_hold_160_bits(self):
        """The signature ZIP: 162.8 bits at the regular budget and 163.5 at the high-volume
        budget, falling to 160 near 2^21.5 and 2^28.8 signatures."""
        self.assertEqual(round(model.security_bits("regular", 1 << 21), 1), Decimal("162.8"))
        self.assertEqual(round(model.security_bits("custody", 1 << 28), 1), Decimal("163.5"))
        for profile, crossing in (("regular", Decimal(2) ** Decimal("21.5")),
                                  ("custody", Decimal(2) ** Decimal("28.8"))):
            below, above = int(crossing * Decimal("0.97")), int(crossing * Decimal("1.03"))
            self.assertGreater(model.security_bits(profile, below), 160)
            self.assertLess(model.security_bits(profile, above), 160)


class CounterRate(unittest.TestCase):
    def test_one_counter_in_4141_qualifies(self):
        trials = model.counter_trials()
        self.assertEqual(round(trials, 2), Decimal("4140.62"))
        self.assertIn("about 4,141 trials per layer", SPEC)


if __name__ == "__main__":
    unittest.main()
