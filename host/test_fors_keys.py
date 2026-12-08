import random
import unittest

from fors_keys import average_bits, key_bits


class ForsKeys(unittest.TestCase):
    def test_budgets_cross_160_bits_on_average(self):
        """The security notes' crossings: 2^21.12, 2^23.38 and 2^28.34 signatures at pruning sizes 9, 12 and 16."""
        self.assertAlmostEqual(average_bits(24, 21.12), 160.0, delta=0.05)
        self.assertAlmostEqual(average_bits(27, 23.38), 160.0, delta=0.05)
        self.assertAlmostEqual(average_bits(34, 28.34), 160.0, delta=0.05)

    def test_keys_spread_around_the_average(self):
        bits = key_bits(24, 21.12, 2000, random.Random(1))
        self.assertEqual(bits, sorted(bits))
        self.assertLess(bits[2], average_bits(24, 21.12))
        self.assertGreater(bits[-1], average_bits(24, 21.12))
        self.assertEqual(bits, key_bits(24, 21.12, 2000, random.Random(1)))
