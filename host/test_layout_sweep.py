import unittest

from layout_sweep import CURRENT, SHORT_LISTS, THREE_CHILD


class LayoutSweep(unittest.TestCase):
    def test_current_layout_matches_the_verifier_and_the_wire_format(self):
        """W375: 327 BLAKE2s and 48 BLAKE2b compressions, and a 9,134-byte signature."""
        self.assertEqual(CURRENT.compressions(), (327, 48))
        self.assertEqual(CURRENT.signature_bytes(), 9134)
        self.assertAlmostEqual(CURRENT.margin("custody"), 147.3, delta=0.05)
        self.assertAlmostEqual(CURRENT.margin("regular"), 152.6, delta=0.05)

    def test_short_lists_change_only_the_list_hash(self):
        self.assertEqual(SHORT_LISTS.compressions(), (327 + 6 + 82, 2))
        self.assertEqual(SHORT_LISTS.signature_bytes(), CURRENT.signature_bytes())
        self.assertEqual(SHORT_LISTS.margin("custody"), CURRENT.margin("custody"))

    def test_three_child_layout_keeps_the_margin(self):
        self.assertEqual(THREE_CHILD.compressions(), (344, 2))
        self.assertEqual(THREE_CHILD.signature_bytes(), 9890)
        for mode in ("custody", "regular"):
            self.assertGreaterEqual(THREE_CHILD.margin(mode), CURRENT.margin(mode))

    def test_circuit_estimate_tracks_the_benchmark(self):
        """Measured totals: 3,578,811, 3,373,597 and 2,860,103 committed bits."""
        for layout, measured in ((CURRENT, 3_578_811), (SHORT_LISTS, 3_373_597),
                                 (THREE_CHILD, 2_860_103)):
            self.assertAlmostEqual(layout.circuit_bits() / measured, 1, delta=0.01)


if __name__ == "__main__":
    unittest.main()
