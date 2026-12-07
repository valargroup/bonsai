"""scheme-testing-10: under one hash function and key length, every pair of input templates
differs by length or by a fixed byte, except I against T, which the ZIP's "Rationale for the
hash inputs" separates by an argument about the public seed."""
import unittest

import check_hash_templates as templates
import reference as ref

# The calls each function takes, from the ZIP's hash table; the parent hash moves between
# BLAKE2s and BLAKE2b with the table.
BLAKE2S = {"F", "digit"}
BLAKE2B = {"T18", "T53", "I", "D", "P"}
KEYED_20 = {"randomizer", "sibling"}


def pairs(calls):
    return {tuple(sorted(pair)) for pair in
            ((a, b) for a in calls for b in calls if a < b)}


class Templates(unittest.TestCase):
    def check(self, table, short, long):
        verdicts = {tuple(sorted(pair)): verdict for pair, verdict in templates.check(table).items()}
        self.assertEqual(set(verdicts), pairs(short) | pairs(long) | pairs(KEYED_20))
        conditional = {pair for pair, (verdict, _) in verdicts.items() if verdict == "conditional"}
        t_calls = {"T18", "T53", "parent"} & long
        self.assertEqual(conditional, {tuple(sorted(("I", t))) for t in t_calls})
        for pair in conditional:
            t = next(call for call in pair if call != "I")
            for length, condition in verdicts[pair][1].items():
                # The T call's seed equals msgLabel, and bytes 20 to 79 of I, the randomizer
                # and the public key, are zero.
                self.assertIn(f"{t}.S[0..20 of input] == {ref.MSG_LABEL.decode()!r}", condition)
                for field in ("I.R[20..40", "I.S[40..60", "I.root[60..80"):
                    self.assertIn(f"{field} of input] == 00 x 20", condition)
        self.assertEqual(verdicts[("randomizer", "sibling")][1], {"fixed@33", "length"})
        self.assertEqual(verdicts[("D", "I")][1], {"fixed@13", "length"})
        self.assertEqual(verdicts[("I", "P")][1], {"fixed@0", "length"})

    def test_parents_under_blake2s(self):
        self.check(ref.PARENTS_BLAKE2S, BLAKE2S | {"parent"}, BLAKE2B)

    def test_parents_under_blake2b(self):
        self.check(ref.SIGNATURE_ZIP, BLAKE2S, BLAKE2B | {"parent"})

    def test_every_call_has_a_template(self):
        names = set()
        for group in templates.templates(ref.PARENTS_BLAKE2S, 0).values():
            names |= set(group)
        self.assertEqual(names, BLAKE2S | BLAKE2B | KEYED_20 | {"parent", "derivation"})

    def test_lengths_match_the_zip_table(self):
        lengths = {name: len(template)
                   for table in (ref.PARENTS_BLAKE2S, ref.SIGNATURE_ZIP)
                   for group in templates.templates(table, 0).values()
                   for name, template in group.items() if name not in ("parent", "P")}
        self.assertEqual(lengths, {"F": 106, "digit": 86, "T18": 510, "T53": 1210, "I": 80,
                                   "D": 128, "derivation": 85, "randomizer": 44, "sibling": 69})
        self.assertEqual(len(templates.templates(ref.PARENTS_BLAKE2S, 0)[("BLAKE2s-256", 0)]
                             ["parent"]), 126)
        self.assertEqual(len(templates.templates(ref.SIGNATURE_ZIP, 0)[("BLAKE2b-512", 0)]
                             ["parent"]), 190)
        self.assertEqual(len(templates.templates(ref.SIGNATURE_ZIP, 0)[("BLAKE2b-512", 0)]
                             ["P"]), 167)


if __name__ == "__main__":
    unittest.main()
