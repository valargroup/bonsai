"""Size a two-layer Bonsai layout: FORS margin, verification cost and signer time.

For each layout this prints the FORS margin at both signing lifetimes, the hash compressions a
verifier runs, an estimate of the bits the Hinoki binary circuit commits for them, the
signature size, and modelled Ledger Nano S Plus signing and setup times.

Margin. The model is the one in fors_keys.py: a forger's chance per guess, averaged over keys,
in bits, plus the forced zero bits of the digest. A custody key signs 1,000,000 times at all
2^20 positions. A regular key signs 100,000 times at its 2^17 live positions.

Circuit bits. The per-hash figures below were measured with the w375_fors benchmark in
zakura-core/common (cargo bench -p zakura-halo2-proofs --features unstable-hinoki --bench
w375_fors), with temporary products for carries and no shared address slots. They cover the
hashing a verifier does and leave out the message digest, the digit hashes and the routing of
chain values by digit, which no layout here changes. Combinations the benchmark did not build
are estimates from the same figures.

Signer time. One unit is a BLAKE2s compression on the device, and a BLAKE2b compression is
taken as three. The rate comes from the one measured W375 signature (7.15 s). Times for other
layouts are estimates, not measurements.

Run `python3 layout_sweep.py` from this directory for the named layouts, or with `--sweep` to
list, for each FORS tree shape, the fewest trees that keep the current margin.
"""
import argparse
import dataclasses
import math

from fors_keys import poisson_probabilities

NODE_BYTES = 18
HEIGHTS = (9, 11)  # Bottom tree, then top tree.
LIVE_HEIGHTS = (7, 10)  # The part of each tree a regular key builds.
FORCED_ZERO_BITS = 6
CHAINS = 144
LIFETIMES = {"custody": 1_000_000, "regular": 100_000}

# Committed bits per hash, measured as described above.
FORS_LEAF_BITS = 7_185  # One BLAKE2s block over an address and one secret.
CHAIN_STEP_BITS = {22: 7_255, 10: 7_110}  # The same block for a chain step, by address bytes.
TWO_CHILD_PARENT_BITS = 8_213
THREE_CHILD_PARENT_BITS = 8_821  # Includes the wider child selector and the base-three index.
SHORT_LIST_BLOCK_BITS = 8_651  # BLAKE2s, 64 bytes of a list per block.
LONG_LIST_BLOCK_BITS = 21_112  # BLAKE2b, 128 bytes of a list per block.
SHORT_SEED_BITS, LONG_SEED_BITS = 7_021, 16_476

DEVICE_LONG_UNITS = 3
MEASURED_SIGNING_SECONDS = 7.15


@dataclasses.dataclass(frozen=True)
class Layout:
    name: str
    trees: int = 18  # FORS trees opened by one signature.
    leaf_bits: int = 10  # Digest bits that select a leaf in one FORS tree.
    children: int = 2  # Children hashed into one FORS parent.
    levels: int = 10  # Parents between a FORS leaf and its root.
    address_bytes: int = 22
    short_lists: bool = False  # Hash public key lists with BLAKE2s in place of BLAKE2b.
    digit_sum: int = 91

    def margin(self, mode):
        """Bits of a forger's chance per guess, averaged over keys, at the mode's lifetime."""
        positions = 2 ** sum(HEIGHTS)
        live = positions if mode == "custody" else 2 ** sum(LIVE_HEIGHTS)
        probabilities, _ = poisson_probabilities(LIFETIMES[mode] / live)
        miss = 1 - 2.0 ** -self.leaf_bits
        used = sum(p * (1 - miss ** r) ** self.trees for r, p in enumerate(probabilities))
        return FORCED_ZERO_BITS + math.log2(positions / live) - math.log2(used)

    @property
    def steps(self):
        """Chain values a verifier hashes per one-time signature: the zero digits."""
        return CHAINS - self.digit_sum

    def list_blocks(self, nodes):
        block = 64 if self.short_lists else 128
        return math.ceil((self.address_bytes + nodes * NODE_BYTES) / block)

    def compressions(self):
        """BLAKE2s and BLAKE2b compressions in one verification, as the trace counters count
        them: one per seeded state, two for the message digest, two for the digit hashes."""
        lists = self.list_blocks(self.trees) + 2 * self.list_blocks(CHAINS)
        short = 1 + self.trees + 2 * self.steps + self.trees * self.levels + sum(HEIGHTS) + 2
        return (short + lists, 2) if self.short_lists else (short, 1 + lists + 2)

    def circuit_bits(self):
        """Estimated committed bits for the hashing, and the signature bytes, which are also
        committed as circuit inputs."""
        parent = TWO_CHILD_PARENT_BITS if self.children == 2 else THREE_CHILD_PARENT_BITS
        lists = self.list_blocks(self.trees) + 2 * self.list_blocks(CHAINS)
        list_bits = SHORT_LIST_BLOCK_BITS if self.short_lists else LONG_LIST_BLOCK_BITS
        seeds = SHORT_SEED_BITS + (0 if self.short_lists else LONG_SEED_BITS)
        hashes = self.trees * FORS_LEAF_BITS
        hashes += 2 * self.steps * CHAIN_STEP_BITS[self.address_bytes]
        hashes += self.trees * self.levels * parent + sum(HEIGHTS) * TWO_CHILD_PARENT_BITS
        return seeds + hashes + lists * list_bits + 8 * self.signature_bytes()

    def signature_bytes(self):
        opening = 1 + self.levels * (self.children - 1)
        one_time = 4 + CHAINS * NODE_BYTES
        return NODE_BYTES * (1 + self.trees * opening + sum(HEIGHTS)) + 2 * one_time

    def one_time_key_units(self):
        """Device work to derive one one-time public key: secrets, chain steps and the list."""
        list_units = 1 if self.short_lists else DEVICE_LONG_UNITS
        return 2 * CHAINS + self.list_blocks(CHAINS) * list_units

    def signing_units(self):
        """Device work for one regular signature: both searches, the FORS trees and one
        bottom tree. The top tree's path comes from the host's cache."""
        leaves = self.children ** self.levels
        forest = self.trees * (2 * leaves + (leaves - 1) // (self.children - 1))
        bottom = 2 ** LIVE_HEIGHTS[0] * (self.one_time_key_units() + 1)
        digit_search = 2 * 2 ** CHAINS / math.comb(CHAINS, self.digit_sum)
        pruned_bits = sum(HEIGHTS) - sum(LIVE_HEIGHTS)
        randomizer_search = 2 ** (FORCED_ZERO_BITS + pruned_bits) * 2 * DEVICE_LONG_UNITS
        return forest + bottom + digit_search + randomizer_search

    def setup_units(self):
        """Device work to build a regular key's top tree."""
        return 2 ** LIVE_HEIGHTS[1] * (self.one_time_key_units() + 1)


CURRENT = Layout("current (W375)")
SHORT_LISTS = dataclasses.replace(CURRENT, name="A: lists in BLAKE2s", short_lists=True)
THREE_CHILD = Layout("B: A + three-child FORS", trees=16, leaf_bits=11, children=3, levels=7,
                     address_bytes=10, short_lists=True)
NAMED = (CURRENT, SHORT_LISTS, THREE_CHILD)
UNITS_PER_SECOND = CURRENT.signing_units() / MEASURED_SIGNING_SECONDS


def sweep():
    """For each FORS tree shape, the fewest trees that keep the current margins, with BLAKE2s
    lists. Cheapest circuit first. Three children need the ten-byte address."""
    floor = {mode: CURRENT.margin(mode) for mode in LIFETIMES}
    found = []
    for children, address_bytes in ((2, 22), (3, 10)):
        for levels in range(5, 13):
            leaf_bits = int(math.log2(children ** levels))
            for trees in range(8, 30):
                layout = Layout(f"{trees} trees, {children} children, {levels} levels", trees,
                                leaf_bits, children, levels, address_bytes, short_lists=True)
                if all(layout.margin(mode) >= floor[mode] for mode in LIFETIMES):
                    found.append(layout)
                    break
    return sorted(found, key=Layout.circuit_bits)


def row(layout):
    short, long = layout.compressions()
    return (f"| {layout.name} | {layout.margin('custody'):.1f} / {layout.margin('regular'):.1f} | "
            f"{short} + {long} | {layout.circuit_bits():,} | "
            f"{CURRENT.circuit_bits() - layout.circuit_bits():,} | {layout.signature_bytes():,} | "
            f"{layout.signing_units() / UNITS_PER_SECOND:.1f} | "
            f"{layout.setup_units() / UNITS_PER_SECOND:.1f} |")


def main():
    parser = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    parser.add_argument("--sweep", action="store_true", help="list tree shapes, cheapest first")
    args = parser.parse_args()
    print("| Layout | Margin, custody / regular | BLAKE2s + BLAKE2b | Circuit bits | Saved | "
          "Signature bytes | Signing (s) | Setup (s) |")
    print("| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |")
    for layout in sweep() if args.sweep else NAMED:
        print(row(layout))


if __name__ == "__main__":
    main()
