"""Check the Ledger benchmark INFO layout against the first Rust fixture."""
import argparse
import hashlib

from bench_ledger import BACKENDS, KEYGEN, REFERENCE, SIGN, Bench, run_phases
from transport import App, SpeculosTransport


def check(port):
    app = App(SpeculosTransport("127.0.0.1", port, 60))
    bench = Bench(app, 10)
    app.send(KEYGEN, p2=BACKENDS.index("thumb"), data=bytes(4))
    _, _, pk, counts, tries = run_phases(bench, keygen=True)
    # The 512 top leaves need 511 live parents and seven pruned parents.
    setup = dict(F=217088, T=512, Tblk=4608, dig=0, msg=0, H=511 + 7)
    if counts != setup or tries != (0, 0, 0, 0):
        raise ValueError(f"unexpected setup counters {counts}, tries {tries}")

    app.send(SIGN)
    _, signature, signing_pk, counts, tries = run_phases(bench, keygen=False)
    if signing_pk != pk or (pk.hex(), hashlib.sha256(signature).hexdigest()) != REFERENCE[0]:
        raise ValueError("benchmark key or signature differs from the Rust fixture")
    # The bottom tree has 127 live parents and two pruned parents, the middle tree 255 and one.
    parents = 15 * (2048 - 1) + (127 + 2) + (255 + 1)
    # F: fifteen FORS trees of 2,048 secrets and leaves plus the chosen secret again, three
    # one-time signatures, and the 128 + 256 live lower one-time keys.
    fors = 15 * (2 * 2048 + 1)
    lower_keys = 128 + 256
    signing = dict(F=fors + 3 * (53 + 232) + lower_keys * 53 * 8, T=lower_keys + 1,
                   Tblk=lower_keys * 9 + 3, dig=21278, msg=1230, H=parents)
    if counts != signing or tries != (1230, 7846, 13396, 36):
        raise ValueError(f"unexpected signing counters {counts}, tries {tries}")
    print("Benchmark key, signature, six hash counts and four try counts matched.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--port", type=int, default=9999)
    check(parser.parse_args().port)
