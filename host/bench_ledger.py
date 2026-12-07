"""Run the Keystone Bonsai bench on a Ledger running the `bench` build, printing its lines in the
Keystone format (`PQRESULT`, `PQTRACE`) so one parser reads both devices. See "Bench" in
docs/ledger.md.
"""
import argparse
import functools
import hashlib
import statistics
import struct
import time
from collections import defaultdict

from transport import App, HidTransport, SpeculosTransport
from verify import SIGNATURE_BYTES, address, seeded_hash, verify

MESSAGE = b"keystone pq signature benchmark "
NOP, HASH, KEYGEN, SIGN, STEP, READ, INFO = range(0x40, 0x47)
# Public keys and SHA-256 file fingerprints from the Rust reference signer.
REFERENCE = [
    ("0b16315c7f9aa5c0e30e293457729db8dbe6012c6bca40970389afd0637aafbb802abc75700de58e",
     "783a4220496acd26e8fa0e6e5a545e992611468a57797e15fae5b1faf55a2d5e"),
    ("0a16315c7e9aa5c0e20e293456729db8dae6012c9f63093cf8e0a2f197411b6de66435ceec1a0c3c",
     "c613995246fb614dd7dd873cccf53bd4a43f7f6fe518b082d45c4c1b9c61cf7c"),
    ("0916315c7d9aa5c0e10e293455729db8d9e6012c9d006a95e426377f61e87da0d0f73203a9379b44",
     "776b62e47b0ab2dd52b96a2a2fce0f39138c76f4c5b27120ab318b298dd04e08"),
    ("0816315c7c9aa5c0e00e293454729db8d8e6012c329c465bce385d7c0ca575824ae687c4a91f3f6e",
     "1ac828c8f1b61d1463e8c6c048a57575a4b717e0364c20acc1ae0d1ae41731c8"),
    ("0f16315c7b9aa5c0e70e293453729db8dfe6012c033892341f0540547700e3a911f2ec3a8cf4d6d1",
     "44bec5088d524f00bec8c7a553f1f92bd63598c9ea1268ce534dce520479041d"),
    ("0e16315c7a9aa5c0e60e293452729db8dee6012cfe39135fbd4ffe2c31289b236679d6bb2aca9a8e",
     "523b7de1813e07b9eac2df2cf3d87ccda5f29356aead12a9faea491bf38d11e8"),
    ("0d16315c799aa5c0e50e293451729db8dde6012c315aa3361487e51cccbe580ab61f33b54f3bec16",
     "69a71a1a9f1ad10e2dd00629a7552fcb9724e26e7807dbdc2aef94faa29e53fb"),
    ("0c16315c789aa5c0e40e293450729db8dce6012c2fc43f5fcc9f56c0446a90d7fe2d1a182d6b3346",
     "ed4e07c159d15c77b258c09d608ba116082dd8199d3525b28e9fd77f34b5495a"),
    ("0316315c779aa5c0eb0e29345f729db8d3e6012cd80bd655b92fa238b3ecd0fbd557621358fc902f",
     "74e87a566d0371c2f95545627313e910523dbfc53d253bbb12867d3c06122ed8"),
    ("0216315c769aa5c0ea0e29345e729db8d2e6012cbf27e913825fa4ac9a8889946fbf4d827427d979",
     "cb805f8363b1f43c23038c458da96555eadac24070c54823c2a86cef9c00d8d6"),
]
# Row names in the Keystone order, and how many compressions each row's command runs.
HASH_ROWS = (
    ("BLAKE2s block", 10_000),
    ("BLAKE2b block", 10_000),
    ("bonsai F", 10_000),
    ("bonsai T 2 nodes", 10_000),
    ("bonsai T 53 nodes", 9_000),
)


BACKENDS = ("reference", "fixed", "compact", "thumb")


class Bench:
    """Times commands to the bench app, less the round trip of an empty command."""

    def __init__(self, app, samples):
        self.app = app
        trips = []
        for _ in range(samples):
            start = time.perf_counter_ns()
            app.send(NOP)
            trips.append(time.perf_counter_ns() - start)
        self.round_trip = statistics.median(trips)
        self.spread = statistics.quantiles(trips, n=10)

    def timed(self, ins, p1=0, p2=0, data=b""):
        """Sends one command. Returns the reply and the device time in nanoseconds."""
        start = time.perf_counter_ns()
        reply = self.app.send(ins, p1, p2, data)
        return reply, max(0, time.perf_counter_ns() - start - self.round_trip)


def us(ns):
    """Whole microseconds, rounded down as on the Keystone."""
    return int(ns // 1000)


@functools.cache
def expected_row(row):
    """Recompute the digest independently with hashlib."""
    if row < 2:
        digest = (hashlib.blake2s, hashlib.blake2b)[row]
        return digest(b"\x5a" * (64 << row) * 10_000).digest()
    seed = b"\x5a" * 20
    if row == 2:
        f = seeded_hash(seed, hashlib.blake2s, 64)
        value = b"\x3c" * 20
        for step in range(10_000):
            value = f(address(0, 0, 0, 0, 0, step), value)
        return value
    t = seeded_hash(seed, hashlib.blake2b, 128)
    nodes, calls = (2, 10_000) if row == 3 else (53, 1_000)
    inputs = [b"\x3c" * 20] * nodes
    for index in range(calls):
        inputs[0] = t(address(0, 0, 2, 0, 1, index), b"".join(inputs))
    return inputs[0]


def hash_rows(bench):
    """Validate the returned bytes and report microseconds per block."""
    summary = {}
    for row, (name, blocks) in enumerate(HASH_ROWS):
        output, ns = bench.timed(HASH, row)
        if output != expected_row(row):
            raise ValueError(f"{name}: wrong output")
        print(f"PQRESULT {name} n=1 keygen_us=0 sign_us={us(ns)} verify_us=0 sig=0 pk=0",
              flush=True)
        summary[name] = ns / 1000 / blocks
    return summary


def field(code, arg, keygen):
    """The Keystone trace field a phase's time belongs to."""
    if code in (1, 2, 3):
        name = ("leaves", "merkle", "pruned")[code - 1]
        return name if keygen else f"t{arg}_{name}"
    return {0: "secrets", 4: "rand", 5: "fors", 6: f"w{arg}_search", 7: f"w{arg}_chain",
            8: "paths"}[code]


def run_phases(bench, keygen):
    """Steps through every phase. Returns each field's time and the signature bytes."""
    times = defaultdict(int)
    output = bytearray()
    more = True
    while more:
        (code, arg, more), ns = bench.timed(STEP)
        times[field(code, arg, keygen)] += ns
        while chunk := bench.app.send(READ):
            output += chunk
    info = bench.app.send(INFO)
    counts = dict(zip(("F", "T", "Tblk", "dig", "msg"), struct.unpack(">5I", info[40:60])))
    return times, bytes(output), info[:40], counts, struct.unpack(">4I", info[60:76])


def trace_line(scheme, step, iteration, times, counts, fields):
    """One `PQTRACE` line. Host-timed phases leave no time outside them, so total = phases."""
    total = sum(times.values())
    body = " ".join(fields + [f"phases_us={us(total)}"]
                    + [f"{name}={value}" for name, value in counts.items()])
    return f"PQTRACE {scheme} {step} it={iteration + 1} total_us={us(total)} {body}"


def regular(bench, iterations, backends):
    """Sets up a key and signs, `iterations` times, tracing each step as the Keystone does."""
    samples = {name: ([], []) for name in backends}
    for iteration in range(iterations):
        for name in backends:
            one_pair(bench, iteration, name, *samples[name])
        backends = backends[1:] + backends[:1]
    for name, (keygens, signs) in samples.items():
        print(f"PQRESULT bonsai regular blake2 {name} n={iterations} "
              f"keygen_us={us(statistics.median(keygens))} "
              f"sign_us={us(statistics.median(signs))} verify_us=0 sig={SIGNATURE_BYTES} pk=40",
              flush=True)


def one_pair(bench, iteration, name, keygens, signs):
    """Check the short hash and a full signature for this backend and matched input."""
    scheme = f"bonsai regular blake2 {name}"
    backend = BACKENDS.index(name)
    output, ns = bench.timed(HASH, 2, backend)
    if output != expected_row(2):
        raise ValueError(f"{name}: wrong F output")
    print(f"PQF {name} it={iteration + 1} calls=10000 total_us={us(ns)}", flush=True)
    # KEYGEN derives the public seed and hashes its block, so its time counts as key setup.
    _, start_ns = bench.timed(KEYGEN, p2=backend, data=iteration.to_bytes(4, "big"))
    times, _, pk, counts, _ = run_phases(bench, keygen=True)
    times["secrets"] += start_ns
    keygens.append(sum(times.values()))
    fields = [f"{name}_us={us(times[name])}" for name in ("secrets", "leaves", "merkle", "pruned")]
    print(trace_line(scheme.replace(" ", "-"), "keygen", iteration, times, counts, fields),
          flush=True)
    bench.app.send(SIGN)
    times, signature, _, counts, tries = run_phases(bench, keygen=False)
    message = MESSAGE[:28] + iteration.to_bytes(4, "big")
    if len(signature) != SIGNATURE_BYTES or not verify(pk, message, signature):
        raise ValueError(f"{scheme} iteration {iteration + 1}: signature does not verify")
    if iteration < len(REFERENCE) and (pk.hex(), hashlib.sha256(signature).hexdigest()) != \
            REFERENCE[iteration]:
        raise ValueError(f"{scheme} iteration {iteration + 1}: differs from the reference signer")
    signs.append(sum(times.values()))
    fields = [f"rand_us={us(times['rand'])}", f"rand_tries={tries[0]}",
              f"fors_us={us(times['fors'])}"]
    for layer in range(3):
        fields += [f"w{layer}_search_us={us(times[f'w{layer}_search'])}",
                   f"w{layer}_tries={tries[1 + layer]}",
                   f"w{layer}_chain_us={us(times[f'w{layer}_chain'])}"]
        if layer < 2:
            fields += [f"t{layer}_{name}_us={us(times[f't{layer}_{name}'])}"
                       for name in ("leaves", "merkle", "pruned")]
    fields.append(f"paths_us={us(times['paths'])}")
    print(trace_line(scheme.replace(" ", "-"), "sign", iteration, times, counts, fields),
          flush=True)


def main():
    """Run the hash rows and regular signer."""
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--port", type=int, default=9999, help="localhost Speculos APDU port")
    parser.add_argument("--usb", action="store_true", help="the bench app running on a device")
    parser.add_argument("--iterations", type=int, default=10, help="key setups and signatures")
    parser.add_argument("--backends", nargs="+", choices=BACKENDS, default=["reference"],
                        help="rotate the listed F implementations on each matched input")
    args = parser.parse_args()
    if args.iterations < 1 or len(set(args.backends)) != len(args.backends):
        parser.error("choose distinct backends and a positive iteration count")
    transport = HidTransport() if args.usb else SpeculosTransport("127.0.0.1", args.port, 600)
    bench = Bench(App(transport), 50)
    print(f'PQRUN schemes=blake2 iterations={args.iterations} options="ledger, host-timed phases, '
          f'round trip {us(bench.round_trip)} us subtracted (p10 {us(bench.spread[0])}, '
          f'p90 {us(bench.spread[-1])})"', flush=True)
    summary = hash_rows(bench)
    regular(bench, args.iterations, args.backends)
    for name, cost in summary.items():
        print(f"# {name}: {cost:.2f} us per block")


if __name__ == "__main__":
    main()
