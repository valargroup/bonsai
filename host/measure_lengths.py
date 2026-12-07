"""Time the initial search and full signature on a Nano S Plus with public fixture key zero."""
import argparse
import csv
import hashlib
import json
from pathlib import Path
from time import perf_counter

from measure_ledger import TimedApp, VECTORS
from sign_fixture import FORS_END, fixture_message, setup_key, sign
from transport import HidTransport
from verify import HEIGHTS, MESSAGE_LABEL, NODE_BYTES, WOTS_BYTES, WOTS_COUNTER_BYTES, message_digest


PRUNED_POSITION_BITS = 0xFE008080  # Positions outside the regular key’s live subtrees.


class SearchTimer(TimedApp):
    def send(self, ins, p1=0, p2=0, data=b""):
        start = perf_counter()
        response = super().send(ins, p1, p2, data)
        if ins == 0x25:
            self.search_time = self.last_response - start
        return response


def attempts(pk, message, signature):
    """Replay the public fixture's randomizer and read the three signed digit counters."""
    case = json.loads((VECTORS / "kat.json").read_text())["cases"][0]
    if bytes.fromhex(case["public_key"]) != pk:
        raise ValueError("expected public fixture key zero")
    prefix = hashlib.blake2b(pk[:NODE_BYTES] + MESSAGE_LABEL + message,
                             key=bytes.fromhex(case["derived_sk_prf"]))
    for counter in range(2**32):
        mac = prefix.copy()
        mac.update(counter.to_bytes(4, "big"))
        randomizer = mac.digest()[:NODE_BYTES]
        if message_digest(randomizer, pk, message) & PRUNED_POSITION_BITS == 0:
            if randomizer != signature[:NODE_BYTES]:
                raise ValueError("signature did not use the first live position")
            break
    else:
        raise ValueError("fixture has no live position")
    digits = []
    offset = FORS_END
    for height in reversed(HEIGHTS):
        digits.append(1 + int.from_bytes(signature[offset:offset + WOTS_COUNTER_BYTES], "big"))
        offset += WOTS_BYTES + height * NODE_BYTES
    return counter + 1, *digits


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    app = SearchTimer(HidTransport())
    with args.output.open("x", newline="") as out:
        writer = csv.writer(out, lineterminator="\n")
        writer.writerow(["label_bytes", "message_bytes", "number", "randomizer_attempts",
                         "digits_bottom", "digits_middle", "digits_top", "cache_fills",
                         "start_s", "sign_s", "signature_sha256"])
        pk, top = setup_key(app, 0)
        if pk != (VECTORS / "pk.bin").read_bytes():
            raise ValueError("device public key differs from the reference")
        for length in (52, 55):
            cache = {}
            for number in range(130, 140):
                cached = len(cache)
                start = perf_counter()
                signature = sign(app, pk, top, cache, number, length=length)
                elapsed = app.last_response - start
                message = fixture_message(number, length)
                counts = attempts(pk, message, signature)
                writer.writerow([len(MESSAGE_LABEL), length, number, *counts, len(cache) - cached,
                                 f"{app.search_time:.6f}", f"{elapsed:.6f}",
                                 hashlib.sha256(signature).hexdigest()])
                out.flush()
                print(f"{length} bytes, {number}, {counts[0]} attempts, {elapsed:.3f}s", flush=True)


if __name__ == "__main__":
    main()
