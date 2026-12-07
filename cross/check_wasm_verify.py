"""device-testing-26: the WebAssembly verifier under Wasmtime.

Builds the crate's verifier for `wasm32-unknown-unknown` and runs every case at eight
consecutive offsets of linear memory. The cases:
- the 27 labelled cases of `vectors/kat.json` (6 valid, 21 invalid);
- the ten numbered vectors, which it must accept;
- per numbered vector, five negative controls it must reject: one byte appended to the message,
  the signature one byte short and one byte long, and the key one byte short and one byte long.

Needs Python 3.11 or later, wasmtime (Python), and the `wasm32-unknown-unknown` target.
"""
import json
import sys
import tempfile
from pathlib import Path

from wasmtime import Config, Engine, Instance, Module, Store

from crate_build import ROOT, build_crate, link_entry

TARGET = "wasm32-unknown-unknown"
FUEL = 1 << 40


def cases(vectors):
    for case in json.loads((vectors / "kat.json").read_text())["cases"]:
        yield case["name"], *(bytes.fromhex(case[f]) for f in ("public_key", "message", "signature")), case["valid"]
    key = (vectors / "pk.bin").read_bytes()
    for number in range(130, 140):
        message = (vectors / f"{number}.msg").read_bytes()
        signature = (vectors / f"{number}.sig").read_bytes()
        yield f"{number}", key, message, signature, True
        yield f"{number}, message with one more byte", key, message + b"\x00", signature, False
        yield f"{number}, signature one byte short", key, message, signature[:-1], False
        yield f"{number}, signature one byte long", key, message, signature + b"\x00", False
        yield f"{number}, key one byte short", key[:-1], message, signature, False
        yield f"{number}, key one byte long", key + b"\x00", message, signature, False


def main():
    failures = []
    with tempfile.TemporaryDirectory() as directory:
        work = Path(directory)
        release = build_crate(TARGET, work)
        module_path = work / "verify.wasm"
        link_entry(TARGET, release, "wasm_verify.rs", module_path, "cdylib")
        config = Config()
        config.consume_fuel = True
        engine = Engine(config)
        store = Store(engine)
        store.set_fuel(FUEL)
        exports = Instance(store, Module.from_file(engine, str(module_path)), []).exports(store)
        start = exports["input_buffer"](store)
        memory, decide = exports["memory"], exports["decide"]
        counts = {True: 0, False: 0}
        for label, key, message, signature, expected in cases(ROOT / "vectors"):
            payload = key + message + signature
            for offset in range(8):
                memory.write(store, payload, start + offset)
                store.set_fuel(FUEL)
                got = decide(store, offset, len(key), len(message), len(signature))
                if bool(got) != expected:
                    failures.append(f"{label} at offset {offset}: {bool(got)}, expected {expected}")
            counts[expected] += 1
    print(f"wasmtime: {counts[True]} cases to accept and {counts[False]} to reject, at eight offsets each")
    if failures:
        print("device-testing-26 failures:", *failures[:20], sep="\n  ", file=sys.stderr)
        return 1
    print("device-testing-26: every decision matches")
    return 0


if __name__ == "__main__":
    sys.exit(main())
