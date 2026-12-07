"""device-testing-16: replacing the key during a signature, on an already-running Speculos app.

After three `0x21 Next` responses of a key-0 signature, `0x24 Setup` of key 1 ends the old stream.
Until key 1's setup completes, `0x21`, `0x28`, `0x2c` and `0x25` return 0x6985 and `0x2b` returns
0x6a80. The replacement completes with a different public key, and restoring key 0 reproduces
vector 130.
"""
import argparse
from pathlib import Path

from check_emulator import expect_status
from check_recovery import HostStopped, Interruptible
from sign_fixture import fixture_message, setup_key, sign
from transport import SpeculosTransport

VECTORS = Path(__file__).resolve().parents[1] / "vectors"
TOP_LEAF_PAGES = 43


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--port", type=int, default=9999)
    args = parser.parse_args()
    app = Interruptible(SpeculosTransport("127.0.0.1", args.port, 240))
    expected = (VECTORS / "130.sig").read_bytes()
    key, top = setup_key(app, 0)
    if key != (VECTORS / "pk.bin").read_bytes():
        raise ValueError("fixture public key differs")
    app.stop_after = 3
    try:
        sign(app, key, top, {}, fixture_message(130))
    except HostStopped:
        pass
    else:
        raise ValueError("expected a partial signature")
    if b"".join(app.chunks) != expected[:sum(map(len, app.chunks))]:
        raise ValueError("the partial signature differs from vector 130")
    app.stop_after = None
    app.send(0x24, data=(1).to_bytes(4, "big"))
    for page in range(TOP_LEAF_PAGES):
        for ins, data in [(0x21, b""), (0x28, b""), (0x2c, b""), (0x25, bytes(4))]:
            expect_status(lambda: app.send(ins, data=data), 0x6985)
        expect_status(lambda: app.send(0x2b), 0x6a80)
        leaves = app.send(0x27)
        if len(leaves) != (240 if page < TOP_LEAF_PAGES - 1 else 160):
            raise ValueError(f"page {page} of key 1's leaves has {len(leaves)} bytes")
    replacement = app.send(0x28)
    if len(replacement) != 40 or replacement == key:
        raise ValueError("key 1's public key is missing or equals key 0's")
    expect_status(lambda: app.send(0x21), 0x6985)
    restored, top = setup_key(app, 0)
    if restored != key or sign(app, restored, top, {}, fixture_message(130)) != expected:
        raise ValueError("restoring key 0 did not reproduce vector 130")
    print("Key 1 replaced a signature in progress; every stale command was refused until its "
          "setup completed; key 0 reproduced vector 130.")


if __name__ == "__main__":
    main()
