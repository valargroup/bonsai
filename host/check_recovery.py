"""device-testing-14: interrupted signatures and key switches on an already-running Speculos app.

The host stops after each `0x21 Next` response of signature 130 and starts the signature again;
every retry returns the bytes of `vectors/130.sig`. Then a switch to key 1 and back to key 0
reproduces vector 130.
"""
import argparse
import hashlib
import json
from pathlib import Path

from sign_fixture import fixture_message, setup_key, sign
from transport import App, SpeculosTransport

VECTORS = Path(__file__).resolve().parents[1] / "vectors"


class HostStopped(Exception):
    """The host received the requested response and stopped reading."""


class Interruptible(App):
    def __init__(self, transport):
        super().__init__(transport)
        self.chunks = []
        self.stop_after = None

    def send(self, ins, p1=0, p2=0, data=b""):
        reply = super().send(ins, p1, p2, data)
        if ins == 0x21 and reply:
            self.chunks.append(reply)
            if len(self.chunks) == self.stop_after:
                raise HostStopped
        return reply


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--port", type=int, default=9999)
    args = parser.parse_args()
    app = Interruptible(SpeculosTransport("127.0.0.1", args.port, 240))
    expected = (VECTORS / "130.sig").read_bytes()
    cache = {}
    pk, top = setup_key(app, 0)
    if pk != (VECTORS / "pk.bin").read_bytes():
        raise ValueError("fixture public key differs")
    if sign(app, pk, top, cache, fixture_message(130)) != expected:
        raise ValueError("baseline differs from vector 130")
    chunks = app.chunks.copy()
    for piece in range(1, len(chunks) + 1):
        app.chunks.clear()
        app.stop_after = piece
        try:
            sign(app, pk, top, cache, fixture_message(130))
        except HostStopped:
            pass
        else:
            raise ValueError(f"the signature ended before response {piece}")
        if app.chunks != chunks[:piece]:
            raise ValueError(f"interrupted responses differ at or before response {piece}")
        app.chunks.clear()
        app.stop_after = None
        retry = sign(app, pk, top, cache, fixture_message(130))
        if retry != expected or app.chunks != chunks:
            raise ValueError(f"the retry after response {piece} changed the signature")
        print(json.dumps(dict(stopped_after=piece, retry_sha256=hashlib.sha256(retry).hexdigest())))
    other_pk, other_top = setup_key(app, 1)
    if other_pk == pk or sign(app, other_pk, other_top, {}, fixture_message(130)) == expected:
        raise ValueError("fixture key 1 gave key 0's public key or signature")
    restored, restored_top = setup_key(app, 0)
    if restored != pk or sign(app, restored, restored_top, {}, fixture_message(130)) != expected:
        raise ValueError("restoring key 0 did not reproduce vector 130")
    print(f"Recovered after each of {len(chunks)} responses; switched to key 1 and back to key 0.")


if __name__ == "__main__":
    main()
