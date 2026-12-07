"""device-testing-15: kill the Speculos process after each `0x21 Next` response of a signature.

Run inside the app builder image, which has Speculos:
    python3 host/check_restart.py nanosp ledger/target/nanosplus/release/zpq-fixture
A fresh process must return 0x6985 for `0x21`, `0x28` and `0x25` until setup, and a new setup then
reproduces vector 130.
"""
import argparse
from contextlib import contextmanager
import hashlib
import json
import os
from pathlib import Path
import signal
import subprocess
import tempfile
import time

from sign_fixture import fixture_message, setup_key, sign
from transport import ApduError, SpeculosTransport
from check_recovery import HostStopped, Interruptible

VECTORS = Path(__file__).resolve().parents[1] / "vectors"
PORT = 18438


@contextmanager
def boot(model, binary):
    """One Speculos process with the app, killed with its process group on exit."""
    with tempfile.TemporaryFile() as log:
        process = subprocess.Popen(
            ["speculos", "--model", model, "--display", "headless", "--apdu-port", str(PORT), binary],
            stdout=log, stderr=subprocess.STDOUT, start_new_session=True,
        )
        transport = None
        try:
            deadline = time.monotonic() + 60
            while process.poll() is None and transport is None:
                try:
                    transport = SpeculosTransport("127.0.0.1", PORT, 240)
                except ConnectionRefusedError:
                    if time.monotonic() >= deadline:
                        raise
                    time.sleep(0.05)
            if transport is None:
                log.seek(0)
                raise RuntimeError(log.read().decode(errors="replace"))
            yield Interruptible(transport)
        finally:
            if process.poll() is None:
                os.killpg(process.pid, signal.SIGKILL)
            process.wait()
            if transport is not None:
                transport.sock.close()


def interrupt(app, pk, top, cache, baseline, response):
    """Sign vector 130 again and stop after `response` responses."""
    app.chunks.clear()
    app.stop_after = response
    try:
        sign(app, pk, top, cache, fixture_message(130))
    except HostStopped:
        if app.chunks != baseline[:response]:
            raise ValueError(f"the interrupted stream differs at response {response}")
    else:
        raise ValueError(f"no interruption after response {response}")
    app.stop_after = None


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("model", help="Speculos model: nanosp or flex")
    parser.add_argument("binary")
    args = parser.parse_args()
    expected = (VECTORS / "130.sig").read_bytes()
    key = (VECTORS / "pk.bin").read_bytes()
    cache = {}
    with boot(args.model, args.binary) as app:
        pk, top = setup_key(app, 0)
        if pk != key or sign(app, pk, top, cache, fixture_message(130)) != expected:
            raise ValueError("the baseline differs from vector 130")
        baseline = app.chunks.copy()
        interrupt(app, pk, top, cache, baseline, 1)
    for response in range(1, len(baseline) + 1):
        with boot(args.model, args.binary) as app:
            for ins, data in [(0x21, b""), (0x28, b""), (0x25, fixture_message(130))]:
                try:
                    app.send(ins, data=data)
                except ApduError as error:
                    if error.status != 0x6985:
                        raise
                else:
                    raise ValueError(f"a fresh process accepted INS {ins:#04x} before setup")
            pk, top = setup_key(app, 0)
            if pk != key:
                raise ValueError("the public key after the restart differs")
            app.chunks.clear()
            retry = sign(app, pk, top, cache, fixture_message(130))
            if retry != expected or app.chunks != baseline:
                raise ValueError(f"the retry after response {response} differs from vector 130")
            print(json.dumps(dict(killed_after=response, retry_sha256=hashlib.sha256(retry).hexdigest())),
                  flush=True)
            if response < len(baseline):
                interrupt(app, pk, top, cache, baseline, response + 1)
    print(f"A fresh process refused stale commands after each of {len(baseline)} responses.")


if __name__ == "__main__":
    main()
