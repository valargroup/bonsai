"""Check the app's message, stream and cache-key rules against an already-running Speculos app.

device-testing-1 (zips#45 device-1): the app signs the 52-byte Mainnet and Testnet and the 55-byte
Regtest spend messages sent in `0x25 Start`, and each signature equals the reference signer's,
verifies, and fails after a one-bit flip of the message.
device-testing-3: a `0x25 Start` that the app rejects for its length ends the signature in
progress, so the next `0x21 Next` returns 0x6985.
device-testing-13: a cache tag made under an all-zero key is rejected and causes one refill.

Every check runs, and the script lists each failure before it exits with status 1. The reference
signatures come from `ledger/signer-tests`'s `reference_sign` example, which runs the reference
signer of this checkout.
"""
import argparse
import hashlib
import subprocess
import sys
from pathlib import Path

from check_emulator import CacheCommands
from sign_fixture import fixture_message, FORS_END, path_for, setup_key, sign
from transport import ApduError, SpeculosTransport
from verify import NODE_BYTES, SIGNATURE_BYTES, WOTS_BYTES, verify

ROOT = Path(__file__).resolve().parents[1]


def spend_message(network):
    """The message a Zcash spend signs on `network` (protocol ZIP, "Signing contexts"): the context
    length, `ZCASH/PQ/OUT/<network>` followed by 00 01, then a 32-byte digest. The digest bytes
    match `ledger/signer-tests/src/support.rs`."""
    context = b"ZCASH/PQ/OUT/" + network.encode() + b"\x00\x01"
    digest = bytes(0xa5 ^ ((i * 37) & 0xff) for i in range(32))
    return bytes([len(context)]) + context + digest


def reference_signatures(messages):
    """The reference signer's public key for fixture key 0 and its signature of each message."""
    lines = subprocess.run(
        ["cargo", "run", "--quiet", "--locked", "--manifest-path",
         str(ROOT / "ledger/signer-tests/Cargo.toml"), "--example", "reference_sign", "--"]
        + [message.hex() for message in messages],
        check=True, capture_output=True, text=True, cwd=ROOT,
    ).stdout.split()
    return bytes.fromhex(lines[0]), [bytes.fromhex(line) for line in lines[1:]]


def sign_message(app, pk, top, message):
    """`sign_fixture.sign`, with the message bytes as the data of `0x25`."""
    signature = bytearray()

    def drain(end):
        while len(signature) < end:
            piece = app.send(0x21)
            if not piece or len(signature) + len(piece) > end:
                raise ValueError("device crossed a signature piece boundary")
            signature.extend(piece)

    selected = int.from_bytes(app.send(0x25, data=message), "big")
    path = path_for(top, selected)
    for offset in range(0, len(path), 240):
        app.send(0x26, p1=int(offset + 240 < len(path)), data=path[offset:offset + 240])
    drain(FORS_END)
    for layer in (0, 1):
        drain(len(signature) + WOTS_BYTES)
        signature.extend(app.send(0x29, p1=layer)[:8 * NODE_BYTES])
    drain(SIGNATURE_BYTES)
    if app.send(0x21):
        raise ValueError("expected an empty reply after the signature")
    return bytes(signature)


def check_spend_messages(app, pk, top, failures):
    networks = ("main", "test", "regtest")
    messages = [spend_message(network) for network in networks]
    reference_pk, expected = reference_signatures(messages)
    if reference_pk != pk:
        failures.append("device-testing-1: the device's key 0 differs from the reference signer's")
        return
    for network, message, reference in zip(networks, messages, expected):
        try:
            signature = sign_message(app, pk, top, message)
        except ApduError as error:
            failures.append(f"device-testing-1: {network}, {len(message)} bytes: {error}")
            continue
        flipped = message[:-1] + bytes([message[-1] ^ 1])
        if signature != reference:
            failures.append(f"device-testing-1: {network}: signature differs from the reference")
        elif not verify(pk, message, signature) or verify(pk, flipped, signature):
            failures.append(f"device-testing-1: {network}: verification did not decide as expected")


def check_rejected_start(app, pk, top, failures):
    leaf = int.from_bytes(app.send(0x25, data=fixture_message(130)), "big")
    path = path_for(top, leaf)
    app.send(0x26, p1=1, data=path[:240])
    app.send(0x26, data=path[240:])
    for _ in range(3):
        app.send(0x21)
    try:
        app.send(0x25, data=bytes(255))
        failures.append("device-testing-3: the device accepted a 255-byte 0x25")
        return
    except ApduError:
        pass
    try:
        piece = app.send(0x21)
        failures.append(f"device-testing-3: after a rejected 0x25, 0x21 returned {len(piece)} bytes")
    except ApduError as error:
        if error.status != 0x6985:
            failures.append(f"device-testing-3: after a rejected 0x25, 0x21 returned {error.status:#06x}")


def check_zero_key_tag(app, pk, top, failures):
    expected = (ROOT / "vectors/130.sig").read_bytes()
    cache = {}
    sign(app, pk, top, cache, fixture_message(130))
    key = next(key for key in cache if key[1] == 0)
    levels, _ = cache[key]
    _, layer, tree = key
    # docs/ledger.md: keyed BLAKE2s-256 over the label, the public key, the layer, the tree
    # number and the root. Here the key is the all-zero value a signer holds before any setup.
    forged = hashlib.blake2s(
        b"ZPQ-B2SB-160/cache-root/v1" + pk + bytes([layer]) + tree.to_bytes(4, "big") + levels[-1][0],
        key=bytes(32),
    ).digest()
    cache[key] = (levels, forged)
    app.accepted.clear()
    signature = sign(app, pk, top, cache, fixture_message(130))
    if signature != expected or app.accepted != [(0x29, 0), (0x2a, 1)]:
        failures.append(f"device-testing-13: a zero-key tag gave the cache commands {app.accepted}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--port", type=int, default=9999)
    args = parser.parse_args()
    app = CacheCommands(SpeculosTransport("127.0.0.1", args.port, 240))
    pk, top = setup_key(app, 0)
    failures = []
    for check in (check_zero_key_tag, check_rejected_start, check_spend_messages):
        try:
            check(app, pk, top, failures)
        except (ApduError, ValueError) as error:
            failures.append(f"{check.__name__}: {error}")
        pk, top = setup_key(app, 0)
    if failures:
        print("\n".join(failures))
        sys.exit(1)
    print("Spend messages signed like the reference; a rejected start ended the stream; a zero-key tag caused one refill.")


if __name__ == "__main__":
    main()
