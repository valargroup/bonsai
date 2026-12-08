"""Compare full BLAKE2s chaining values and BLAKE2b-512 digests in the Ledger bench app on Speculos."""
import argparse
import hashlib
import random

from transport import App, ApduError, SpeculosTransport

COMPRESSION = 0x47
WIDE = 0x48
INPUT_LENGTHS = (62, 82)  # seed, address, then one or two nodes
MAX_DATA = 255  # one short APDU: the key length byte, the key, then the message


def inputs(length):
    """Exercise every input bit singly and in reproducible combinations."""
    for byte in (0x00, 0xff, 0x55, 0xaa):
        yield f"repeated {byte:02x}", bytes([byte]) * length
    for bit in range(length * 8):
        yield f"single bit {bit}", (1 << bit).to_bytes(length, "little")
    rng = random.Random(7693)
    for index in range(2048):
        yield f"random input {index}", rng.randbytes(length)


def compare(label, data, reply):
    """The two midstates and three final digests each contain eight little-endian words."""
    if len(reply) != 5 * 32:
        raise ValueError(f"{label}: expected 160 bytes, received {len(reply)}")
    thumb_seed, rust_seed, thumb, rust, reference = (
        reply[i:i + 32] for i in range(0, len(reply), 32)
    )
    if thumb_seed != rust_seed:
        raise ValueError(f"{label}: Thumb-2 and Rust disagree after the seed block")
    expected = hashlib.blake2s(data[:20] + bytes(44) + data[20:]).digest()
    for name, digest in (("Thumb-2", thumb), ("compact Rust", rust), ("RustCrypto", reference)):
        if digest != expected:
            raise ValueError(f"{label}: {name} final digest differs from hashlib")


def wide_inputs():
    """Keyed and unkeyed messages around every block boundary the app can receive, including
    every final-block length, plus the key lengths the signer uses."""
    rng = random.Random(2_512)
    for key_len in (0, 20, 40, 64):
        key = rng.randbytes(key_len)
        for length in range(MAX_DATA - key_len):
            yield f"key {key_len}, message {length}", key, rng.randbytes(length)
    for key_len in (0, 20):
        key = bytes([0x5a]) * key_len
        for bit in range(129 * 8):
            message = (1 << bit).to_bytes(129, "little")
            yield f"key {key_len}, single bit {bit}", key, message
        for byte in (0x00, 0xff):
            yield f"key {key_len}, repeated {byte:02x}", key, bytes([byte]) * (MAX_DATA - 1 - key_len)


def compare_wide(label, key, message, reply):
    """Thumb-2, portable Rust and RustCrypto digests, 64 bytes each."""
    if len(reply) != 3 * 64:
        raise ValueError(f"{label}: expected 192 bytes, received {len(reply)}")
    expected = hashlib.blake2b(message, key=key).digest()
    for name, digest in zip(("Thumb-2", "portable Rust", "RustCrypto"), (reply[:64], reply[64:128], reply[128:])):
        if digest != expected:
            raise ValueError(f"{label}: {name} BLAKE2b-512 differs from hashlib")


def check_wide(app):
    for data in (b"", bytes([65]) + bytes(70), bytes([10]) + bytes(5)):
        try:
            app.send(WIDE, data=data)
        except ApduError as error:
            if error.status != 0x6e03:
                raise
        else:
            raise ValueError(f"accepted {data[:1].hex()} with {len(data)} bytes")
    count = 0
    for count, (label, key, message) in enumerate(wide_inputs(), 1):
        compare_wide(label, key, message, app.send(WIDE, data=bytes([len(key)]) + key + message))
    print(f"All {count} BLAKE2b-512 inputs matched hashlib.")


def check(port):
    app = App(SpeculosTransport("127.0.0.1", port, 30))
    for length in (61, 63, 81, 83):
        try:
            app.send(COMPRESSION, data=bytes(length))
        except ApduError as error:
            if error.status != 0x6e03:
                raise
        else:
            raise ValueError(f"accepted {length} bytes")
    for length in INPUT_LENGTHS:
        for count, (label, data) in enumerate(inputs(length), 1):
            compare(f"{length} bytes, {label}", data, app.send(COMPRESSION, data=data))
        print(f"All {count} inputs of length {length} matched before truncation.")
    check_wide(app)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--port", type=int, default=9999)
    check(parser.parse_args().port)
