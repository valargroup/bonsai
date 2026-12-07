"""device-testing-10 (zips#45 device-2): the host returns a device signature only after the last
piece arrives and the whole signature verifies under `verify.py`. The device streams pieces as it
computes them, so a failure late in signing leaves the host holding earlier pieces; `sign` must
return none of them."""
import unittest
from pathlib import Path

from sign_fixture import sign
from transport import ApduError
from verify import HEIGHTS, NODE_BYTES, WOTS_BYTES, message_digest

VECTORS = Path(__file__).resolve().parents[1] / "vectors"
NUMBER = 130
FORS_PIECES = 18
FORS_PIECE_BYTES = 11 * NODE_BYTES
LOWER_PATH_BYTES = HEIGHTS[-1] * NODE_BYTES


def sparse_levels(path, leaf, height):
    """Tree levels that hold only the siblings on `leaf`'s path, enough for `path_for`."""
    levels = [[b""] * (1 << (height - h)) for h in range(height + 1)]
    for h in range(height):
        levels[h][(leaf >> h) ^ 1] = path[h * NODE_BYTES:(h + 1) * NODE_BYTES]
    return levels


class StreamingDevice:
    """The device's side of one signature, streamed as the app streams it, from a known
    signature. The host supplies both lower-tree paths from its cache.

    `fail_at` names a signature offset. The read of the piece that starts there returns status
    0x6985, as the app does when the one-time counter search of that piece fails. `flip_at`
    names a signature byte that the device sends changed."""

    def __init__(self, signature, top_leaf, fail_at=None, flip_at=None):
        self.top_leaf = top_leaf
        self.starts = []
        signature = bytearray(signature)
        if flip_at is not None:
            signature[flip_at] ^= 1
        # The randomizer, the FORS proofs, each layer's one-time signature, then the top path.
        bounds = [0, NODE_BYTES]
        bounds += [bounds[-1] + FORS_PIECE_BYTES * (i + 1) for i in range(FORS_PIECES)]
        pieces = list(zip(bounds, bounds[1:]))
        at = bounds[-1]
        for layer in range(3):
            pieces.append((at, at + WOTS_BYTES))
            at += WOTS_BYTES + (LOWER_PATH_BYTES if layer < 2 else 0)
        pieces.append((at, len(signature)))
        self.reads = []
        for start, end in pieces:
            if start == fail_at:
                self.reads.append(None)
                break
            self.reads += [bytes(signature[i:min(i + 255, end)]) for i in range(start, end, 255)]
        else:
            self.reads.append(b"")
        self.sent = 0

    def send(self, ins, p1=0, p2=0, data=b""):
        if ins == 0x25:
            self.starts.append(data)
            return self.top_leaf.to_bytes(2, "big")
        if ins in (0x26, 0x2a):
            return b""
        if ins == 0x21:
            read = self.reads.pop(0)
            if read is None:
                raise ApduError(ins, p1, p2, 0x6985)
            self.sent += len(read)
            return read
        raise AssertionError(f"unexpected INS {ins:#04x}")


class ReleaseAfterVerification(unittest.TestCase):
    def setUp(self):
        self.pk = (VECTORS / "pk.bin").read_bytes()
        self.message = (VECTORS / f"{NUMBER}.msg").read_bytes()
        self.signature = (VECTORS / f"{NUMBER}.sig").read_bytes()
        index = message_digest(self.signature[:NODE_BYTES], self.pk, self.message)
        index &= (1 << sum(HEIGHTS)) - 1
        self.top_leaf = index >> sum(HEIGHTS[1:])
        layer_path = NODE_BYTES + FORS_PIECES * FORS_PIECE_BYTES + WOTS_BYTES
        self.cache = {}
        for layer in range(2):
            index, leaf = divmod(index, 1 << HEIGHTS[-1])
            path = self.signature[layer_path:layer_path + LOWER_PATH_BYTES]
            self.cache[(self.pk, layer, index)] = sparse_levels(path, leaf, HEIGHTS[-1]), bytes(32)
            layer_path += LOWER_PATH_BYTES + WOTS_BYTES
        self.top = sparse_levels(self.signature[-HEIGHTS[0] * NODE_BYTES:], self.top_leaf, HEIGHTS[0])
        self.last_search = len(self.signature) - HEIGHTS[0] * NODE_BYTES - WOTS_BYTES

    def sign(self, device):
        return sign(device, self.pk, self.top, dict(self.cache), NUMBER)

    def test_returns_the_signature_once_it_verifies(self):
        device = StreamingDevice(self.signature, self.top_leaf)
        self.assertEqual(self.sign(device), self.signature)
        self.assertEqual(device.starts, [NUMBER.to_bytes(4, "big")])

    def test_returns_nothing_when_the_last_search_fails(self):
        device = StreamingDevice(self.signature, self.top_leaf, fail_at=self.last_search)
        with self.assertRaises(ApduError) as failure:
            self.sign(device)
        self.assertEqual(failure.exception.status, 0x6985)
        # Paired control: the device had released everything before the top layer's one-time
        # signature, and `sign` raised instead of returning it.
        self.assertEqual(device.sent, self.last_search - 2 * LOWER_PATH_BYTES)

    def test_returns_nothing_when_the_signature_fails_verification(self):
        for flip_at in (0, NODE_BYTES + 5, self.last_search + 100, len(self.signature) - 1):
            with self.subTest(flip_at=flip_at):
                device = StreamingDevice(self.signature, self.top_leaf, flip_at=flip_at)
                with self.assertRaisesRegex(ValueError, "selected leaf|failed independent verification"):
                    self.sign(device)


if __name__ == "__main__":
    unittest.main()
