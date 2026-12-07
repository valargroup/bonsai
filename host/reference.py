"""Clean-room reference for Bonsai (ZPQ-B2SB-160), written from the signature ZIP and docs/spec.md.

It imports nothing from the crate or from the other scripts in this directory, and uses only
the Python standard library. Comments name the ZIP section that defines each step.

A HashTable assigns a hash function to each call in the ZIP's hash table. The two tables below
differ only in the hash of the binary tree parents, and in whether the parameter block names
that hash:

- SIGNATURE_ZIP follows the signature ZIP as merged (valargroup/zips valar-bonsai-draft
  ccab55b9): parents use T, which is BLAKE2b-512, and P is 167 bytes. Crate 0.3.0 implements it.
- PARENTS_BLAKE2S follows docs/spec.md on this branch and zips#46: parents use H, which is
  BLAKE2s-256, and P is 182 bytes, ending with the name "BLAKE2s-256". Crate 0.4.0-rc.1 implements it.

Public functions:
    parameter_block(table)                          -> P
    derive_secrets(table, secret, mode)             -> (SK.seed, SK.prf)
    SigningKey(table, mode, secret, pk_seed)        -> key with .public_key
    SigningKey.sign(message, ...)                   -> 7,812-byte signature
    verify(table, public_key, message, signature)   -> bool
    verify_reason(table, public_key, message, signature) -> (bool, reason)
"""
import hashlib
import struct
from dataclasses import dataclass

# ZIP "Parameters".
N = 20
FORS_TREES = 18                # k
FORS_HEIGHT = 10               # a
LAYERS = 3                     # d; layer 0 is the bottom
HEIGHTS = (8, 8, 16)           # h_0, h_1, h_2
LIVE_HEIGHTS = (7, 7, 9)       # g_0, g_1, g_2
TOTAL_HEIGHT = sum(HEIGHTS)    # h
CHAINS = 53                    # l
DIGIT_SUM = 232                # sigma
DIGIT_BITS = 3
STEPS = 7                      # chain steps 0 to 6
COUNTER_BYTES = 4
LEADING_ZERO_BITS = 1
GRIND_BITS = 0

MSG_LABEL = b"ZPQ-B2SB-160/FORS/v1"
DGST_LABEL = b"ZPQ-B2SB-160/DGST/v1"
DIGIT_LABEL = b"ZPQ-B2SB-160/WOTS/v1"
SIBLING_LABEL = b"ZPQ-B2SB-160/pruned-node/v1"
KEY_LABEL = b"ZPQ-B2SB-160/key/v1"

REGULAR = 0       # ZIP: mode 0, the regular profile ("custody" is the crate's high-volume)
HIGH_VOLUME = 1

# ZIP "Encoding".
PUBLIC_KEY_BYTES = 2 * N
WOTS_BYTES = COUNTER_BYTES + CHAINS * N
FORS_PROOF_BYTES = (1 + FORS_HEIGHT) * N
SIGNATURE_BYTES = N + FORS_TREES * FORS_PROOF_BYTES + LAYERS * WOTS_BYTES + TOTAL_HEIGHT * N

# ZIP "Signing" step 1: bits 25 to 31, 15 and 7 of J, counting from the least significant bit.
REGULAR_POSITION_MASK = 0xFE008080

# ZIP "Addresses": address types.
CHAIN, WOTS_PUBLIC_KEY, TREE, FORS_NODE, FORS_ROOTS, WOTS_SECRET, FORS_SECRET = range(7)

# RFC 7693 functions by name, with their block size in bytes.
FUNCTIONS = {
    "BLAKE2s-256": (hashlib.blake2s, 64),
    "BLAKE2b-512": (hashlib.blake2b, 128),
}


@dataclass(frozen=True)
class HashTable:
    """The hash function of each call in the ZIP's hash table, by role."""
    name: str
    source: str
    f: str               # chain steps, FORS leaves, one-time and FORS secrets
    parent: str          # FORS and hypertree parents over two children
    fors_roots: str      # the 18 FORS roots into a FORS public key
    chain_ends: str      # the 53 chain ends into a one-time public key
    digit: str           # the digit hash G
    message: str         # both message-digest stages I and D
    parameters: str      # the parameter block P
    keyed: str           # secret seeds, randomizer and derived siblings
    parameters_name_parent: bool  # P ends with the parent hash's name

    def roles(self):
        """The table as the generator records it in kat.json."""
        return {
            "f": self.f,
            "parent": self.parent,
            "fors_roots": self.fors_roots,
            "chain_ends": self.chain_ends,
            "digit": self.digit,
            "message": self.message,
            "parameters": self.parameters,
            "keyed": self.keyed,
            "parameters_name_parent": self.parameters_name_parent,
        }

    def with_parent(self, parent, parameters_name_parent, name, source):
        """The same table with only the parent hash, and whether P names it, changed."""
        return HashTable(name, source, self.f, parent, self.fors_roots, self.chain_ends, self.digit,
                         self.message, self.parameters, self.keyed, parameters_name_parent)


# ZIP "Hash functions": F, T and the digit hash; "Message digest"; "Pseudorandom functions";
# "Rationale for the hash inputs" table.
SIGNATURE_ZIP = HashTable(
    name="signature-zip",
    source="valargroup/zips valar-bonsai-draft ccab55b9; zpq-blake2-160 0.3.0",
    f="BLAKE2s-256",
    parent="BLAKE2b-512",
    fors_roots="BLAKE2b-512",
    chain_ends="BLAKE2b-512",
    digit="BLAKE2s-256",
    message="BLAKE2b-512",
    parameters="BLAKE2b-512",
    keyed="BLAKE2b-512",
    parameters_name_parent=False,
)

# docs/spec.md section 3 "H" and section 4 "P is 182 bytes"; valargroup/zips#46.
PARENTS_BLAKE2S = SIGNATURE_ZIP.with_parent(
    "BLAKE2s-256", True, "parents-blake2s",
    "docs/spec.md; valargroup/zips#46; zpq-blake2-160 0.4.0-rc.1")

TABLES = {table.name: table for table in (SIGNATURE_ZIP, PARENTS_BLAKE2S)}


def be32(value):
    """ZIP "Notation": be32(i), four big-endian bytes."""
    return struct.pack(">I", value)


def address(layer, tree, kind, w1=0, w2=0, w3=0):
    """ZIP "Addresses": layer || be64(tree) || type || be32(w1) || be32(w2) || be32(w3)."""
    return struct.pack(">BQBIII", layer, tree, kind, w1, w2, w3)


def unkeyed(function, data):
    return FUNCTIONS[function][0](data).digest()


def keyed(function, key, data):
    """ZIP "Notation": BLAKE2b_K(x), RFC 7693 keyed mode with the key length in the parameter
    block and the zero-padded key as the first block. Every x here is non-empty."""
    assert data and len(key) in (20, 40)
    return FUNCTIONS[function][0](data, key=key).digest()


def parameter_block(table):
    """ZIP "Rationale for the secret seeds": every integer as be32, every label as be32 of its
    length and its bytes, heights bottom layer first. Under PARENTS_BLAKE2S the parent hash's
    name follows the labels (docs/spec.md section 4)."""
    integers = [N, FORS_TREES, FORS_HEIGHT, GRIND_BITS, LAYERS]
    for full, live in zip(HEIGHTS, LIVE_HEIGHTS):
        integers += [full, live]
    integers += [DIGIT_BITS, CHAINS, DIGIT_SUM, LEADING_ZERO_BITS, COUNTER_BYTES]
    labels = [MSG_LABEL, DGST_LABEL, DIGIT_LABEL, SIBLING_LABEL]
    if table.parameters_name_parent:
        labels.append(table.parent.encode())
    return b"".join(map(be32, integers)) + b"".join(be32(len(label)) + label for label in labels)


def parameter_hash(table):
    """ZIP "Parameters": paramHash = BLAKE2b(P)."""
    return unkeyed(table.parameters, parameter_block(table))


def derive_secrets(table, secret, mode):
    """ZIP "Key generation", secret seeds: role 0 gives SK.seed and role 1 gives SK.prf."""
    assert len(secret) == 2 * N and mode in (REGULAR, HIGH_VOLUME)
    param_hash = parameter_hash(table)
    return tuple(keyed(table.keyed, secret, KEY_LABEL + bytes([mode, role]) + param_hash)[:N]
                 for role in (0, 1))


def randomizer(table, sk_prf, pk_seed, message, counter):
    """ZIP "Pseudorandom functions", randomizer candidate c."""
    return keyed(table.keyed, sk_prf, pk_seed + MSG_LABEL + message + be32(counter))[:N]


def derived_sibling(table, sk_prf, pk_seed, node_address):
    """ZIP "Pseudorandom functions", derived sibling at address A."""
    return keyed(table.keyed, sk_prf, pk_seed + SIBLING_LABEL + node_address)[:N]


def first_stage(table, randomizer_value, public_key, message):
    """ZIP "Message digest": I = BLAKE2b(msgLabel || R || PK || M)."""
    return unkeyed(table.message, MSG_LABEL + randomizer_value + public_key + message)


def message_digest(table, randomizer_value, public_key, message):
    """ZIP "Message digest": D = BLAKE2b(dgstLabel || R || S || I || zeros(4))."""
    inner = first_stage(table, randomizer_value, public_key, message)
    return unkeyed(table.message, DGST_LABEL + randomizer_value + public_key[:N] + inner + bytes(4))


def bits(data, start, count):
    """ZIP "Notation": bits numbered from the most significant bit of the first byte, read as
    an unsigned integer most significant bit first."""
    value = int.from_bytes(data, "big")
    return (value >> (8 * len(data) - start - count)) & ((1 << count) - 1)


def split_digest(digest):
    """ZIP "Message digest": bits [10t, 10t + 10) are the FORS index of tree t and bits
    [180, 212) are the position J."""
    indices = [bits(digest, FORS_HEIGHT * t, FORS_HEIGHT) for t in range(FORS_TREES)]
    position = bits(digest, FORS_HEIGHT * FORS_TREES, TOTAL_HEIGHT)
    return indices, position


def positions(position):
    """ZIP "Position": (tree, leaf) per layer, J_0 = J and J_(l+1) = J_l >> h_l."""
    out = []
    for height in HEIGHTS:
        out.append((position >> height, position & ((1 << height) - 1)))
        position >>= height
    return out


def digits_of(value):
    """ZIP "Digit hash": m_i is bits [1 + 3i, 4 + 3i) of G."""
    return [bits(value, LEADING_ZERO_BITS + DIGIT_BITS * i, DIGIT_BITS) for i in range(CHAINS)]


def digit_check(value):
    """ZIP "Digit hash": G is valid when its bit 0 is zero and its digits sum to sigma.
    Returns None when valid, else the rule it breaks."""
    if bits(value, 0, LEADING_ZERO_BITS):
        return "top-bit"
    if sum(digits_of(value)) != DIGIT_SUM:
        return "digit-sum"
    return None


class Hashes:
    """F, the parent hash, T and the digit hash for one public seed S."""

    def __init__(self, table, pk_seed):
        assert len(pk_seed) == N
        self.table = table
        self.pk_seed = pk_seed
        self._seeded = {}
        for function, (constructor, block) in FUNCTIONS.items():
            # ZIP "Hash functions": S padded with zeros to one block of the function.
            self._seeded[function] = constructor(pk_seed + bytes(block - N))

    def __getstate__(self):
        return self.table.name, self.pk_seed

    def __setstate__(self, state):
        self.__init__(TABLES[state[0]], state[1])

    def _tweak(self, function, node_address, data):
        state = self._seeded[function].copy()
        state.update(node_address + data)
        return state.digest()[:N]

    def f(self, node_address, value):
        """ZIP "Hash functions": F(A, X), X one 20-byte value."""
        return self._tweak(self.table.f, node_address, value)

    def parent(self, node_address, left, right):
        """ZIP "Hash functions": the node at height j and index i over L || R."""
        return self._tweak(self.table.parent, node_address, left + right)

    def fors_roots(self, node_address, roots):
        return self._tweak(self.table.fors_roots, node_address, roots)

    def chain_ends(self, node_address, ends):
        return self._tweak(self.table.chain_ends, node_address, ends)

    def digit_hash(self, layer, tree, leaf, value, counter):
        """ZIP "Digit hash": G = first20(BLAKE2s(digitLabel || S || A || V || be32(c))), A of
        type 0 with words (leaf, 0, 0)."""
        data = DIGIT_LABEL + self.pk_seed + address(layer, tree, CHAIN, leaf) + value + be32(counter)
        return unkeyed(self.table.digit, data)[:N]

    def chain(self, layer, tree, leaf, index, value, start, stop):
        """ZIP "One-time keys": chain steps start to stop - 1."""
        for step in range(start, stop):
            value = self.f(address(layer, tree, CHAIN, leaf, index, step), value)
        return value

    def root_from_path(self, node, index, path, address_at):
        """ZIP "Root from a path". address_at(height, index) is the node's address."""
        for height, sibling in enumerate(path, start=1):
            pair = (node, sibling) if index % 2 == 0 else (sibling, node)
            index >>= 1
            node = self.parent(address_at(height, index), *pair)
        return node


def _leaf_chunk(job):
    """One-time public keys of leaves start to start + count - 1 of one tree."""
    table, mode, sk_seed, pk_seed, layer, tree, start, count = job
    key = SigningKey.__new__(SigningKey)
    key.table, key.mode, key.pk_seed, key.sk_seed = TABLES[table], mode, pk_seed, sk_seed
    key.hashes = Hashes(key.table, pk_seed)
    return [key.wots_public_key(layer, tree, leaf) for leaf in range(start, start + count)]


def smallest_counter(hashes, layer, tree, leaf, value, accept=None, start=0):
    """ZIP "Signing" step 3: the smallest counter whose digit hash of V is valid. `accept` and
    `start` let vector generators bend the rule; an honest signer passes neither."""
    for counter in range(start, 1 << 32):
        digest = hashes.digit_hash(layer, tree, leaf, value, counter)
        if (accept(digest) if accept else digit_check(digest) is None):
            return counter, digest
    raise RuntimeError("no counter below 2^32")


class SigningKey:
    """ZIP "Key generation" and "Signing"."""

    def __init__(self, table, mode, secret, pk_seed, leaf_map=map):
        """`leaf_map` builds the top tree's leaves in chunks; pass a process pool's map to
        build a high-volume key's 2^16 leaves in parallel."""
        assert len(pk_seed) == N
        self.table, self.mode, self.pk_seed = table, mode, pk_seed
        self.sk_seed, self.sk_prf = derive_secrets(table, secret, mode)
        self.hashes = Hashes(table, pk_seed)
        self.top = self.tree(LAYERS - 1, 0, leaf_map)
        self.root = self.top["root"]
        self.public_key = pk_seed + self.root

    def wots_secret(self, layer, tree, leaf, index):
        """ZIP "One-time keys": F(A, SK.seed) with type 5 and words (leaf, i, 0)."""
        return self.hashes.f(address(layer, tree, WOTS_SECRET, leaf, index), self.sk_seed)

    def wots_public_key(self, layer, tree, leaf):
        """ZIP "One-time keys": T over the 53 chain ends, type 1, words (leaf, 0, 0)."""
        f = self.hashes.f
        ends = []
        for index in range(CHAINS):
            value = f(address(layer, tree, WOTS_SECRET, leaf, index), self.sk_seed)
            for step in range(STEPS):
                value = f(address(layer, tree, CHAIN, leaf, index, step), value)
            ends.append(value)
        return self.hashes.chain_ends(address(layer, tree, WOTS_PUBLIC_KEY, leaf), b"".join(ends))

    def live_height(self, layer):
        return LIVE_HEIGHTS[layer] if self.mode == REGULAR else HEIGHTS[layer]

    def tree(self, layer, tree, leaf_map=map):
        """The levels of one XMSS tree. A regular key builds leaves 0 to 2^g - 1 and derives
        the right sibling at words (0, j, 1) for each height j from g to h - 1 (ZIP "Derived
        siblings", "Public key"). A high-volume key builds every leaf."""
        live = self.live_height(layer)
        chunk = 1 << min(live, 10)
        jobs = [(self.table.name, self.mode, self.sk_seed, self.pk_seed, layer, tree, start, chunk)
                for start in range(0, 1 << live, chunk)]
        level = [leaf for part in leaf_map(_leaf_chunk, jobs) for leaf in part]
        levels = [level]
        for height in range(1, live + 1):
            level = [self.hashes.parent(address(layer, tree, TREE, 0, height, i),
                                        level[2 * i], level[2 * i + 1])
                     for i in range(len(level) // 2)]
            levels.append(level)
        node, derived = level[0], {}
        for height in range(live, HEIGHTS[layer]):
            sibling = derived_sibling(self.table, self.sk_prf, self.pk_seed,
                                      address(layer, tree, TREE, 0, height, 1))
            derived[height] = sibling
            node = self.hashes.parent(address(layer, tree, TREE, 0, height + 1, 0), node, sibling)
        return {"levels": levels, "derived": derived, "root": node}

    def auth_path(self, built, layer, leaf):
        """The h sibling nodes from the leaf up (ZIP "Signing" step 3)."""
        path, index = [], leaf
        for height in range(HEIGHTS[layer]):
            if height in built["derived"]:
                if index != 0:
                    raise ValueError("position outside the regular key's live subtree")
                path.append(built["derived"][height])
            else:
                path.append(built["levels"][height][index ^ 1])
            index >>= 1
        return path

    def first_randomizer(self, message, skip=0):
        """ZIP "Signing" step 1. Returns (counter, R, D). A high-volume signer takes candidate
        0; a regular signer the first whose position avoids REGULAR_POSITION_MASK. `skip`
        passes over that many qualifying candidates, for vector generators only."""
        for counter in range(1 << 32):
            value = randomizer(self.table, self.sk_prf, self.pk_seed, message, counter)
            digest = message_digest(self.table, value, self.public_key, message)
            _, position = split_digest(digest)
            if self.mode == HIGH_VOLUME or position & REGULAR_POSITION_MASK == 0:
                if skip == 0:
                    return counter, value, digest
                skip -= 1
        raise RuntimeError("no randomizer below 2^32")

    def fors_sign(self, position, indices, trace):
        """ZIP "Signing" step 2. Returns the proofs and the FORS public key V."""
        tree, leaf = positions(position)[0]
        f, parent = self.hashes.f, self.hashes.parent
        out, roots, secrets = [], [], []
        for t in range(FORS_TREES):
            first = t << FORS_HEIGHT
            level = []
            for i in range(1 << FORS_HEIGHT):
                secret = f(address(0, tree, FORS_SECRET, leaf, 0, first + i), self.sk_seed)
                level.append(f(address(0, tree, FORS_NODE, leaf, 0, first + i), secret))
            chosen = indices[t]
            secret = f(address(0, tree, FORS_SECRET, leaf, 0, first + chosen), self.sk_seed)
            out.append(secret)
            secrets.append(secret)
            index = chosen
            for height in range(1, FORS_HEIGHT + 1):
                out.append(level[index ^ 1])
                index >>= 1
                base = t << (FORS_HEIGHT - height)
                level = [parent(address(0, tree, FORS_NODE, leaf, height, base + q),
                                level[2 * q], level[2 * q + 1])
                         for q in range(len(level) // 2)]
            roots.append(level[0])
        value = self.hashes.fors_roots(address(0, tree, FORS_ROOTS, leaf), b"".join(roots))
        trace.update(fors_secrets=[s.hex() for s in secrets], fors_roots=[r.hex() for r in roots],
                     fors_public_key=value.hex())
        return out, value

    def sign(self, message, trace=None, randomizer_skip=0, counter_rules=None):
        """ZIP "Signing". `trace` receives every intermediate. `randomizer_skip` and
        `counter_rules` ({layer: accept(G) or the counter to search from}) bend the rules for
        vector generators; an honest signer passes neither."""
        trace = trace if trace is not None else {}
        counter, value, digest = self.first_randomizer(message, randomizer_skip)
        return self._sign_digest(message, counter, value, digest, trace, counter_rules or {})

    def sign_with_randomizer_counter(self, message, counter, trace=None, counter_rules=None):
        """Signs with randomizer candidate `counter`, whatever position it selects. Vector
        generators use it to sign at a chosen position; an honest signer never does."""
        trace = trace if trace is not None else {}
        value = randomizer(self.table, self.sk_prf, self.pk_seed, message, counter)
        digest = message_digest(self.table, value, self.public_key, message)
        return self._sign_digest(message, counter, value, digest, trace, counter_rules or {})

    def _sign_digest(self, message, counter, value, digest, trace, counter_rules):
        indices, position = split_digest(digest)
        trace.update(randomizer_counter=counter, randomizer=value.hex(),
                     first_stage=first_stage(self.table, value, self.public_key, message).hex(),
                     digest=digest.hex(), fors_indices=indices, position=position, layers=[])
        out = [value]
        proofs, signed = self.fors_sign(position, indices, trace)
        out += proofs
        for layer, (tree, leaf) in enumerate(positions(position)):
            # A rule is an accept(G) function, or an integer: the honest rule searched from it.
            rule = counter_rules.get(layer)
            start, accept = (rule, None) if isinstance(rule, int) else (0, rule)
            counter, digit_hash = smallest_counter(self.hashes, layer, tree, leaf, signed,
                                                   accept, start)
            digits = digits_of(digit_hash)
            out.append(be32(counter))
            for index, digit in enumerate(digits):
                secret = self.wots_secret(layer, tree, leaf, index)
                out.append(self.hashes.chain(layer, tree, leaf, index, secret, 0, digit))
            built = self.top if layer == LAYERS - 1 else self.tree(layer, tree)
            out += self.auth_path(built, layer, leaf)
            trace["layers"].append({
                "layer": layer, "tree": tree, "leaf": leaf, "signed_value": signed.hex(),
                "counter": counter, "digit_hash": digit_hash.hex(), "digits": digits,
                "one_time_public_key": built["levels"][0][leaf].hex()
                if leaf < len(built["levels"][0]) else None,
                "derived_siblings": [built["derived"][h].hex() for h in sorted(built["derived"])],
                "root": built["root"].hex(),
            })
            signed = built["root"]
        signature = b"".join(out)
        assert len(signature) == SIGNATURE_BYTES
        return signature


def verify_reason(table, public_key, message, signature, trace=None):
    """ZIP "Verification". Returns (accepted, reason): "ok", or the first rule that fails:
    "pk-length", "sig-length", "layerN-digit-hash-top-bit", "layerN-digit-hash-digit-sum" or
    "root-mismatch"."""
    trace = trace if trace is not None else {}
    # Step 1.
    if len(public_key) != PUBLIC_KEY_BYTES:
        return False, "pk-length"
    if len(signature) != SIGNATURE_BYTES:
        return False, "sig-length"
    pk_seed, pk_root = public_key[:N], public_key[N:]
    hashes = Hashes(table, pk_seed)
    # Step 2.
    digest = message_digest(table, signature[:N], public_key, message)
    indices, position = split_digest(digest)
    where = positions(position)
    trace.update(digest=digest.hex(), fors_indices=indices, position=position, layers=[])
    at = N
    # Step 3.
    tree, leaf = where[0]
    roots = []
    for t in range(FORS_TREES):
        x = (t << FORS_HEIGHT) + indices[t]
        node = hashes.f(address(0, tree, FORS_NODE, leaf, 0, x), signature[at:at + N])
        path = [signature[at + N * (j + 1):at + N * (j + 2)] for j in range(FORS_HEIGHT)]
        at += FORS_PROOF_BYTES
        roots.append(hashes.root_from_path(
            node, x, path, lambda height, index: address(0, tree, FORS_NODE, leaf, height, index)))
    value = hashes.fors_roots(address(0, tree, FORS_ROOTS, leaf), b"".join(roots))
    trace.update(fors_public_key=value.hex())
    # Step 4.
    for layer, (tree, leaf) in enumerate(where):
        counter = int.from_bytes(signature[at:at + COUNTER_BYTES], "big")
        at += COUNTER_BYTES
        digit_hash = hashes.digit_hash(layer, tree, leaf, value, counter)
        broken = digit_check(digit_hash)
        if broken:
            return False, f"layer{layer}-digit-hash-{broken}"
        digits = digits_of(digit_hash)
        ends = []
        for index, digit in enumerate(digits):
            ends.append(hashes.chain(layer, tree, leaf, index, signature[at:at + N], digit, STEPS))
            at += N
        node = hashes.chain_ends(address(layer, tree, WOTS_PUBLIC_KEY, leaf), b"".join(ends))
        path = [signature[at + N * j:at + N * (j + 1)] for j in range(HEIGHTS[layer])]
        at += N * HEIGHTS[layer]
        value = hashes.root_from_path(
            node, leaf, path, lambda height, index: address(layer, tree, TREE, 0, height, index))
        trace["layers"].append({"layer": layer, "counter": counter, "digit_hash": digit_hash.hex(),
                                "one_time_public_key": node.hex(), "root": value.hex()})
    assert at == SIGNATURE_BYTES
    # Step 5.
    if value != pk_root:
        return False, "root-mismatch"
    return True, "ok"


def verify(table, public_key, message, signature):
    return verify_reason(table, public_key, message, signature)[0]


def layer_offset(layer):
    """ZIP "Encoding": where a layer's counter starts in the signature."""
    return N + FORS_TREES * FORS_PROOF_BYTES + sum(WOTS_BYTES + N * HEIGHTS[below]
                                                     for below in range(layer))


def regrind(table, public_key, message, signature):
    """Replaces each layer's counter, bottom up, with the smallest one whose digit hash of
    the value that layer now signs is valid. An edited signature then passes every digit
    check and reaches the root comparison. For vector generators and tests only."""
    signature = bytearray(signature)
    while True:
        trace = {}
        accepted, reason = verify_reason(table, public_key, message, bytes(signature), trace)
        if not reason.startswith("layer"):
            return bytes(signature), reason
        layer = int(reason[len("layer")])
        tree, leaf = positions(trace["position"])[layer]
        value = bytes.fromhex(trace["layers"][layer - 1]["root"] if layer
                              else trace["fors_public_key"])
        counter, _ = smallest_counter(Hashes(table, public_key[:N]), layer, tree, leaf, value)
        at = layer_offset(layer)
        signature[at:at + COUNTER_BYTES] = be32(counter)

