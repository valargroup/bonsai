# ZPQ-SHA2-160 specification

ZPQ-SHA2-160 is an experimental hash-based signature scheme proposed for Zcash transparent outputs. It uses the FORS and XMSS constructions of [FIPS 205](https://csrc.nist.gov/pubs/fips/205/final), fixed-sum one-time signatures and an outer SHA-384 signature binding. The [security notes](security.md) describe the assumptions and modeled signing budgets.

## 1. Structure

FORS signs the message digest by revealing one secret and a Merkle authentication path in each of eighteen trees. A three-layer hypertree connects that FORS public key to the signer's public root. A one-time key in the bottom layer signs the FORS public key. Each layer above signs the root of the tree below it. Verification reconstructs all three roots and compares the last one with the public key.

The digest selects a 32-bit FORS key position. A custody signer can use any position. A regular signer searches for a randomizer that selects a position under one of 512 live top leaves. The signature carries the same authentication path lengths for both modes.

## 2. Parameters

| Parameter | Value |
| --- | --- |
| Node, secret and seed size | 20 bytes |
| FORS | 18 trees of height 10 |
| XMSS heights | 18, 7, 7 from the top, 32 levels in all |
| Regular subtree | Height 9, with nine derived siblings above it |
| Grinding bits | 0 |
| One-time signature | 54 base-8 digits, seven steps per chain, digit sum 234 |
| Counter per layer | 4 bytes, big-endian |
| Inner message label | ASCII `ZPQ-SHA2-160/FORS/v1` |
| Digit label | ASCII `ZPQ-SHA2-160/WOTS/v1` |
| Public key | 40 bytes |
| Signature | 20 + 18 × 220 + 3 × 1,084 + 32 × 20 + 48 = 7,920 bytes |

All ASCII labels in this specification are literal bytes without a terminator.

## 3. Hashes and addresses

`||` concatenates bytes. `first20` keeps the first 20 bytes. `be32(x)` is x as four big-endian bytes. S is the public seed, the first half of the public key.

An address A is 22 bytes: a one-byte layer, an eight-byte big-endian tree number, a one-byte type, then three four-byte big-endian words (a, b, c). Unused words are zero. It is the compressed address of FIPS 205 with the same type numbers.

| Type | Used for | (a, b, c) |
| --- | --- | --- |
| 0 | One-time signature chain step | (leaf, chain, step) |
| 1 | Chain ends to one-time public key | (leaf, 0, 0) |
| 2 | Hypertree parent node | (0, height, index) |
| 3 | FORS leaf or parent node | (hypertree leaf, height, index) |
| 4 | FORS roots to FORS public key | (hypertree leaf, 0, 0) |
| 5 | One-time signature secret | (leaf, chain, 0) |
| 6 | FORS secret | (hypertree leaf, 0, index) |

FORS node indices count across all eighteen trees: the node at height j and position i of tree t has index t·2^(10−j) + i.

- **F**(A, X) = first20(SHA-256(S || 44 zero bytes || A || X)), for a 20-byte X.
- **T**(A, X) = first20(SHA-512(S || 108 zero bytes || A || X)), for X of any whole number of nodes. A Merkle parent is T over its left child followed by its right child. A node with an even index is a left child.
- **Binding.** For caller-supplied message bytes M, B = SHA-384(ASCII `ZPQ-SHA2-160/BUFF/v1` || public key || M). B is always 48 bytes. It is the sole message input to inner signing and is appended to the signature.
- **Message digest.** I = SHA-512(R || public key || inner message label || B), then D = SHA-512(R || S || I || four zero bytes). Read D most-significant bit first within each byte. Bits [0, 180) are eighteen ten-bit FORS indices. Bits [180, 212) are the 32-bit hypertree position J. The grinding field begins at bit 212 and has width zero. Subsequent bits are unused.
- **Digits.** For a node V signed by the one-time key at a given layer, tree and leaf, and a four-byte counter c: G = first20(SHA-256(digit label || S || A || V || c)), where A has type 0 and words (leaf, 0, 0). Append two zero bits to the 160 bits of G and split the 162 bits into 54 three-bit digits, most significant first. Its input is 86 bytes and an input of F is 106, so the two can never be equal.
- **Position.** At layer ℓ with height h, a 32-bit or shorter index J names tree J >> h and leaf J mod 2^h. Layer 0 is the bottom layer.

## 4. Key generation

Key generation takes three 20-byte inputs and a mode. Encode regular as byte 0 and custody as byte 1. The third input is the public seed S. For the first input with role byte 0, and the second with role byte 1, compute the first 20 bytes of HMAC-SHA-512 keyed by that input over (ASCII `ZPQ-SHA2-160/key/v1` || mode byte || role byte). The resulting keys are SK.seed and SK.prf respectively. The mode must be retained for recovery.

1. A one-time signature secret is F(A, SK.seed) with A of type 5 for that layer, tree, leaf and chain.
2. A one-time public key is computed from its 54 secrets. Advance each secret through seven chain steps, where step s (0 to 6) applies F with type 0 and words (leaf, chain, s). Hash the 54 chain ends in order with T at type 1. The result is a leaf of the hypertree.
3. The top tree is at layer 2, tree 0. For custody, build all 262,144 leaves and fold them to the root in index order. For regular, build only the first 512 leaves and fold them to the height-9 left subtree root. At each height h from 9 through 17, derive the right sibling as the first 20 bytes of HMAC-SHA-512 keyed by SK.prf over (S || ASCII `ZPQ-SHA2-160/pruned-node/v3` || A), where A is type 2 at layer 2, tree 0 with words (0, h, 1). Combine the accumulated left node and this sibling using T at (0, h+1, 0). The height-18 result is PK.root.
4. The public key is S || PK.root.

## 5. Signing

To sign a message M of any length:

1. Compute the binding B. For c from 0 to 2^32−1, compute R = the first 20 bytes of HMAC-SHA-512 keyed by SK.prf over (S || inner message label || B || be32(c)). Compute D and J. Custody accepts the first candidate. Regular accepts the first J < 2^23, about one in 512. Exhausting a counter ends the operation without a signature.
2. **FORS.** At layer 0, tree J >> 7, leaf J mod 128, for each tree t from 0 through 17, generate the secret at absolute index x as F(A, SK.seed) with type 6 and words (hypertree leaf, 0, x). Hash that secret with F at type 3 and the same words for the leaf. Output the secret at x = 1024·t + i_t and its ten siblings from leaf to root. Use T at type 3 for parents. Hash the eighteen roots in order with T at type 4 to obtain the first signed node V.
3. **XMSS.** For layers 0, 1 and 2 take the tree and leaf from J using that layer's height. Starting at zero, choose the first four-byte counter for which the digits of V sum to 234. The mean is about 1,971 trials with the two padded bits. Output the counter, each chain secret advanced by its digit, and the authentication path from leaf to root. Set V to that root and J to the tree number for the next layer.
4. Append B after the last path.

**Why a fixed sum.** A one-time signature reveals each chain at the step given by its digit, and anyone can advance a revealed value further. A forger could therefore raise digits at will unless something forces another digit down. FIPS 205 adds checksum chains for this. Here every valid set of digits has the same sum, so raising one digit means lowering another, which would need a hash preimage. That removes the checksum chains and makes the verifier's work the same for every signature.

Signing is deterministic. A verifier cannot tell which counters the signer skipped: it verifies the position selected by R and checks the digit sum at every layer. The verifier never applies the regular signer’s live-position restriction.

## 6. Verification

Given a public key, a message M and a signature:

1. Require exactly 40 public-key bytes and 7,920 signature bytes. Recompute B from the supplied key and exact message. Reject if it differs from the final 48 bytes.
2. Compute D using the first 20 bytes as R and B as the inner message. Extract all eighteen indices and the full unsigned position J.
3. Recover each FORS root. Hash its secret into a leaf with type 3 at height 0. At each subsequent height, use the low bit of the current absolute index to order the node and its sibling, shift the index right and hash the pair with T at the parent address. Compress the eighteen roots with type 4 to obtain V.
4. At each XMSS layer read the counter, derive the digits of V and reject unless they sum to 234. Advance the supplied chains from their digits through step 7 and hash their endpoints with T at type 1. Fold the authentication path into that leaf with T at type 2. Pass the resulting V and the tree number to the next layer.
5. Accept only when the final V equals PK.root. Each valid signature takes 144 remaining chain steps per layer (54 × 7 − 234), plus one digit hash per layer.

## 7. Signature layout

Offsets are zero-based and end-exclusive. There are no headers, length prefixes, optional fields or trailing bytes.

| Bytes | Field |
| --- | --- |
| 0–20 | Randomizer R |
| 20–3980 | Eighteen FORS proofs of 220 bytes |
| 3980–5064 | Layer 0 counter and 54 chain values |
| 5064–5204 | Layer 0 path, seven siblings |
| 5204–6288 | Layer 1 counter and chain values |
| 6288–6428 | Layer 1 path, seven siblings |
| 6428–7512 | Layer 2 counter and chain values |
| 7512–7872 | Layer 2 path, eighteen siblings |
| 7872–7920 | SHA-384 binding B |

## 8. Relationship to FIPS 205

The construction retains address-separated tree hashing, chain steps and FORS proofs. Its 20-byte nodes, uneven heights, base-8 chains and bit-packed digest are specific to this profile. WOTS+C replaces checksum chains with a counter and a fixed digit sum. The selected layout opens every FORS tree and requires zero ordinary grinding bits. Regular-key pruning, mode-separated seeds, deterministic randomizer search and the SHA-384 BUFF wrapper are specified above. [SPHINCS+C](https://csrc.nist.gov/csrc/media/Events/2022/fourth-pqc-standardization-conference/documents/papers/sphincs-plus-c-pqc2022.pdf) · [BUFF](https://eprint.iacr.org/2020/1525)

## 9. Test vectors

The [vectors](../vectors/) include ten numbered Ledger fixtures and labeled cases for both modes. Honest cases record the input seeds, binding, FORS indices and public key, full position, counters and all three layer roots. Regular cases also record the nine omitted siblings. The custody case selects a position with bit 31 set. Negative cases cover incorrect digit sums in each layer, binding mismatches, omitted nodes, and message, key and length changes. The Rust tests regenerate the vectors, and the independent Python implementation verifies them.
