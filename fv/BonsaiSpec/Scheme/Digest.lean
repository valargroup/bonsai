import BonsaiSpec.Scheme.Hash

/-!
# Message digest

The message with its context M', the two-stage digest D(I(·)), and the FORS indices and position
J read from it. The randomizer that the digest takes is the call `Hashes.randomizer`.

Source: spec section 3 ("Message with context", "Message digest"); the bit layout is spec
section 1.2.

The digest decides what a signature reveals: which FORS instance signs (the position J) and
which leaf of each of its eighteen trees is opened (the FORS indices).

- `messageWithContext` is M' = 0x00 || len(ctx) || ctx || M, for a context of at most 255 bytes
  (`maxContextBytes`): the encoding of FIPS 205 pure SLH-DSA. Signing and verification take the
  context and the message separately and form M' here, once; the randomizer and the first digest
  stage hash M', and nothing else in the scheme reads the context or the message. The length
  byte says where the context ends, so M' determines both the context and the message: two
  different pairs of a context of at most 255 bytes and a message give two different M'
  (`messageWithContext_inj` in `BonsaiProof/Scheme/Codec.lean`). A
  longer context has no encoding, and `messageWithContext` gives `none`: `sign` refuses it
  (`Sign.lean`) and `verify` rejects it (`Verify.lean`).
- `messageDigest` is I = BLAKE2b-512[MSG](R || public key || M'), then
  D = BLAKE2b-512[DGS](R || S || I). Each stage has its own personalization, so the two stages
  are different functions even when the bytes they hash coincide. The input of I is 60 bytes and
  M', and the input of D is exactly 104 bytes. The randomizer comes before the message, and the
  public key enters I, so a digest depends on the key and on a randomizer that the signer keys
  with SK.prf. There is no pre-hash of M.
- `forsIndices` and `positionJ` read the first 212 bits of D, most significant bit first within
  each byte:

```
    |<------------ 180 bits ------------>|<----- 32 bits ----->|
    +-------+-------+-- ... --+----------+---------------------+---------
    |  i_0  |  i_1  |         |   i_17   |          J          | unused
    +-------+-------+-- ... --+----------+---------------------+---------
    0       10      20        170        180                   212
```

Bits 212 to 511 are unused: there is no grinding field (`grindBits` is 0).

Signing computes the digest of each randomizer candidate (`randomizerCandidate` in `Sign.lean`),
and verification the digest of the randomizer in the signature (`verifySignature` in
`Verify.lean`). The notion ITSR of `BonsaiSpec/Security/Notions.lean` is stated for this digest.
-/

namespace BonsaiSpec.Scheme

variable {m : Type → Type} [Monad m]

/-- **Message with context** (spec section 3): M' = 0x00 || one byte holding the length of
`ctx` || `ctx` || `M`, for a context of at most 255 bytes. A context over 255 bytes has no
encoding, and the result is `none`. -/
def messageWithContext (ctx M : Bytes) : Option Bytes :=
  if ctx.size ≤ maxContextBytes then some (#[0, ctx.size.toUInt8] ++ ctx ++ M) else none

/-- The message digest D of the randomizer `R`, the public key and the message with its context
`M'`: I = BLAKE2b-512[MSG](R || public key || M'), then D = BLAKE2b-512[DGS](R || S || I). -/
def messageDigest (H : Hashes m) (R : Node) (pk : PublicKey) (M' : Bytes) : m Digest512 := do
  let digestI ← H.I R pk M'
  H.D R pk.S digestI

/-- Eighteen FORS indices, one for each FORS tree: index `t` selects a leaf of FORS tree `t`. -/
abbrev ForsIndices := Vector Nat forsTrees

/-- The eighteen FORS indices: bits [0, 180) of D, ten bits each. Index `t` selects a leaf of
FORS tree `t`. -/
def forsIndices (D : Digest512) : ForsIndices :=
  Vector.ofFn fun t => bits D.toArray (forsHeight * t) forsHeight

/-- The hypertree position J: bits [180, 212) of D. -/
def positionJ (D : Digest512) : HypertreeIndex :=
  (bits D.toArray (forsTrees * forsHeight) 32).toUInt32

end BonsaiSpec.Scheme
