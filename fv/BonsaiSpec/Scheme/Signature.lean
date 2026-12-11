import BonsaiSpec.Scheme.Fors
import BonsaiSpec.Scheme.Xmss

/-!
# Signature layout

The fields of a signature and of a public key, and their byte encodings.

Source: spec section 7; spec section 1.1 (the public key).

The signer outputs bytes and the verifier reads bytes, and the security games give the adversary
the encoded public key and accept a forgery as bytes. This file is the codec between those bytes
and the structured values that `Sign.lean` and `Verify.lean` work on: spec section 7 in one file.

`Signature.encode` writes the fields in order. `Signature.decode` reads each field at its offset
in the table of spec section 7 and accepts exactly the byte strings of 7,812 bytes. There are no
headers, length prefixes, optional fields or trailing bytes:

| Bytes | Field | Lean |
| --- | --- | --- |
| 0–20 | Randomizer R | `R` |
| 20–3980 | Eighteen FORS proofs of 220 bytes | `fors` |
| 3980–5044 | Layer 0 counter and 53 chain values | `layer0.counter`, `layer0.chains` |
| 5044–5204 | Layer 0 path, eight siblings | `layer0.path` |
| 5204–6268 | Layer 1 counter and chain values | `layer1.counter`, `layer1.chains` |
| 6268–6428 | Layer 1 path, eight siblings | `layer1.path` |
| 6428–7492 | Layer 2 counter and chain values | `layer2.counter`, `layer2.chains` |
| 7492–7812 | Layer 2 path, sixteen siblings | `layer2.path` |

Offsets are zero-based and end-exclusive, and the offsets are `offsetR`, `offsetFors`,
`offsetOts` and `offsetPath` of `Params.lean`. Every byte string of 7,812 bytes decodes to a
signature, so `verify` decides validity on the decoded fields and rejects only other lengths at
this step.

The sizes of the fields are the parameters of `Params.lean`: `forsTrees` proofs with `forsHeight`
siblings each, and `chains` chain values and `height layer` siblings in each layer. The parts of
a signature are defined with their components, `ForsProof` in `Fors.lean` and `XmssSig` in
`Xmss.lean`. This file defines `Signature` and the bytes of all three.

The public key is `PublicKey` of `Hash.lean`, with its encoding `PublicKey.encode` there, since
the digest hashes the encoded key. `PublicKey.decode`, here, accepts exactly the byte strings of
40 bytes: the public seed `S`, then `PK.root`.

`Signature.counters` and `Signature.omittedSiblings` select fields that the test vectors record.

This file holds the definitions. That decoding inverts encoding is proven in
`BonsaiProof/Scheme/Codec.lean`, in the namespace `BonsaiProof.Scheme.SpecLemmas`:

- `Signature.decode_encode`: `Signature.decode sig.encode = some sig`;
- `PublicKey.decode_encode`: `PublicKey.decode pk.encode = some pk`;
- `Signature.size_encode` and `PublicKey.size_encode`: the encodings have `signatureBytes` and
  `publicKeyBytes` bytes.
-/

namespace BonsaiSpec.Scheme

/-- A signature: the randomizer R, eighteen FORS proofs, then the three layers from the bottom. -/
structure Signature where
  R : Node
  fors : Vector ForsProof forsTrees
  layer0 : XmssSig (height 0)
  layer1 : XmssSig (height 1)
  layer2 : XmssSig (height 2)
  deriving DecidableEq

/-- The one-time counters of a signature, from layer 0. -/
def Signature.counters (sig : Signature) : Vector UInt32 numLayers :=
  #v[sig.layer0.counter, sig.layer1.counter, sig.layer2.counter]

/-- The siblings of a signature that a regular key derives, in wire order: one at height 7 in
layer 0, one at height 7 in layer 1, and seven at heights 9 to 15 in layer 2. -/
def Signature.omittedSiblings (sig : Signature) : Array Node :=
  sig.layer0.path.toArray.extract (liveHeight 0) (height 0)
    ++ sig.layer1.path.toArray.extract (liveHeight 1) (height 1)
    ++ sig.layer2.path.toArray.extract (liveHeight 2) (height 2)

/-! ## Encoding -/

/-- The 220 bytes of a FORS proof. -/
def ForsProof.encode (proof : ForsProof) : Bytes :=
  proof.secret.toArray ++ concatNodes proof.path.toArray

/-- The bytes of one layer: `be32` of the counter, the chain values, the path. -/
def XmssSig.encode {h : Nat} (layer : XmssSig h) : Bytes :=
  be32 layer.counter ++ concatNodes layer.chains.toArray ++ concatNodes layer.path.toArray

/-- The 7,812 bytes of a signature. There are no headers, length prefixes, optional fields or
trailing bytes. -/
def Signature.encode (sig : Signature) : Bytes :=
  sig.R.toArray
    ++ sig.fors.toArray.flatMap ForsProof.encode
    ++ sig.layer0.encode
    ++ sig.layer1.encode
    ++ sig.layer2.encode

/-! ## Decoding -/

/-- The FORS proof in the 220 bytes of `data` from byte offset `offset`. -/
def ForsProof.read (data : Bytes) (offset : Nat) : ForsProof :=
  { secret := nodeAt data offset
    path := Vector.ofFn fun j => nodeAt data (offset + nodeBytes * (1 + j)) }

/-- The fields of layer `layer` in the signature bytes `data`: the counter and the chain values
from `offsetOts layer`, and the path from `offsetPath layer`. -/
def XmssSig.read (data : Bytes) (layer : Fin numLayers) : XmssSig (height layer) :=
  { counter := be32At data (offsetOts layer)
    chains := Vector.ofFn fun i => nodeAt data (offsetOts layer + counterBytes + nodeBytes * i)
    path := Vector.ofFn fun j => nodeAt data (offsetPath layer + nodeBytes * j) }

/-- The signature with encoding `data`. A byte string of any length other than 7,812 is not a
signature. -/
def Signature.decode (data : Bytes) : Option Signature :=
  if data.size = signatureBytes then
    some
      { R := nodeAt data offsetR
        fors := Vector.ofFn fun t => ForsProof.read data (offsetFors + forsProofBytes * t)
        layer0 := XmssSig.read data 0
        layer1 := XmssSig.read data 1
        layer2 := XmssSig.read data 2 }
  else none

/-- The public key with encoding `data`: `S` is the first 20 bytes and `PK.root` the last 20. A
byte string of any length other than 40 is not a public key. -/
def PublicKey.decode (data : Bytes) : Option PublicKey :=
  if data.size = publicKeyBytes then some { S := nodeAt data 0, root := nodeAt data nodeBytes }
  else none

end BonsaiSpec.Scheme
