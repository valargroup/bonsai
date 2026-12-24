import BonsaiSpec.Concrete.Blake2
import BonsaiSpec.Scheme.KeyGen
import BonsaiSpec.Scheme.Sign
import BonsaiSpec.Scheme.Trace

/-!
# The scheme with BLAKE2

The primitives `Hashes.blake2`, and key generation, signing and verification with them. These are
the functions that implementations are compared with and that produce the test vectors. Each is
the generic function in the monad `Id`, taken out of the monad with `Id.run`.

`Hashes.blake2` is the instance of the hash family `Hashes` (`BonsaiSpec/Scheme/Hash.lean`) with
BLAKE2 of `BonsaiSpec/Concrete/Blake2.lean`. It is defined here, and not with `Hashes`, so that
`BonsaiSpec/Scheme` names no hash function: the specification is a function of the hash family,
and this file is the one place where it meets BLAKE2. A point of `Hashes` carries the fields of
the BLAKE2 call that the specification varies, the key and the personalization, and
`Hashes.blake2` passes them to `Blake2.blake2s` and `Blake2.blake2b` with the digest lengths of
spec section 3, 32 and 64 bytes. Every other field of the parameter block is the default of
RFC 7693.

- The executable `vectors` (`Vectors.lean`) computes `vectors/kat.json` from `keyGen`,
  `signDetail` and `verify`, and CI checks that the file equals it byte for byte.
- The refinement statements of `fv/Refinement/` are stated against these functions:
  `VerifyRefines` against `verify`, and the signer statements against `sign` and `keyGen`.
- The security games run the same generic functions with oracles instead of BLAKE2
  (`BonsaiSpec/Security/Games.lean`), so the scheme that is tested and refined is the scheme that is
  attacked.
-/

namespace BonsaiSpec.Concrete

open Scheme

/-- The four primitives as BLAKE2 (spec section 3): a 32-byte BLAKE2s digest cut to its first 20
bytes, and a 64-byte BLAKE2b digest, unkeyed or keyed, each with the personalization of the
point. The all-zero personalization is the default of RFC 7693. -/
def _root_.BonsaiSpec.Scheme.Hashes.blake2 : Hashes Id where
  query
    | .blake2s person input =>
      let digest := Blake2.blake2s 32 #[] person.toArray input
      pure (Vector.ofFn fun i : Fin 20 => digest[i])
    | .blake2b person input => pure (Blake2.blake2b 64 #[] person.toArray input)
    | .blake2bKey40 key person input => pure (Blake2.blake2b 64 key.toArray person.toArray input)
    | .blake2bKey20 key person input => pure (Blake2.blake2b 64 key.toArray person.toArray input)

-- BLAKE2b-512(P), as spec section 4 gives it: a check of the 171 bytes of the parameter block.
#guard Blake2.Test.hex (Hashes.blake2.paramHash).run ==
  "edf0bd5e5b93b2839f6da2094599800ae7c964a6c3e366dc357a8a1d2bce8907" ++
  "b64afd357038e3baad5daeba66cb9a457399ce166d23bcb9a26c48f7df1a3e8a"

/-- Key generation (spec section 4). -/
def keyGen (K : MasterKey) (S : Node) (mode : Mode) : SecretKey :=
  (Scheme.keyGen Hashes.blake2 K S mode).run

/-- Signing with the intermediate values (spec section 5). -/
def signDetail (sk : SecretKey) (ctx M : Bytes) : Except SignError SignDetail :=
  (Scheme.signDetail Hashes.blake2 sk ctx M).run

/-- Signing (spec section 5). -/
def sign (sk : SecretKey) (ctx M : Bytes) : Except SignError Signature :=
  (Scheme.sign Hashes.blake2 sk ctx M).run

/-- Verification (spec section 6). -/
def verify (pk ctx M sig : Bytes) : Bool :=
  (Scheme.verify Hashes.blake2 pk ctx M sig).run

/-- Verification with its trace. -/
def verifyTrace (pk ctx M sig : Bytes) : Bool × Array Query :=
  (Scheme.verifyTrace Hashes.blake2 pk ctx M sig).run

end BonsaiSpec.Concrete
