import Extracted.Funs
import Refinement.Bytes
import BonsaiSpec.Concrete.Scheme

/-!
# The readers of the signing key

The key of the specification that a Rust signing key holds. The statement `SignRefines` of
`Refinement/Theorems.lean` signs with `secretKeyOf key`, and its premise `KeyBuilt` reads the
public seed of the key through `node`. This file is reviewed with `Theorems.lean`: it is part of
what gives the statement its meaning. It is a file of its own because the proof files, which
`Theorems.lean` imports, use these definitions too.

- `node`: a Rust `[u8; 20]` as a `Node` of the specification, the same 20 bytes;
- `modeOf`: a Rust `KeyMode` as a `Mode`;
- `seedsOf`: the mode, the public seed, SK.seed and SK.prf of a Rust signing key;
- `secretKeyOf`: the seeds, and `PK.root` from the last 20 bytes of the public key.

The bytes are read through `ofArray` of `Refinement/Bytes.lean`.
-/

namespace Refinement

open Aeneas Aeneas.Std
open Refinement.Bytes
open BonsaiSpec.Scheme
open zpq_blake2_160

/-- A Rust node as a specification node: the same 20 bytes. -/
def node (a : Std.Array U8 20#usize) : Node := ⟨ofArray a, size_ofArray a⟩

/-- A Rust key mode as a mode. -/
def modeOf : sign.KeyMode → Mode
  | .Regular => .regular
  | .Custody => .custody

/-- The seeds of a Rust signing key: its mode, the public seed of its hashes, SK.seed and
SK.prf. -/
def seedsOf (signer : sign.SigningKey) : Seeds :=
  { mode := modeOf signer.mode
    S := node signer.hashes.pk_seed
    skSeed := node signer.sk_seed
    skPrf := node signer.sk_prf }

/-- A Rust signing key as a secret key of the specification: its seeds, and `PK.root` from the
last 20 bytes of its public key. -/
def secretKeyOf (signer : sign.SigningKey) : SecretKey :=
  { toSeeds := seedsOf signer, root := nodeAt (ofArray signer.public_key) 20 }

end Refinement
