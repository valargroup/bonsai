import Extracted.Funs
import Refinement.Bytes
import BonsaiSpec.Concrete.Scheme

/-!
# The readers of the signing key

The key of the specification that a Rust signing key holds, and the other readings of Rust
values that the statements of the signer and of key generation in `Refinement/Theorems.lean` use.
`SignRefines` signs with `secretKeyOf key`, and its premise `KeyBuilt` reads the public seed of the
key through `node`. `KeyGenRefines` reads the 40-byte secret with `secretOf`, and
`LeafChunksRefine` splits the leaves with `chunksOf`. This file is reviewed with `Theorems.lean`:
it is part of what gives the statements their meaning. It is a file of its own because the proof
files, which `Theorems.lean` imports, use these definitions too.

- `node`: a Rust `[u8; 20]` as a `Node` of the specification, the same 20 bytes;
- `modeOf`: a Rust `KeyMode` as a `Mode`;
- `seedsOf`: the mode, the public seed, SK.seed and SK.prf of a Rust signing key;
- `secretKeyOf`: the seeds, and `PK.root` from the last 20 bytes of the public key;
- `secretOf`: a Rust `[u8; 40]` as the 40-byte secret `K` of key generation;
- `chunksOf`: the chunks that `chunks_mut(size)` gives of a list.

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

/-- A Rust `[u8; 40]` as the 40-byte secret `K` of key generation: the same bytes. -/
def secretOf (a : Std.Array U8 40#usize) : MasterKey := ⟨⟨ofArray a, size_ofArray a⟩⟩

/-- The chunks that `chunks_mut(size)` gives of a list, for `size > 0`: chunk `i` holds the
elements from `i * size` up to `(i + 1) * size` or the end of the list, for every `i` with
`i * size` below the length. -/
def chunksOf {α : Type} (size : Nat) (l : List α) : List (List α) :=
  (List.range ((l.length + size - 1) / size)).map fun i => (l.drop (i * size)).take size

end Refinement
