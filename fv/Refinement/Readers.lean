import Extracted.Funs
import Refinement.Bytes
import BonsaiSpec.Concrete.Scheme

/-!
# The readers of the signing key

The statements and their proofs use these readers to interpret Rust inputs and keys.
They are reviewed together with `Bytes.lean`, `Statements.lean` and `Theorems.lean`.
-/

namespace Refinement

open Aeneas Aeneas.Std
open Refinement.Bytes
open BonsaiSpec.Scheme
open zpq_blake2_160

/-- A Rust node as a specification node: the same 20 bytes. -/
def node (a : Std.Array U8 20#usize) : Node := ⟨ofArray a, size_ofArray a⟩

/-- A Rust key mode as a mode. -/
def modeOf : mode.KeyMode → Mode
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

end Refinement
