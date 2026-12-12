import BonsaiSpec.Scheme.Hash

/-!
# Signing keys

What the signer holds: the seeds that every node of a key is computed from, and the signing key.

Source: spec section 1.1; spec section 4.

The signer stores no FORS secret, one-time secret or tree node. Each secret is a hash of SK.seed
and an address (spec section 1.1), every node is computed from the secrets, S and, for the
derived siblings of a regular key, SK.prf, and the specification recomputes every value that a
signature needs from the seeds. An implementation may store values, such as the top tree,
as long as they are the values that the specification computes.

- `Seeds` is the mode, the public seed S and the two secrets SK.seed and SK.prf: everything that
  a node of a key is computed from. SK.seed gives every one-time secret and every FORS secret
  (`Wots.lean`, `Fors.lean`). SK.prf keys the randomizer (`Sign.lean`) and, for a regular key,
  the derived right siblings (`Xmss.lean`). The mode decides how much of each tree the key builds
  and at which positions it signs (`Pruning.lean`). FORS, the one-time signatures and the trees
  take `Seeds` as an argument, so their files import this one.
- `SecretKey` adds `PK.root`, the root of the top tree, which key generation computes from the
  seeds. `SecretKey.publicKey` is the public key `S || PK.root`.

Where the other key types live:

- the 40-byte secret K is `MasterKey`, and the public key is `PublicKey` with its encoding
  `PublicKey.encode` (`Hash.lean`); the public key's decoder `PublicKey.decode` is in
  `Signature.lean`;
- `deriveSeeds` and `keyGen` (`KeyGen.lean`) compute `Seeds` and `SecretKey` from K, S and the
  mode.

The public seed S is in both the public key and the seeds: it starts every input of F, H and T and
enters every digit hash. Each key must have a seed of its own
(`BonsaiSpec/Security/Assumptions.lean`).
-/

namespace BonsaiSpec.Scheme

/-- What every node of a key is computed from: the mode, the public seed `S` and the two derived
secrets SK.seed and SK.prf. -/
structure Seeds where
  mode : Mode
  S : Node
  skSeed : Node
  skPrf : Node
  deriving DecidableEq

/-- A signing key: the seeds and `PK.root`. -/
structure SecretKey extends Seeds where
  root : Node
  deriving DecidableEq

/-- The public key `S || PK.root` of a signing key. -/
def SecretKey.publicKey (sk : SecretKey) : PublicKey := { S := sk.S, root := sk.root }

end BonsaiSpec.Scheme
