import BonsaiSpec.Scheme.Keys
import BonsaiSpec.Scheme.Xmss

/-!
# Key generation

Seed derivation from the master key K, and the signing key with its public key, in both key
modes.

Source: spec section 4.

Key generation takes three inputs with types of their own: the 40-byte secret `K : MasterKey`, the
public seed `S : Node` and the `Mode`. `deriveSeeds` gives SK.seed and SK.prf, and `Seeds`
(`Keys.lean`) holds them with `S` and the mode: everything that a node of the key is computed
from. `keyGen` adds `PK.root`, the root of the top tree.

The steps of spec section 4, with the function of each:

- the seeds: `deriveSeeds` hashes the parameter block P once (`Hashes.paramHash`), then derives
  SK.seed with role byte 0 and SK.prf with role byte 1 (`MasterKey.skSeed`, `MasterKey.skPrf` in
  `Hash.lean`): BLAKE2b-512 keyed by all 40 bytes of K, over the 66 bytes of the mode byte, the
  role byte and BLAKE2b-512(P), truncated to 20 bytes;
- items 1 and 2, the one-time secrets and public keys: `otsSecret` and `otsLeaf` (`Wots.lean`);
- item 3, the top tree: `xmssRoot` of layer 2, tree 0 (`Xmss.lean`). A custody key builds all
  65,536 leaves; a regular key builds leaves 0 to 511 and derives the seven right siblings at
  heights 9 to 15 from SK.prf;
- item 4, the public key `S || PK.root`: `SecretKey.publicKey` (`Keys.lean`).

**Why the derivation has these inputs.** Both seeds depend on all of K, so changing either half
of K changes every one-time key. The mode byte makes the keys of one K in the two modes
unrelated. Hashing P binds every parameter and personalization that decides what a one-time key
signs, so a retuned parameter set gives unrelated secrets rather than one-time keys that sign
other nodes. The derivation has the default personalization: the 40-byte key length, which no
other call has, sets it apart (`Hash.lean`).

The public seed S is an input, not derived here: spec section 4 requires a seed of its own for each
key, uniform or derived from the wallet's secrets under a path that no other key uses. In the
security games K and S are uniform and independent (`BonsaiSpec/Security/Games.lean`). The nodes of
a key are defined with their components, and signing uses the same definitions for the trees it
builds.
-/

namespace BonsaiSpec.Scheme

variable {m : Type → Type} [Monad m]

/-- SK.seed and SK.prf from the 40-byte secret `K` and the mode:
first20(BLAKE2b-512(key = K, mode byte || role byte || BLAKE2b-512(P))) for role bytes 0 and
1. -/
def deriveSeeds (H : Hashes m) (K : MasterKey) (mode : Mode) : m (Node × Node) := do
  let hashP ← H.paramHash
  let skSeed ← K.skSeed H mode hashP
  let skPrf ← K.skPrf H mode hashP
  return (skSeed, skPrf)

/-- Key generation from the 40-byte secret `K`, the public seed `S` and the mode. `PK.root` is
the root of the top tree: layer 2, tree 0. -/
def keyGen (H : Hashes m) (K : MasterKey) (S : Node) (mode : Mode) : m SecretKey := do
  let (skSeed, skPrf) ← deriveSeeds H K mode
  let k : Seeds := { mode, S, skSeed, skPrf }
  let root ← xmssRoot H k 2 0
  return { k with root }

end BonsaiSpec.Scheme
