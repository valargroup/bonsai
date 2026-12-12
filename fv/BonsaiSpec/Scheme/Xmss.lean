import BonsaiSpec.Scheme.Merkle
import BonsaiSpec.Scheme.Pruning
import BonsaiSpec.Scheme.Wots

/-!
# XMSS

One tree of the hypertree and one layer of a signature: the tree over the one-time public keys
of a position, the one-time signature of a node under one of its leaves, and the authentication
path of that leaf.

Source: spec section 3 (address type 2), spec section 4 (item 3), spec section 5 (step 3), spec
section 6 (step 4).

The hypertree has three layers of XMSS trees, of heights 8, 8 and 16 from the bottom (spec
section 1.3). Layer 2 has one tree, whose root is `PK.root`; layer 1 has 2^16 trees and layer 0
has 2^24. The leaves of a tree are one-time public keys (`otsLeaf` of `Wots.lean`), and its
parents are H at type 2. A signature has one part for each layer, an `XmssSig`: the one-time
signature of a node under the selected leaf, and the authentication path of that leaf. At layer
0 the node is the FORS public key; at layers 1 and 2 it is the root of the tree below.

**The tree of a regular key** (spec section 1.4; spec section 4, item 3). A custody key builds
every leaf. A regular key builds only the slice of the 2^b leftmost leaves of each tree, where b
is the live height of the layer (`builtHeight`, `Pruning.lean`), and takes each right sibling
above the slice from SK.prf (`derivedSibling`):

```
height h                         root
                               /      \
height h−1                (h−1,0)      <h−1,1>
                             :
                          (b+2,0)
                          /      \
height b+1           (b+1,0)      <b+1,1>
                     /      \
height b         (b,0)       <b,1>             <j,1>: derived from SK.prf,
                 /    \                         address type 2, words (0, j, 1)
                /      \
               / built  \
height 0      /__slice___\                     leaves 2^b to 2^h − 1: not built
             0  ...  2^b − 1
```

| Layer | Height h | Live height b | Built leaves | Derived siblings |
| ---: | ---: | ---: | --- | --- |
| 2 | 16 | 9 | 0 to 511 | 7, at heights 9 to 15 |
| 1 | 8 | 7 | 0 to 127 | 1, at height 7 |
| 0 | 8 | 7 | 0 to 127 | 1, at height 7 |

The root is H of the accumulated left node and the derived sibling at each height from b to
h − 1. A regular key signs only at leaves in the slice, so its authentication paths end with the
derived siblings: nine in each signature (`Signature.omittedSiblings`). A derived sibling looks
like any other path node, so the verifier is the same for both modes.

- **Hashes.** `treeParent` is H at type 2. `derivedSibling` is a right sibling that a regular key
  takes from SK.prf instead of building it.
- **The tree.** `xmssTree` builds the tree of a position with `prunedSubtree` of `Merkle.lean`.
  Its leaves are the one-time public keys `otsLeaf` of `Wots.lean`, and `builtHeight` of
  `Pruning.lean` says how much of the tree the key builds. `xmssRoot` is the root. Key generation
  and signing both use them: `keyGen` computes `PK.root` as `xmssRoot` of layer 2, tree 0, and
  each signature builds the tree of each of its three layers again.
- **Signing.** `xmssSign` is one layer of a signature, with the root of its tree. It returns
  `none` if the counter search of the one-time signature is exhausted.
- **Verification.** `xmssRootFromSig` recovers the root from one layer, with `rootFromPath` of
  `Merkle.lean`.

`XmssSig` is the part of a signature for one layer. Its bytes are in `Signature.lean`.
-/

namespace BonsaiSpec.Scheme

variable {m : Type → Type} [Monad m]

/-- The part of a signature for one layer with trees of height `h`: the four-byte counter, the 53
chain values, then the authentication path of `h` siblings from leaf to root. -/
structure XmssSig (h : Nat) where
  counter : UInt32
  chains : Vector Node chains
  path : AuthPath h
  deriving DecidableEq

/-! ## Parents and derived siblings -/

/-- The hypertree parent at height `h` and index `i` of the tree of `p`: H at type 2. -/
def treeParent (H : Hashes m) (S : Node) (p : Position) (h i : Nat) (L R : Node) : m Node :=
  H.H S (p.treeNode h i) L R

/-- The derived right sibling at height `h` of the tree of `p`:
first20(BLAKE2b-512[PRN](key = SK.prf, S || A)), where A has type 2 at the layer and tree of `p`
and words (0, h, 1). -/
def derivedSibling (H : Hashes m) (S prf : Node) (p : Position) (h : Nat) : m Node :=
  H.sibling prf S (p.treeNode h 1)

/-! ## The tree (spec section 4, item 3) -/

/-- The root of the tree of `p`, and the authentication path of the leaf of `p`.

Custody builds all the leaves and folds them to the root in index order. Regular builds the
leaves below the left node at the live height, and above it combines the accumulated left node
with the derived right sibling at each height. The path of a leaf outside the built slice is not
an authentication path. -/
def xmssTree (H : Hashes m) (k : Seeds) (p : Position) : m (Node × AuthPath (height p.layer)) :=
  prunedSubtree
    (leafAt := fun i => otsLeaf H k { p with leaf := i.toUInt32 })
    (hashParent := treeParent H k.S p)
    (siblingAt := derivedSibling H k.S k.skPrf p)
    (built := builtHeight k.mode p.layer)
    (x := p.leaf.toNat)
    (height p.layer)

/-- The root of tree `tree` of layer `layer`. -/
def xmssRoot (H : Hashes m) (k : Seeds) (layer : Fin numLayers) (tree : UInt32) : m Node :=
  (·.1) <$> xmssTree H k { layer, tree, leaf := 0 }

/-! ## Signing (spec section 5, step 3) -/

/-- One layer of a signature: the one-time signature of `V` under the key at `p` and the
authentication path of that key, together with the root of its tree. -/
def xmssSign (H : Hashes m) (k : Seeds) (p : Position) (V : Node) :
    m (Option (XmssSig (height p.layer) × Node)) := do
  let some (counter, chains) ← otsSign H k p V | return none
  let (root, path) ← xmssTree H k p
  return some ({ counter, chains, path }, root)

/-! ## Verification (spec section 6, step 4) -/

/-- The root of the tree of `p` recovered from one layer of a signature over the node `V`, or
`none` if the one-time signature is rejected. The authentication path folds into the one-time
public key with H at type 2. -/
def xmssRootFromSig (H : Hashes m) (S : Node) (p : Position) (V : Node)
    (layer : XmssSig (height p.layer)) : m (Option Node) := do
  let some leaf ← otsPublicKeyFromSig H S p V layer.counter layer.chains | return none
  some <$> rootFromPath (treeParent H S p) 0 p.leaf.toNat leaf layer.path.toList

end BonsaiSpec.Scheme
