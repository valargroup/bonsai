import BonsaiSpec.Scheme.Params

/-!
# Addresses

The 22-byte address encoding (layer, tree, type, a, b, c).

Spec section 3: the address layout, the table of address types with their words, and the rule
that splits a position into a tree and a leaf.

Every input of F, H and T, and of the digit hash G, contains an address (`Call.point` in
`Hash.lean`). The address names the place of the hash within one key: the layer, the tree, the
kind of node and its place in that tree. Two hashes of one key with different addresses
therefore hash different inputs, and the security argument treats every node of a key as a
target of its own. The encoding is injective (ENC1: `address_encode_injective` in
`BonsaiProof/Scheme/Encodings.lean`). The address does not name the key: two keys under one public
seed hash with the same function at every address, which is why each key needs a seed of its own
(`BonsaiSpec/Security/Assumptions.lean`).

An address is 22 bytes: the layer (1 byte), the tree number (8 bytes, big-endian), the type
(1 byte), then the words a, b and c (4 bytes each, big-endian). Unused words are zero. The seven
types, as in the table of spec section 3, with the function that builds each address from a
`Position`:

| Type | `AddrType` | Used for | (a, b, c) | Function |
| ---: | --- | --- | --- | --- |
| 0 | `chain` | One-time signature chain step | (leaf, chain, step) | `Position.chainStep` |
| 1 | `otsPublicKey` | Chain ends to one-time public key | (leaf, 0, 0) | `Position.otsPublicKey` |
| 2 | `tree` | Hypertree parent node | (0, height, index) | `Position.treeNode` |
| 3 | `fors` | FORS leaf or parent node | (hypertree leaf, height, index) | `Position.forsNode` |
| 4 | `forsRoots` | FORS roots to FORS public key | (hypertree leaf, 0, 0) | `Position.forsRoots` |
| 5 | `otsSecret` | One-time signature secret | (leaf, chain, 0) | `Position.otsSecret` |
| 6 | `forsSecret` | FORS secret | (hypertree leaf, 0, index) | `Position.forsSecret` |

The digit hash takes the address of type 0 with words (leaf, 0, 0): `Position.digitHash`. "Leaf"
and "hypertree leaf" are both the leaf of the position. The table writes "hypertree leaf" for the
FORS types, whose words height and index refer to the FORS trees.

The digit hash and step 0 of chain 0 share their address; the personalization `[WOT]` of G and
the length of its input (66 bytes against 106 for F) set the two apart (spec section 3). The
standard-model notions therefore use the pair of the role and the address as the tweak
(`Tweak` in `BonsaiSpec/Security/Notions.lean`).

**Positions.** A `Position` is one leaf of one tree of the hypertree: the place of a one-time
key and, at layer 0, of a FORS instance. All the addresses of a position share its layer and
tree. The 32-bit index J (`HypertreeIndex`) names a leaf among all the leaves of a layer, and
`position` splits it into a tree and a leaf (spec section 3, "Position"):

```
     31                           16 15            8 7             0
    +-------------------------------+---------------+---------------+
    |     leaf in layer 2 (top)     | leaf, layer 1 | leaf, layer 0 |
    +-------------------------------+---------------+---------------+
    |<----- tree in layer 1 ------>|
    |<------------- tree in layer 0 -------------->|
```

Signing and verification start from `position 0 J`, with J from the digest (`Digest.lean`), and
take the position of each higher layer from the tree number of the layer below.
-/

namespace BonsaiSpec.Scheme

/-- The address types of spec section 3, with the type numbers of FIPS 205. -/
inductive AddrType where
  /-- Type 0: one-time signature chain step. -/
  | chain
  /-- Type 1: chain ends to one-time public key. -/
  | otsPublicKey
  /-- Type 2: hypertree parent node. -/
  | tree
  /-- Type 3: FORS leaf or parent node. -/
  | fors
  /-- Type 4: FORS roots to FORS public key. -/
  | forsRoots
  /-- Type 5: one-time signature secret. -/
  | otsSecret
  /-- Type 6: FORS secret. -/
  | forsSecret
  deriving DecidableEq, Repr

/-- The type number, one byte. -/
def AddrType.byte : AddrType → UInt8
  | .chain => 0
  | .otsPublicKey => 1
  | .tree => 2
  | .fors => 3
  | .forsRoots => 4
  | .otsSecret => 5
  | .forsSecret => 6

/-- An address: a layer, a tree number, a type and three words (spec section 3). -/
structure Address where
  layer : UInt8
  tree : UInt64
  type : AddrType
  a : UInt32
  b : UInt32
  c : UInt32
  deriving DecidableEq, Repr

/-- The 22-byte encoding: the one-byte layer, the eight-byte big-endian tree number, the one-byte
type, then the three words as four big-endian bytes each. -/
def Address.encode (A : Address) : Bytes :=
  #[A.layer] ++ be64 A.tree ++ #[A.type.byte] ++ be32 A.a ++ be32 A.b ++ be32 A.c

/-- One leaf of one tree of the hypertree: the place of a one-time key and, at layer 0, of a FORS
instance. -/
structure Position where
  layer : Fin numLayers
  tree : UInt32
  leaf : UInt32
  deriving DecidableEq, Repr

/-- The index `J` of a leaf among all the leaves of one layer of the hypertree, a 32-bit number
(spec section 3, "Position"). At layer 0 it is the position that the message digest gives, and at
layers 1 and 2 it is the tree number of the layer below. -/
abbrev HypertreeIndex := UInt32

/-- **Position** (spec section 3): at layer `layer` with height `h`, the index `J` names tree
`J >> h` and leaf `J mod 2^h`. -/
def position (layer : Fin numLayers) (J : HypertreeIndex) : Position :=
  { layer
    tree := J >>> (height layer).toUInt32
    leaf := J % (1 <<< (height layer).toUInt32) }

/-- The address of type `type` with words `(a, b, c)` at the layer and tree of `p`. -/
def Position.address (p : Position) (type : AddrType) (a b c : UInt32) : Address :=
  { layer := p.layer.val.toUInt8, tree := p.tree.toUInt64, type, a, b, c }

/-- Type 0, words (leaf, chain, step): step `step` of chain `chain` of the one-time key at `p`. -/
def Position.chainStep (p : Position) (chain step : Nat) : Address :=
  p.address .chain p.leaf chain.toUInt32 step.toUInt32

/-- Type 0, words (leaf, 0, 0): the address in the digit hash of the one-time key at `p`. It is
also the address of step 0 of chain 0. -/
def Position.digitHash (p : Position) : Address :=
  p.address .chain p.leaf 0 0

/-- Type 1, words (leaf, 0, 0): chain ends to the public key of the one-time key at `p`. -/
def Position.otsPublicKey (p : Position) : Address :=
  p.address .otsPublicKey p.leaf 0 0

/-- Type 2, words (0, height, index): a parent node of the tree of `p`. -/
def Position.treeNode (p : Position) (height index : Nat) : Address :=
  p.address .tree 0 height.toUInt32 index.toUInt32

/-- Type 3, words (hypertree leaf, height, index): a leaf or parent node of the FORS instance at
`p`. The index counts across all eighteen trees: the node at height `j` and position `i` of tree
`t` has index `t·2^(10−j) + i`. -/
def Position.forsNode (p : Position) (height index : Nat) : Address :=
  p.address .fors p.leaf height.toUInt32 index.toUInt32

/-- Type 4, words (hypertree leaf, 0, 0): FORS roots to the public key of the FORS instance at
`p`. -/
def Position.forsRoots (p : Position) : Address :=
  p.address .forsRoots p.leaf 0 0

/-- Type 5, words (leaf, chain, 0): the secret of chain `chain` of the one-time key at `p`. -/
def Position.otsSecret (p : Position) (chain : Nat) : Address :=
  p.address .otsSecret p.leaf chain.toUInt32 0

/-- Type 6, words (hypertree leaf, 0, index): the FORS secret at absolute leaf index `index` of
the FORS instance at `p`. -/
def Position.forsSecret (p : Position) (index : Nat) : Address :=
  p.address .forsSecret p.leaf 0 index.toUInt32

end BonsaiSpec.Scheme
