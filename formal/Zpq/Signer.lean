module

public import Zpq.Scheme

@[expose] public section

namespace Zpq

/-- HMAC-SHA-512 for the 20- or 40-byte keys used here. Both calls share the SHA-512 function with the
message digest and tree hashes. -/
def hmac [Monad m] (h : Hashes m) (secret payload : Bytes) : m Bytes := do
  let block := secret ++ zeros (128 - secret.length)
  let inner ← h.sha512 (block.map (· ^^^ 0x36) ++ payload)
  return (← h.sha512 (block.map (· ^^^ 0x5c) ++ inner)).take 20

def siblingLabel : Bytes := "ZPQ-SHA2-160/pruned-node/v1".toUTF8.data.toList

/-- The parameter block in section 4, with bottom layer first and length-prefixed labels. -/
def parameterBlock : Bytes :=
  [20, 18, 10, 0, 3, 8, 7, 8, 7, 16, 9, 3, 53, 232, 1, 4].flatMap (be 4) ++
    [label, digestLabel, wotsLabel, siblingLabel].flatMap (fun x => be 4 x.length ++ x)

def derive [Monad m] (h : Hashes m) (mode : Mode) (role : UInt8) (secret prf : Bytes) : m Bytes := do
  let params ← h.sha512 parameterBlock
  hmac h (secret ++ prf) ("ZPQ-SHA2-160/key/v1".toUTF8.data.toList ++
    [if mode == Mode.regular then 0 else 1, role] ++ params)

def randomizer [Monad m] (h : Hashes m) (secret seed msg : Bytes) (counter : Nat) :=
  hmac h secret (seed ++ label ++ msg ++ be 4 counter)

/-- Try the first candidate, then the rest. None represents the Rust exhaustion panic. -/
def firstAccepted [Monad m] (draw : Nat → m α) (score : α → Nat) (target : Nat) :
    Nat → Nat → m (Option α)
  | 0, _ => pure none
  | fuel+1, counter => do
    let candidate ← draw counter
    if score candidate == target then return some candidate
    firstAccepted draw score target fuel (counter+1)

def randomizerInput [Monad m] (h : Hashes m) (secret pk msg : Bytes) (counter : Nat) :
    m (Bytes × Bytes) := do
  let r ← randomizer h secret (pk.take 20) msg counter
  let inner ← h.sha512 (innerInput r pk msg)
  return (r, outerInput r pk inner)

def randomizerSearch [Monad m] (mode : Mode) (h : Hashes m) (prepare : Nat → m (Bytes × Bytes))
    (fuel start : Nat) : m (Option (Bytes × View)) :=
  firstAccepted (m := m) (fun counter => do
    let (r, input) ← prepare counter
    return (r, parseDigest (← h.sha512 input)))
    (fun candidate => positionScore mode candidate.2.index) 0 fuel start

def findRandomizer [Monad m] (mode : Mode) (h : Hashes m) (secret pk msg : Bytes) :=
  randomizerSearch mode h (randomizerInput h secret pk msg) (2^32) 0

/-- Compute the node with local index i at height h. -/
def subtree [Monad m] (leaf : Nat → m Bytes) (parent : Nat → Nat → Bytes → m Bytes) :
    Nat → Nat → m Bytes
  | 0, i => leaf i
  | height+1, i => do
    let left ← subtree leaf parent height (2*i)
    let right ← subtree leaf parent height (2*i+1)
    parent (height+1) i (left ++ right)

/-- Only one sibling per height is serialized, from the leaf upwards. -/
def openTree [Monad m] (leaf : Nat → m Bytes) (parent : Nat → Nat → Bytes → m Bytes)
    (height index : Nat) : m Bytes := do
  let siblings ← (List.range height).mapM fun j =>
    subtree leaf parent j ((index / 2^j) ^^^ 1)
  return siblings.flatten

def wotsEndpoints [Monad m] (h : Hashes m) (secret seed : Bytes) (layer tree leaf : Nat)
    (steps : List Nat) : m (List Bytes) :=
  steps.zipIdx.mapM fun (stop, i) => do
    let start ← f h seed (address layer tree 5 leaf i 0) secret
    chain h seed layer tree leaf i 0 stop start

def treeLeaf [Monad m] (h : Hashes m) (secret seed : Bytes) (layer tree index : Nat) : m Bytes := do
  let ends ← wotsEndpoints h secret seed layer tree index (List.replicate 53 7)
  t h seed (address layer tree 1 index 0 0) ends.flatten

def treeParent [Monad m] (h : Hashes m) (seed : Bytes) (layer tree height i : Nat) :=
  t h seed (address layer tree 2 0 height i)

def liveHeight (mode : Mode) (layer height : Nat) : Nat :=
  if mode == .custody then height else if layer == 2 then 9 else 7

def omittedSibling [Monad m] (h : Hashes m) (prf seed : Bytes) (layer tree height : Nat) :=
  hmac h prf (seed ++ siblingLabel ++
    address layer tree 2 0 height 1)

def upperPath [Monad m] (h : Hashes m) (prf seed : Bytes) (layer tree live full : Nat) : m Bytes := do
  let nodes ← (List.range (full-live)).mapM fun j => omittedSibling h prf seed layer tree (live+j)
  return nodes.flatten

/-- The two secret arguments here and in sign have already been mode- and role-derived. -/
def keygen [Monad m] (mode : Mode) (h : Hashes m) (secret prf seed : Bytes) : m Bytes := do
  let live := liveHeight mode 2 16
  let left ← subtree (treeLeaf h secret seed 2 0) (treeParent h seed 2 0) live 0
  let path ← upperPath h prf seed 2 0 live 16
  let root ← ascend h seed (fun j => address 2 0 2 0 (live+j)) left 0 (16-live) path
  return seed ++ root

def signFors [Monad m] (h : Hashes m) (secret seed : Bytes) (v : View) : m Bytes := do
  let tree := v.index / 256
  let leaf := v.index % 256
  let parts ← v.leaves.zipIdx.mapM fun (selected, i) => do
    let offset := i*1024
    let secretAt := fun j => f h seed (address 0 tree 6 leaf 0 (offset+j)) secret
    let mkLeaf := fun j => do
      f h seed (address 0 tree 3 leaf 0 (offset+j)) (← secretAt j)
    let parent := fun height j => t h seed (address 0 tree 3 leaf height (offset/2^height+j))
    let opening ← secretAt selected
    return opening ++ (← openTree mkLeaf parent 10 selected)
  return parts.flatten

/-- The reference signer caches the top tree. Recomputing paths gives the same
bytes with deterministic hash functions; the model does not charge honest calls to q. -/
def sign [Monad m] (mode : Mode) (h : Hashes m) (secret prf pk msg : Bytes) : m (Option Bytes) := do
  let some (r,v) ← findRandomizer mode h prf pk msg | return none
  let seed := pk.take 20
  let fors ← signFors h secret seed v
  let mut out := r ++ fors
  let mut value ← forsRoot h seed v fors
  let mut index := v.index
  for (height, layer) in heights.zipIdx do
    let leaf := index % 2^height
    let tree := index / 2^height
    let some (counter, hashed) ← firstAccepted (fun i => do
      let counter := be 4 i
      return (counter, ← wotsDigest h seed layer tree leaf value counter))
      (fun candidate => if validEncoding candidate.2 then 0 else 1) 0 (2^32) 0 | return none
    let chains ← wotsEndpoints h secret seed layer tree leaf (digits hashed)
    let live := liveHeight mode layer height
    let low ← openTree (treeLeaf h secret seed layer tree) (treeParent h seed layer tree) live leaf
    let path := low ++ (← upperPath h prf seed layer tree live height)
    let layerSig := counter ++ chains.flatten ++ path
    out := out ++ layerSig
    let some (_, root) ← readLayer h seed layer height index value layerSig | return none
    value := root
    index := tree
  return some out

end Zpq

end
