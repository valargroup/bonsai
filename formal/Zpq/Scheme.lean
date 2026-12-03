module

public import Std

@[expose] public section

/-! Byte-level ZPQ-SHA2-160 for the 7,860-byte profile. The caller supplies the SHA functions.
All SHA-512 uses, including HMAC, call the same function on their actual input. -/
namespace Zpq

abbrev Bytes := List UInt8

structure Hashes (m : Type → Type) where
  sha256 : Bytes → m Bytes
  sha512 : Bytes → m Bytes
  sha384 : Bytes → m Bytes

def zeros (n : Nat) : Bytes := List.replicate n 0

def be (width value : Nat) : Bytes :=
  (List.range width).reverse.map fun i => UInt8.ofNat (value / 256^i)

def number (b : Bytes) : Nat := b.foldl (fun n digit => 256*n + digit.toNat) 0

def address (layer tree kind x y z : Nat) : Bytes :=
  be 1 layer ++ be 8 tree ++ be 1 kind ++ be 4 x ++ be 4 y ++ be 4 z

def label : Bytes := "ZPQ-SHA2-160/FORS/v1".toUTF8.data.toList

def heights : List Nat := [8, 8, 16]

def f [Monad m] (h : Hashes m) (seed addr val : Bytes) : m Bytes := do
  return (← h.sha256 (seed ++ zeros 44 ++ addr ++ val)).take 20

def t [Monad m] (h : Hashes m) (seed addr val : Bytes) : m Bytes := do
  return (← h.sha512 (seed ++ zeros 108 ++ addr ++ val)).take 20

structure View where
  leaves : List Nat
  index : Nat
  deriving BEq, Repr

def unpackView (d : Nat) : View :=
  ⟨(List.range 18).map (fun i => (d / 2^32) / 2^(180 - 10*(i+1)) % 1024), d % 2^32⟩

def parseDigest (outer : Bytes) := unpackView (number outer / 2^(512-212))

inductive Mode where
  | regular | custody
  deriving BEq, DecidableEq, Repr

/-- Mask the nine position bits selecting omitted subtrees. -/
def omitted (index : Nat) :=
  ((BitVec.ofNat 32 index) &&& 0xfe008080).toNat

def positionScore (mode : Mode) (index : Nat) :=
  match mode with
  | .regular => omitted index
  | .custody => 0

def binding [Monad m] (h : Hashes m) (pk msg : Bytes) :=
  h.sha384 ("ZPQ-SHA2-160/BUFF/v1".toUTF8.data.toList ++ pk ++ msg)

def innerInput (r pk msg : Bytes) := r ++ pk ++ label ++ msg
def outerInput (r pk inner : Bytes) := r ++ pk.take 20 ++ inner ++ zeros 4

def digest [Monad m] (h : Hashes m) (r pk msg : Bytes) : m View := do
  let inner ← h.sha512 (innerInput r pk msg)
  return parseDigest (← h.sha512 (outerInput r pk inner))

/-- A fixed-width base-8 representation, least significant digit first. -/
def octal : Nat → Nat → List Nat
  | 0, _ => []
  | w+1, x => x%8 :: octal w (x/8)

def digits (encoded : Bytes) : List Nat :=
  (octal 53 (number encoded)).reverse

def validEncoding (encoded : Bytes) : Bool :=
  number encoded < 2^159 && (digits encoded).sum == 232

def wotsLabel : Bytes := "ZPQ-SHA2-160/WOTS/v1".toUTF8.data.toList

/-- The same SHA-256 oracle also supplies the addressed chain steps. -/
def wotsDigest [Monad m] (h : Hashes m) (seed : Bytes) (layer tree leaf : Nat)
    (value counter : Bytes) : m Bytes := do
  let addr := address layer tree 0 leaf 0 0
  return (← h.sha256 (wotsLabel ++ seed ++ addr ++ value ++ counter)).take 20

def chain [Monad m] (h : Hashes m) (seed : Bytes) (layer tree leaf i start count : Nat)
    (value : Bytes) : m Bytes :=
  (List.range count).foldlM (fun v j =>
    f h seed (address layer tree 0 leaf i (start+j)) v) value

def ascend [Monad m] (h : Hashes m) (seed : Bytes) (addr : Nat → Nat → Bytes)
    (value : Bytes) (index height : Nat) (path : Bytes) : m Bytes :=
  (List.range height).foldlM (fun v j =>
    let i := index / 2^j
    let sib := (path.drop (20*j)).take 20
    t h seed (addr (j+1) (i/2)) (if i%2 = 0 then v ++ sib else sib ++ v)) value

def forsRoot [Monad m] (h : Hashes m) (seed : Bytes) (v : View) (proof : Bytes) : m Bytes := do
  let tree := v.index / 256
  let leaf := v.index % 256
  let addr := address 0 tree 3 leaf
  let roots ← v.leaves.zipIdx.mapM fun (selected, i) => do
    let index := 1024*i + selected
    let part := proof.drop (220*i)
    let value ← f h seed (addr 0 index) (part.take 20)
    ascend h seed addr value index 10 (part.drop 20)
  t h seed (address 0 tree 4 leaf 0 0) roots.flatten

def readLayer [Monad m] (h : Hashes m) (seed : Bytes) (layer height index : Nat)
    (value sig : Bytes) : m (Option (Bytes × Bytes)) := do
  let tree := index / 2^height
  let leaf := index % 2^height
  let hashed ← wotsDigest h seed layer tree leaf value (sig.take 4)
  let encoded := digits hashed
  if !validEncoding hashed then return none
  let endpoints ← encoded.zipIdx.mapM fun (digit, i) =>
    chain h seed layer tree leaf i digit (7-digit) ((sig.drop (4 + 20*i)).take 20)
  let bot ← t h seed (address layer tree 1 leaf 0 0) endpoints.flatten
  return some (hashed, ← ascend h seed (address layer tree 2 0) bot leaf height (sig.drop 1064))

/-- Verify the signature and return the truncated encoding hash actually used in
each of its three layers. Failure to parse, bind, encode or match the root yields none. -/
def verifiedEncodings [Monad m] (h : Hashes m) (pk msg sig : Bytes) : m (Option (List Bytes)) := do
  if pk.length != 40 || sig.length != 7860 then return none
  let bound ← binding h pk msg
  if sig.drop 7812 != bound then return none
  let v ← digest h (sig.take 20) pk bound
  let seed := pk.take 20
  let mut value ← forsRoot h seed v (sig.drop 20)
  let mut remaining := (sig.take 7812).drop 3980
  let mut index := v.index
  let mut encodings := []
  for (height, layer) in heights.zipIdx do
    let some (encoding, root) ← readLayer h seed layer height index value remaining | return none
    encodings := encoding :: encodings
    value := root
    remaining := remaining.drop (1064 + 20*height)
    index := index / 2^height
  if remaining.isEmpty && value == pk.drop 20 then return some encodings.reverse
  return none

def verify [Monad m] (h : Hashes m) (pk msg sig : Bytes) : m Bool := do
  return (← verifiedEncodings h pk msg sig).isSome

end Zpq

end
