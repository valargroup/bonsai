module

public import Std

@[expose] public section

/-! Byte-level ZPQ-SHA2-160 at 0ee4de45. The caller supplies two hash functions.
All SHA-512 uses, including HMAC, call the same function on their actual input. -/
namespace Zpq

abbrev Bytes := List UInt8

structure Hashes (m : Type → Type) where
  sha256 : Bytes → m Bytes
  sha512 : Bytes → m Bytes

def zeros (n : Nat) : Bytes := List.replicate n 0

def be (width value : Nat) : Bytes :=
  (List.range width).reverse.map fun i => UInt8.ofNat (value / 256^i)

def number (b : Bytes) : Nat := b.foldl (fun n digit => 256*n + digit.toNat) 0

def address (layer tree kind x y z : Nat) : Bytes :=
  be 1 layer ++ be 8 tree ++ be 1 kind ++ be 4 x ++ be 4 y ++ be 4 z

def label : Bytes := "ZPQ-SHA2-160/FORS/v1".toUTF8.data.toList

def heights : List Nat := [7, 7, 6, 9]

def f [Monad m] (h : Hashes m) (seed addr val : Bytes) : m Bytes := do
  return (← h.sha256 (seed ++ zeros 44 ++ addr ++ val)).take 20

def t [Monad m] (h : Hashes m) (seed addr val : Bytes) : m Bytes := do
  return (← h.sha512 (seed ++ zeros 108 ++ addr ++ val)).take 20

structure View where
  leaves : List Nat
  grind : Nat
  index : Nat
  deriving BEq, Repr

def digest [Monad m] (h : Hashes m) (r pk msg : Bytes) : m View := do
  let inner ← h.sha512 (r ++ pk ++ label ++ msg)
  let outer ← h.sha512 (r ++ pk.take 20 ++ inner ++ zeros 4)
  let d := number outer / 2^(512-181)
  return ⟨(List.range 16).map (fun i => d / 2^(181 - 9*(i+1)) % 512),
          d / 2^29 % 256, d % 2^29⟩

/-- A fixed-width base-8 representation, least significant digit first. -/
def octal : Nat → Nat → List Nat
  | 0, _ => []
  | w+1, x => x%8 :: octal w (x/8)

def checksum (data : List Nat) := (data.map (7 - ·)).sum

def digits (node : Bytes) : List Nat :=
  let data := (octal 54 (4 * number node)).reverse
  data ++ (octal 3 (checksum data)).reverse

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
  let tree := v.index / 128
  let leaf := v.index % 128
  let addr := address 0 tree 3 leaf
  let roots ← v.leaves.zipIdx.mapM fun (selected, i) => do
    let index := 512*i + selected
    let part := proof.drop (200*i)
    let value ← f h seed (addr 0 index) (part.take 20)
    ascend h seed addr value index 9 (part.drop 20)
  t h seed (address 0 tree 4 leaf 0 0) roots.flatten

def layerRoot [Monad m] (h : Hashes m) (seed : Bytes) (layer height index : Nat)
    (value sig : Bytes) : m Bytes := do
  let tree := index / 2^height
  let leaf := index % 2^height
  let endpoints ← (digits value).zipIdx.mapM fun (digit, i) =>
    chain h seed layer tree leaf i digit (7-digit) ((sig.drop (20*i)).take 20)
  let bot ← t h seed (address layer tree 1 leaf 0 0) endpoints.flatten
  ascend h seed (address layer tree 2 0) bot leaf height (sig.drop 1140)

def verify [Monad m] (h : Hashes m) (pk msg sig : Bytes) : m Bool := do
  if pk.length != 40 || sig.length != 8360 then return false
  let v ← digest h (sig.take 20) pk msg
  if v.grind != 0 then return false
  let seed := pk.take 20
  let mut value ← forsRoot h seed v (sig.drop 20)
  let mut remaining := sig.drop 3220
  let mut index := v.index
  for (height, layer) in heights.zipIdx do
    value ← layerRoot h seed layer height index value remaining
    remaining := remaining.drop (1140 + 20*height)
    index := index / 2^height
  return remaining.isEmpty && value == pk.drop 20

end Zpq

end
