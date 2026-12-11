import BonsaiSpec.Scheme.Hash
import Mathlib.Data.Set.Operations

/-!
# Encodings and domain separation

ENC1 to ENC3, R1 and the tweak part of ENC4: the encodings of the specification are injective,
distinct calls of the table of spec section 3 evaluate distinct points, and a point decodes to at
most one call, with one role, one address and one payload. Other files cite the results of this
file by these labels.

Source: spec section 3 ("Separate inputs for separate roles").

* ENC1: `Address.encode` is injective and 22 bytes long (`address_encode_injective`,
  `address_encode_size`), with the sizes and injectivity of the encodings it uses.
* ENC2 / R1: `decode` reads a point back into the call that evaluates it, and `decode_point` is
  the round trip `decode c.point = some c` for every call `c`. So `Call.point` is injective
  (`point_injective`): two calls with one point are one call, with one role, one address and one
  payload (`eq_of_point_eq`, `point_ne_of_role_ne`). The statement has no side condition, on the
  public seed or on anything else: a point carries the personalization of its call, so calls
  with different personalizations differ whatever their input bytes are, and the calls that
  share a primitive and a personalization differ in the length of their input.
  `blake2s_of_decode_G` shows that a point that decodes to a digit-hash call is a point of
  BLAKE2s with the personalization `[WOT]`; `Returns` states a property of every value that a
  reader returns.
* ENC3: the input sizes of the ten calls (`F_size` to `sibling_size`, `parameterBlock_size`) and
  the first block of F, H and T (`F_firstBlock`, `H_firstBlock`, `T_firstBlock`).
* ENC4 (tweaks only): `tweak` is the role and address of the five calls that take an address;
  equal points give equal tweaks (`tweak_eq_of_point_eq`).
* `OfSeed S` are the calls of the key with public seed `S`.

The decoder splits by primitive, then by personalization, then by the length of the input, as in
the table of `BonsaiSpec/Scheme/Hash.lean`. It works on the byte list of the input.

* BLAKE2s-256 with no personalization: F and H by length (106 and 126 bytes).
* BLAKE2s-256 with `[WOT]`: G.
* Unkeyed BLAKE2b-512 with `[MSG]`: I; with `[DGS]`: D.
* Unkeyed BLAKE2b-512 with no personalization: P by equality with `parameterBlock`, otherwise T.
  A T input of `n` nodes has `150 + 20 · n` bytes, and P has 171.
* BLAKE2b-512 keyed by 40 bytes, with no personalization: seed derivation.
* BLAKE2b-512 keyed by 20 bytes: randomizer with `[RND]`, derived sibling with `[PRN]`.

A point with any other personalization is the point of no call.
-/

namespace BonsaiProof.Scheme.Encodings

open BonsaiSpec.Scheme

/-! ## Readers -/

/-- A reader of a prefix of a byte list: the value and the remaining bytes, or `none`. -/
abbrev Reader := StateT (List UInt8) Option

namespace Reader

/-- One byte. -/
def byte : Reader UInt8 := fun l =>
  match l with
  | [] => none
  | b :: r => some (b, r)

/-- The next `n` bytes. -/
def take (n : Nat) : Reader (List UInt8) := fun l =>
  if n ≤ l.length then some (l.take n, l.drop n) else none

/-- The next `n` bytes as a vector. -/
def vec (n : Nat) : Reader (Vector UInt8 n) := fun l =>
  if h : n ≤ l.length then
    some (⟨(l.take n).toArray, by simp only [List.size_toArray, List.length_take]; omega⟩,
      l.drop n)
  else none

/-- The next 20 bytes as a node. -/
def node : Reader Node := vec 20

/-- The bytes `p` exactly. -/
def lit (p : List UInt8) : Reader Unit := fun l =>
  if l.take p.length = p then some ((), l.drop p.length) else none

/-- All remaining bytes. -/
def rest : Reader (List UInt8) := fun l => some (l, [])

/-- All remaining bytes but the last `n`. -/
def initial (n : Nat) : Reader (List UInt8) := fun l =>
  if n ≤ l.length then some (l.take (l.length - n), l.drop (l.length - n)) else none

/-- The number with big-endian bytes `l`. -/
def ofBE (l : List UInt8) : Nat := l.foldl (fun acc b => 256 * acc + b.toNat) 0

/-- A big-endian 32-bit word. -/
def word32 : Reader UInt32 := do
  let v ← take 4
  pure (ofBE v).toUInt32

/-- A big-endian 64-bit word. -/
def word64 : Reader UInt64 := do
  let v ← take 8
  pure (ofBE v).toUInt64

/-- `n` nodes. -/
def nodesN : Nat → Reader (List Node)
  | 0 => pure []
  | n + 1 => do
    let v ← node
    let vs ← nodesN n
    pure (v :: vs)

/-- As many whole nodes as the remaining length holds. -/
def nodes : Reader (Array Node) := fun l =>
  (nodesN (l.length / 20) l).map fun (vs, r) => (vs.toArray, r)

/-- The value of `p` on `l` if `p` reads all of `l`. -/
def run {α : Type} (p : Reader α) (l : List UInt8) : Option α :=
  match p l with
  | some (a, []) => some a
  | _ => none

end Reader

/-! ## Decoding the fields -/

/-- The address type with type number `b`. -/
def addrTypeOfByte (b : UInt8) : Option AddrType :=
  if b = 0 then some .chain
  else if b = 1 then some .otsPublicKey
  else if b = 2 then some .tree
  else if b = 3 then some .fors
  else if b = 4 then some .forsRoots
  else if b = 5 then some .otsSecret
  else if b = 6 then some .forsSecret
  else none

/-- The mode with mode byte `b`. -/
def modeOfByte (b : UInt8) : Option Mode :=
  if b = 0 then some .regular else if b = 1 then some .custody else none

namespace Reader

/-- One byte read by `f`. -/
def byteWith {α : Type} (f : UInt8 → Option α) : Reader α := fun l =>
  match l with
  | [] => none
  | b :: r => (f b).map (·, r)

/-- A 22-byte address. -/
def address : Reader Address := do
  let layer ← byte
  let tree ← word64
  let type ← byteWith addrTypeOfByte
  let a ← word32
  let b ← word32
  let c ← word32
  pure { layer, tree, type, a, b, c }

end Reader

open Reader

/-! ## Decoding the calls -/

/-- F: `S`, 44 zero bytes, an address and a node. -/
def parseF : Reader Call := do
  let S ← node
  lit (zeros 44).toList
  let A ← address
  let X ← node
  pure (.F S A X)

/-- G: `S`, an address, a node and a counter. -/
def parseG : Reader Call := do
  let S ← node
  let A ← address
  let V ← node
  let c ← word32
  pure (.G S A V c)

/-- H: `S`, 44 zero bytes, an address and two nodes. -/
def parseH : Reader Call := do
  let S ← node
  lit (zeros 44).toList
  let A ← address
  let L ← node
  let R ← node
  pure (.H S A L R)

/-- T: `S`, 108 zero bytes, an address and the nodes. -/
def parseT : Reader Call := do
  let S ← node
  lit (zeros 108).toList
  let A ← address
  let X ← nodes
  pure (.T S A X)

/-- I: `R`, the public key and the message with its context. -/
def parseI : Reader Call := do
  let R ← node
  let pkS ← node
  let root ← node
  let M' ← rest
  pure (.I R { S := pkS, root } M'.toArray)

/-- D: `R`, `S` and the first stage. -/
def parseD : Reader Call := do
  let R ← node
  let S ← node
  let digestI ← vec 64
  pure (.D R S digestI)

/-- Seed derivation under the key `K`: the mode and role bytes and the parameter hash. -/
def parseSeed (K : Vector UInt8 40) : Reader Call := do
  let mode ← byteWith modeOfByte
  let role ← byte
  let hashP ← vec 64
  pure (.seed ⟨K⟩ mode role hashP)

/-- Randomizer under the key `prf`: `S`, the message with its context and a counter. -/
def parseRandomizer (prf : Node) : Reader Call := do
  let S ← node
  let M' ← initial 4
  let c ← word32
  pure (.randomizer prf S M'.toArray c)

/-- Derived sibling under the key `prf`: `S` and an address. -/
def parseSibling (prf : Node) : Reader Call := do
  let S ← node
  let A ← address
  pure (.sibling prf S A)

/-- **Decoder** (ENC2, R1): the call that evaluates a point, or `none` if no call does. -/
def decode : Point → Option Call
  | .blake2s person input =>
    let l := input.toList
    if person = noPersonalization then
      if l.length = 106 then parseF.run l
      else if l.length = 126 then parseH.run l
      else none
    else if person = digitPersonalization then parseG.run l
    else none
  | .blake2b person input =>
    let l := input.toList
    if person = messagePersonalization then parseI.run l
    else if person = digestPersonalization then parseD.run l
    else if person = noPersonalization then
      if l = parameterBlock.toList then some .paramHash else parseT.run l
    else none
  | .blake2bKey40 K person input =>
    if person = noPersonalization then (parseSeed K).run input.toList else none
  | .blake2bKey20 prf person input =>
    if person = randomizerPersonalization then (parseRandomizer prf).run input.toList
    else if person = siblingPersonalization then (parseSibling prf).run input.toList
    else none

/-! ## The personalizations are distinct

The decoder tells the calls of one primitive apart by their personalization first. Each
personalization that it tests after another differs from that one. -/

theorem digitPersonalization_ne : digitPersonalization ≠ noPersonalization := by decide

theorem messagePersonalization_ne : messagePersonalization ≠ noPersonalization := by decide

theorem digestPersonalization_ne : digestPersonalization ≠ noPersonalization := by decide

theorem digestPersonalization_ne_message : digestPersonalization ≠ messagePersonalization := by
  decide

theorem siblingPersonalization_ne_randomizer :
    siblingPersonalization ≠ randomizerPersonalization := by
  decide

/-! ## Sizes of the encodings (ENC1, ENC3) -/

@[simp] theorem be32_size (x : UInt32) : (be32 x).size = 4 := rfl

@[simp] theorem be64_size (x : UInt64) : (be64 x).size = 8 := rfl

@[simp] theorem zeros_size (n : Nat) : (zeros n).size = n := by simp [zeros]

set_option maxRecDepth 4000 in
/-- The parameter block P is 171 bytes (ENC3). -/
@[simp] theorem parameterBlock_size : parameterBlock.size = 171 := by decide

/-- `concatNodes` of `k` nodes is `20·k` bytes. -/
@[simp] theorem concatNodes_size (X : Array Node) : (concatNodes X).size = 20 * X.size := by
  rw [← Array.length_toList]
  simp [concatNodes, List.map_const', List.sum_replicate_nat, Nat.mul_comm]

/-- ENC1: an address is 22 bytes. -/
@[simp] theorem address_encode_size (A : Address) : A.encode.size = 22 := by
  simp [Address.encode]

/-! ## Reading -/

namespace Reader

variable {α β : Type}

theorem bind_apply {p : Reader α} {f : α → Reader β} {l r : List UInt8} {a : α}
    (h : p l = some (a, r)) : (p >>= f) l = f a r := by
  simp [bind, StateT.bind, h]

theorem bind_none {p : Reader α} {f : α → Reader β} {l : List UInt8} (h : p l = none) :
    (p >>= f) l = none := by
  simp [bind, StateT.bind, h]

@[simp] theorem pure_apply (a : α) (l : List UInt8) : (pure a : Reader α) l = some (a, l) := rfl

theorem run_eq {p : Reader α} {l : List UInt8} {a : α} (h : p (l ++ []) = some (a, [])) :
    run p l = some a := by
  simp only [List.append_nil] at h
  simp [run, h]

@[simp] theorem byte_bind (f : UInt8 → Reader β) (b : UInt8) (r : List UInt8) :
    (byte >>= f) (b :: r) = f b r := bind_apply rfl

theorem byteWith_bind (g : UInt8 → Option α) (f : α → Reader β) {b : UInt8} {a : α}
    (h : g b = some a) (r : List UInt8) : (byteWith g >>= f) (b :: r) = f a r :=
  bind_apply (by simp [byteWith, h])

theorem vec_apply {n : Nat} (v : Vector UInt8 n) (r : List UInt8) :
    vec n (v.toArray.toList ++ r) = some (v, r) := by
  have hv : v.toArray.toList.length = n := by simp
  simp only [vec, List.length_append, hv, Nat.le_add_right, ↓reduceDIte, List.take_left' hv,
    List.drop_left' hv]

@[simp] theorem vec_bind {n : Nat} (f : Vector UInt8 n → Reader β) (v : Vector UInt8 n)
    (r : List UInt8) : (vec n >>= f) (v.toArray.toList ++ r) = f v r :=
  bind_apply (vec_apply v r)

@[simp] theorem node_bind (f : Node → Reader β) (v : Node) (r : List UInt8) :
    (node >>= f) (v.toArray.toList ++ r) = f v r :=
  bind_apply (vec_apply v r)

theorem lit_apply (p r : List UInt8) : lit p (p ++ r) = some ((), r) := by
  simp [lit]

@[simp] theorem lit_bind (f : Unit → Reader β) (p r : List UInt8) :
    (lit p >>= f) (p ++ r) = f () r :=
  bind_apply (lit_apply p r)

@[simp] theorem rest_bind (f : List UInt8 → Reader β) (l : List UInt8) :
    (rest >>= f) l = f l [] :=
  bind_apply rfl

@[simp] theorem initial_bind {n : Nat} (f : List UInt8 → Reader β) (p r : List UInt8)
    (h : r.length = n) : (initial n >>= f) (p ++ r) = f p r := by
  refine bind_apply ?_
  simp [initial, h]

theorem word32_apply (x : UInt32) (r : List UInt8) :
    word32 ((be32 x).toList ++ r) = some (x, r) := by
  simp [word32, take, be32, ofBE, bind, StateT.bind, pure, StateT.pure]
  apply UInt32.toNat_inj.mp
  have := x.toNat_lt_size
  simp [Nat.shiftRight_eq_div_pow, UInt32.size] at *
  omega

@[simp] theorem word32_bind (f : UInt32 → Reader β) (x : UInt32) (r : List UInt8) :
    (word32 >>= f) ((be32 x).toList ++ r) = f x r :=
  bind_apply (word32_apply x r)

theorem word64_apply (x : UInt64) (r : List UInt8) :
    word64 ((be64 x).toList ++ r) = some (x, r) := by
  simp [word64, take, be64, ofBE, bind, StateT.bind, pure, StateT.pure]
  apply UInt64.toNat_inj.mp
  have := x.toNat_lt_size
  simp [Nat.shiftRight_eq_div_pow, UInt64.size] at *
  omega

@[simp] theorem word64_bind (f : UInt64 → Reader β) (x : UInt64) (r : List UInt8) :
    (word64 >>= f) ((be64 x).toList ++ r) = f x r :=
  bind_apply (word64_apply x r)

end Reader

theorem addrTypeOfByte_byte (t : AddrType) : addrTypeOfByte t.byte = some t := by
  cases t <;> decide

theorem modeOfByte_byte (mode : Mode) : modeOfByte mode.byte = some mode := by
  cases mode <;> decide

namespace Reader

theorem address_apply (A : Address) (r : List UInt8) :
    address (A.encode.toList ++ r) = some (A, r) := by
  simp only [Address.encode, Array.toList_append, List.append_assoc, address]
  simp only [List.cons_append, List.nil_append, byte_bind, word64_bind]
  rw [byteWith_bind _ _ (addrTypeOfByte_byte A.type)]
  simp only [word32_bind, pure_apply]

@[simp] theorem address_bind {β : Type} (f : Address → Reader β) (A : Address) (r : List UInt8) :
    (address >>= f) (A.encode.toList ++ r) = f A r :=
  bind_apply (address_apply A r)

end Reader

namespace Reader

theorem nodesN_apply (X : List Node) (r : List UInt8) :
    nodesN X.length (X.flatMap (fun v => v.toArray.toList) ++ r) = some (X, r) := by
  induction X with
  | nil => rfl
  | cons v X ih =>
    simp only [nodesN, List.length_cons, List.flatMap_cons, List.append_assoc, node_bind]
    rw [bind_apply ih]
    rfl

@[simp] theorem nodes_bind {β : Type} (f : Array Node → Reader β) (X : Array Node) :
    (nodes >>= f) ((concatNodes X).toList ++ []) = f X [] := by
  refine bind_apply ?_
  have hl : ((concatNodes X).toList ++ []).length / 20 = X.toList.length := by simp
  simp only [nodes, hl]
  simp only [concatNodes, Array.toList_flatMap, nodesN_apply, Option.map_some]

end Reader

/-! ## The round trip (ENC2, R1) -/

theorem decode_F (S : Node) (A : Address) (X : Node) :
    decode (Call.F S A X).point = some (.F S A X) := by
  have hl : (S.toArray ++ zeros 44 ++ A.encode ++ X.toArray).toList.length = 106 := by simp
  simp only [decode, Call.point, hl, ↓reduceIte]
  apply run_eq
  simp only [Array.toList_append, List.append_assoc, parseF, node_bind, lit_bind, address_bind,
    pure_apply]

theorem decode_G (S : Node) (A : Address) (V : Node) (c : UInt32) :
    decode (Call.G S A V c).point = some (.G S A V c) := by
  simp only [decode, Call.point, digitPersonalization_ne, ↓reduceIte]
  apply run_eq
  simp only [Array.toList_append, List.append_assoc, parseG, node_bind, address_bind,
    word32_bind, pure_apply]

theorem decode_H (S : Node) (A : Address) (L R : Node) :
    decode (Call.H S A L R).point = some (.H S A L R) := by
  have hl : (S.toArray ++ zeros 44 ++ A.encode ++ L.toArray ++ R.toArray).toList.length = 126 := by
    simp
  simp only [decode, Call.point, hl, Nat.reduceEqDiff, ↓reduceIte]
  apply run_eq
  simp only [Array.toList_append, List.append_assoc, parseH, node_bind, lit_bind, address_bind,
    pure_apply]

theorem decode_T (S : Node) (A : Address) (X : Array Node) :
    decode (Call.T S A X).point = some (.T S A X) := by
  have hP : (S.toArray ++ zeros 108 ++ A.encode ++ concatNodes X).toList
      ≠ parameterBlock.toList := by
    intro h
    have := congrArg List.length h
    simp at this
    omega
  simp only [decode, Call.point, messagePersonalization_ne.symm, digestPersonalization_ne.symm,
    hP, ↓reduceIte]
  apply run_eq
  simp only [Array.toList_append, List.append_assoc, parseT, node_bind, lit_bind, address_bind,
    nodes_bind, pure_apply]

theorem decode_paramHash : decode Call.paramHash.point = some .paramHash := by
  simp only [decode, Call.point, messagePersonalization_ne.symm, digestPersonalization_ne.symm,
    ↓reduceIte]

theorem decode_I (R : Node) (pk : PublicKey) (M' : Bytes) :
    decode (Call.I R pk M').point = some (.I R pk M') := by
  simp only [decode, Call.point, ↓reduceIte]
  apply run_eq
  simp only [PublicKey.encode, Array.toList_append, List.append_assoc, parseI, node_bind,
    rest_bind, pure_apply, List.append_nil, Array.toArray_toList]

theorem decode_D (R S : Node) (digestI : Vector UInt8 64) :
    decode (Call.D R S digestI).point = some (.D R S digestI) := by
  simp only [decode, Call.point, digestPersonalization_ne_message, ↓reduceIte]
  apply run_eq
  simp only [Array.toList_append, List.append_assoc, parseD, node_bind, vec_bind, pure_apply]

theorem decode_seed (K : MasterKey) (mode : Mode) (role : UInt8) (hashP : Vector UInt8 64) :
    decode (Call.seed K mode role hashP).point = some (.seed K mode role hashP) := by
  simp only [decode, Call.point, ↓reduceIte]
  apply run_eq
  simp only [Array.toList_append, parseSeed, List.cons_append, List.nil_append]
  rw [byteWith_bind _ _ (modeOfByte_byte mode)]
  simp only [byte_bind, vec_bind, pure_apply]

theorem decode_randomizer (prf S : Node) (M' : Bytes) (c : UInt32) :
    decode (Call.randomizer prf S M' c).point = some (.randomizer prf S M' c) := by
  simp only [decode, Call.point, ↓reduceIte]
  apply run_eq
  simp only [Array.toList_append, List.append_assoc, parseRandomizer, node_bind]
  rw [initial_bind _ _ _ (by simp)]
  simp only [word32_bind, pure_apply, Array.toArray_toList]

theorem decode_sibling (prf S : Node) (A : Address) :
    decode (Call.sibling prf S A).point = some (.sibling prf S A) := by
  simp only [decode, Call.point, siblingPersonalization_ne_randomizer, ↓reduceIte]
  apply run_eq
  simp only [Array.toList_append, List.append_assoc, parseSibling, node_bind, address_bind,
    pure_apply]

/-- **Round trip** (ENC2, R1): `decode` reads every call back from its point. -/
theorem decode_point (c : Call) : decode c.point = some c := by
  cases c with
  | F S A X => exact decode_F S A X
  | G S A V c => exact decode_G S A V c
  | H S A L R => exact decode_H S A L R
  | T S A X => exact decode_T S A X
  | I R pk M' => exact decode_I R pk M'
  | D R S digestI => exact decode_D R S digestI
  | paramHash => exact decode_paramHash
  | seed K mode role hashP => exact decode_seed K mode role hashP
  | randomizer prf S M' c => exact decode_randomizer prf S M' c
  | sibling prf S A => exact decode_sibling prf S A

/-! ## Injectivity (ENC2, R1) -/

/-- **ENC2, R1**: distinct calls evaluate distinct points. `Call.point` is injective on all
calls, of every key and every public seed. -/
theorem point_injective : Function.Injective Call.point := by
  intro c c' h
  have h1 := decode_point c
  rw [h, decode_point c'] at h1
  exact (Option.some.inj h1).symm

/-- The calls of the key with public seed `S`: every call that has a public seed has `S`, and the
public key of I has seed `S`. -/
def OfSeed (S : Node) : Call → Prop
  | .F S' _ _ => S' = S
  | .G S' _ _ _ => S' = S
  | .H S' _ _ _ => S' = S
  | .T S' _ _ => S' = S
  | .I _ pk _ => pk.S = S
  | .D _ S' _ => S' = S
  | .paramHash => True
  | .seed .. => True
  | .randomizer _ S' _ _ => S' = S
  | .sibling _ S' _ => S' = S

/-- The all-zero node. -/
def zeroNode : Node := Vector.replicate 20 0

/-! ## Roles and tweaks (ENC2, ENC4) -/

/-- The ten roles of the table of spec section 3. -/
inductive Role where
  | F
  | G
  | H
  | T
  | I
  | D
  | paramHash
  | seed
  | randomizer
  | sibling
  deriving DecidableEq, Repr

/-- The role of a call. -/
def role : Call → Role
  | .F .. => .F
  | .G .. => .G
  | .H .. => .H
  | .T .. => .T
  | .I .. => .I
  | .D .. => .D
  | .paramHash => .paramHash
  | .seed .. => .seed
  | .randomizer .. => .randomizer
  | .sibling .. => .sibling

/-- The address of a call, for the five calls that take one. -/
def address : Call → Option Address
  | .F _ A _ => some A
  | .G _ A _ _ => some A
  | .H _ A _ _ => some A
  | .T _ A _ => some A
  | .sibling _ _ A => some A
  | _ => none

/-- The tweak of a call (ENC4): its role and its address, for the five calls that take an
address. -/
def tweak (c : Call) : Option (Role × Address) := (address c).map (role c, ·)

/-- ENC2: calls with one point have one role, one address and one payload. -/
theorem eq_of_point_eq {c c' : Call} (h : c.point = c'.point) :
    role c = role c' ∧ address c = address c' ∧ c = c' := by
  obtain rfl := point_injective h
  exact ⟨rfl, rfl, rfl⟩

/-- ENC2: calls of different roles have different points. -/
theorem point_ne_of_role_ne {c c' : Call} (h : role c ≠ role c') : c.point ≠ c'.point :=
  fun hp => h (eq_of_point_eq hp).1

/-- ENC4: calls with one point have one tweak. -/
theorem tweak_eq_of_point_eq {c c' : Call} (h : c.point = c'.point) : tweak c = tweak c' := by
  obtain rfl := point_injective h
  rfl

/-! ## The primitive of a digit-hash point (R1) -/

section Returns

variable {α β : Type}

/-- Every value that the reader `p` returns satisfies `Q`. -/
def Returns (Q : α → Prop) (p : Reader α) : Prop := ∀ l a r, p l = some (a, r) → Q a

theorem returns_pure {Q : α → Prop} {a : α} (h : Q a) : Returns Q (pure a : Reader α) := by
  intro l b r hb
  rw [Reader.pure_apply] at hb
  obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj hb)
  exact h

theorem returns_bind {Q : β → Prop} {p : Reader α} {f : α → Reader β}
    (h : ∀ a, Returns Q (f a)) : Returns Q (p >>= f) := by
  intro l b r hb
  cases hp : p l with
  | none =>
    rw [Reader.bind_none hp] at hb
    cases hb
  | some ar =>
    obtain ⟨a, r'⟩ := ar
    rw [Reader.bind_apply hp] at hb
    exact h a _ _ _ hb

theorem Returns.run {Q : α → Prop} {p : Reader α} (h : Returns Q p) {l : List UInt8} {a : α}
    (hr : Reader.run p l = some a) : Q a := by
  unfold Reader.run at hr
  split at hr
  · rename_i a' hp
    obtain rfl := Option.some.inj hr
    exact h _ _ _ hp
  · cases hr

/-- The decoder returns a digit-hash call only at a point of BLAKE2s with the personalization
`[WOT]`. -/
theorem role_ne_G_of_decode {p : Point} (hp : ∀ i, p ≠ .blake2s digitPersonalization i)
    {c : Call} (h : decode p = some c) : role c ≠ .G := by
  cases p with
  | blake2s person i =>
    simp only [decode] at h
    split at h
    · split at h
      · refine Returns.run (Q := fun c => role c ≠ .G) ?_ h
        unfold parseF
        repeat (first | exact returns_pure (by simp [role]) | refine returns_bind fun _ => ?_)
      · split at h
        · refine Returns.run (Q := fun c => role c ≠ .G) ?_ h
          unfold parseH
          repeat (first | exact returns_pure (by simp [role]) | refine returns_bind fun _ => ?_)
        · cases h
    · split at h
      · rename_i hperson
        exact absurd (hperson ▸ rfl) (hp i)
      · cases h
  | blake2b person i =>
    simp only [decode] at h
    split at h
    · refine Returns.run (Q := fun c => role c ≠ .G) ?_ h
      unfold parseI
      repeat (first | exact returns_pure (by simp [role]) | refine returns_bind fun _ => ?_)
    · split at h
      · refine Returns.run (Q := fun c => role c ≠ .G) ?_ h
        unfold parseD
        repeat (first | exact returns_pure (by simp [role]) | refine returns_bind fun _ => ?_)
      · split at h
        · split at h
          · obtain rfl := Option.some.inj h
            simp [role]
          · refine Returns.run (Q := fun c => role c ≠ .G) ?_ h
            unfold parseT
            repeat (first | exact returns_pure (by simp [role]) | refine returns_bind fun _ => ?_)
        · cases h
  | blake2bKey40 K person i =>
    simp only [decode] at h
    split at h
    · refine Returns.run (Q := fun c => role c ≠ .G) ?_ h
      unfold parseSeed
      repeat (first | exact returns_pure (by simp [role]) | refine returns_bind fun _ => ?_)
    · cases h
  | blake2bKey20 prf person i =>
    simp only [decode] at h
    split at h
    · refine Returns.run (Q := fun c => role c ≠ .G) ?_ h
      unfold parseRandomizer
      repeat (first | exact returns_pure (by simp [role]) | refine returns_bind fun _ => ?_)
    · split at h
      · refine Returns.run (Q := fun c => role c ≠ .G) ?_ h
        unfold parseSibling
        repeat (first | exact returns_pure (by simp [role]) | refine returns_bind fun _ => ?_)
      · cases h

/-- **A point that decodes to a digit-hash call is a point of BLAKE2s with the personalization
`[WOT]`** (R1). -/
theorem blake2s_of_decode_G {p : Point} {S : Node} {A : Address} {V : Node} {c : UInt32}
    (h : decode p = some (.G S A V c)) : ∃ i, p = .blake2s digitPersonalization i := by
  by_contra hp
  exact role_ne_G_of_decode (fun i hi => hp ⟨i, hi⟩) h rfl

end Returns

/-! ## The encodings are injective (ENC1) -/

/-- ENC1: `be32` is injective. -/
theorem be32_injective : Function.Injective be32 := by
  intro x y h
  have h1 := word32_apply x []
  rw [h, word32_apply] at h1
  exact (Prod.mk.inj (Option.some.inj h1)).1.symm

/-- ENC1: `be64` is injective. -/
theorem be64_injective : Function.Injective be64 := by
  intro x y h
  have h1 := word64_apply x []
  rw [h, word64_apply] at h1
  exact (Prod.mk.inj (Option.some.inj h1)).1.symm

/-- ENC1: the type number is injective. -/
theorem addrType_byte_injective : Function.Injective AddrType.byte := by
  intro x y h
  have h1 := addrTypeOfByte_byte x
  rw [h, addrTypeOfByte_byte] at h1
  exact (Option.some.inj h1).symm

/-- **ENC1**: the 22-byte address encoding is injective. -/
theorem address_encode_injective : Function.Injective Address.encode := by
  intro A B h
  have h1 := Reader.address_apply A []
  rw [h, Reader.address_apply] at h1
  exact (Prod.mk.inj (Option.some.inj h1)).1.symm

/-! ## Block facts (ENC3) -/

/-- The input bytes of a point. -/
def input : Point → Bytes
  | .blake2s _ input => input
  | .blake2b _ input => input
  | .blake2bKey40 _ _ input => input
  | .blake2bKey20 _ _ input => input

/-- ENC3: an F input is 106 bytes. -/
theorem F_size (S : Node) (A : Address) (X : Node) : (input (Call.F S A X).point).size = 106 := by
  simp [input, Call.point]

/-- ENC3: a G input is 66 bytes. -/
theorem G_size (S : Node) (A : Address) (V : Node) (c : UInt32) :
    (input (Call.G S A V c).point).size = 66 := by
  simp [input, Call.point]

/-- ENC3: an H input is 126 bytes. -/
theorem H_size (S : Node) (A : Address) (L R : Node) :
    (input (Call.H S A L R).point).size = 126 := by
  simp [input, Call.point]

/-- ENC3: a T input of `k` nodes is `150 + 20·k` bytes. -/
theorem T_size (S : Node) (A : Address) (X : Array Node) :
    (input (Call.T S A X).point).size = 150 + 20 * X.size := by
  simp [input, Call.point]
  omega

/-- ENC3: a T input of 18 FORS roots is 510 bytes. -/
theorem T_size_fors (S : Node) (A : Address) (X : Array Node) (hX : X.size = 18) :
    (input (Call.T S A X).point).size = 510 := by
  rw [T_size, hX]

/-- ENC3: a T input of 53 chain ends is 1,210 bytes. -/
theorem T_size_ots (S : Node) (A : Address) (X : Array Node) (hX : X.size = 53) :
    (input (Call.T S A X).point).size = 1210 := by
  rw [T_size, hX]

/-- ENC3: an I input is `60 + |M'|` bytes, for the message with its context `M'`. -/
theorem I_size (R : Node) (pk : PublicKey) (M' : Bytes) :
    (input (Call.I R pk M').point).size = 60 + M'.size := by
  simp [input, Call.point, PublicKey.encode]
  omega

/-- ENC3: a D input is 104 bytes, less than one BLAKE2b block. -/
theorem D_size (R S : Node) (digestI : Vector UInt8 64) :
    (input (Call.D R S digestI).point).size = 104 := by
  simp [input, Call.point]

/-- ENC3: the parameter hash input P is 171 bytes. -/
theorem paramHash_size : (input Call.paramHash.point).size = 171 := by
  simp [input, Call.point]

/-- ENC3: a seed derivation input is 66 bytes. -/
theorem seed_size (K : MasterKey) (mode : Mode) (role : UInt8)
    (hashP : Vector UInt8 64) : (input (Call.seed K mode role hashP).point).size = 66 := by
  simp [input, Call.point]

/-- ENC3: a randomizer input is `24 + |M'|` bytes, for the message with its context `M'`. -/
theorem randomizer_size (prf S : Node) (M' : Bytes) (c : UInt32) :
    (input (Call.randomizer prf S M' c).point).size = 24 + M'.size := by
  simp [input, Call.point]
  omega

/-- ENC3: a derived sibling input is 42 bytes. -/
theorem sibling_size (prf S : Node) (A : Address) :
    (input (Call.sibling prf S A).point).size = 42 := by
  simp [input, Call.point]

/-- The padded public seed `S || 44 zero bytes` is one 64-byte BLAKE2s block. -/
theorem paddedSeed_size (S : Node) : (S.toArray ++ zeros 44).size = 64 := by
  simp

/-- ENC3: an F input is the padded public seed, one full BLAKE2s block, followed by the 42 bytes
of the address and the node. -/
theorem F_firstBlock (S : Node) (A : Address) (X : Node) :
    input (Call.F S A X).point = (S.toArray ++ zeros 44) ++ (A.encode ++ X.toArray) ∧
      (A.encode ++ X.toArray).size = 42 := by
  simp [input, Call.point, Array.append_assoc]

/-- ENC3: an H input is the padded public seed, one full BLAKE2s block, followed by the 62 bytes
of the address and the two nodes. -/
theorem H_firstBlock (S : Node) (A : Address) (L R : Node) :
    input (Call.H S A L R).point = (S.toArray ++ zeros 44) ++ (A.encode ++ L.toArray ++ R.toArray) ∧
      (A.encode ++ L.toArray ++ R.toArray).size = 62 := by
  simp [input, Call.point, Array.append_assoc]

/-- ENC3: a T input begins with `S || 108 zero bytes`, one full 128-byte BLAKE2b block, followed
by the address and the nodes. -/
theorem T_firstBlock (S : Node) (A : Address) (X : Array Node) :
    input (Call.T S A X).point = (S.toArray ++ zeros 108) ++ (A.encode ++ concatNodes X) ∧
      (S.toArray ++ zeros 108).size = 128 := by
  simp [input, Call.point, Array.append_assoc]

end BonsaiProof.Scheme.Encodings
