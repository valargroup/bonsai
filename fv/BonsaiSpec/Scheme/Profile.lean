import BonsaiSpec.Scheme.Sign
import BonsaiSpec.Scheme.Verify

/-!
# Byte-oriented profiles

The address space, FORS tree height, labels, message framing, counter search and Merkle algorithms
are shared with the standard specification. A profile supplies the varying fields of P.
Layers run bottom first. The input index of the next layer is the tree number of this one.
The records below keep the node width in the types and use the same offsets on both paths.
-/

namespace BonsaiSpec.Scheme

/-- A hypertree layer. Heights count edges from a leaf to the root. -/
structure Layer where
  /-- Address level, numbered from zero at the layer above FORS. -/
  level : Fin numLayers
  /-- Height in custody mode and number of position bits consumed in either mode. -/
  fullHeight : Nat
  /-- Height of the live subtree in regular mode. The remaining siblings are derived. -/
  regularHeight : Nat

def Layer.atIndex (l : Layer) (j : UInt32) : Position :=
  ⟨l.level, j >>> l.fullHeight.toUInt32, j % (1 <<< l.fullHeight.toUInt32)⟩

def Layer.built (l : Layer) (mode : Mode) : Nat :=
  if mode == .regular then l.regularHeight else l.fullHeight

/-- Parameters shared by signing, verification and the encoded parameter block.
The last layer produces the public root. Each lower layer consumes the low bits
of the current position and passes its tree number to the layer above it.
Key mode selects how much of each tree is built without changing the wire format. -/
structure Profile where
  /-- Node width in bytes, also the length of the public seed. -/
  n : Nat
  /-- Truncating the 32-byte hash output to a node is well-defined. -/
  fits : n ≤ 32 := by decide
  /-- Number of height-`forsHeight` trees opened by a signature. -/
  forsTreeCount : Nat
  /-- Last layer, whose root is computed during key generation. -/
  top : Layer
  /-- All layers below `top`, in signing order starting immediately above FORS. -/
  lowerLayers : List Layer
  /-- Number of digest bits immediately after the position that must be zero. -/
  grindBits : Nat
  /-- Bits per WOTS digit. Each chain has at most `2 ^ wotsDigitBits - 1` steps. -/
  wotsDigitBits : Nat
  /-- Number of WOTS chains, one per digit of the accepted hash. -/
  wotsChains : Nat
  /-- Required sum of the WOTS digits, equal to Hamming weight for binary digits. -/
  wotsDigitSum : Nat
  /-- Number of leading zero bits required before the first WOTS digit. -/
  wotsLeadingZeroBits : Nat

namespace Profile

/-- The parameters of the typed standard scheme. -/
def standard : Profile where
  n := nodeBytes
  forsTreeCount := forsTrees
  top := ⟨2, height 2, liveHeight 2⟩
  lowerLayers := [⟨0, height 0, liveHeight 0⟩, ⟨1, height 1, liveHeight 1⟩]
  grindBits := Scheme.grindBits
  wotsDigitBits := digitBits
  wotsChains := chains
  wotsDigitSum := digitSum
  wotsLeadingZeroBits := leadingZeroBits

/-- Bonsai Lite as specified in `docs/lite.md`. -/
def lite : Profile where
  n := 18
  forsTreeCount := 17
  top := ⟨1, 12, 10⟩
  lowerLayers := [⟨0, 9, 7⟩]
  grindBits := 5
  wotsDigitBits := 1
  wotsChains := 144
  wotsDigitSum := 91
  wotsLeadingZeroBits := 0

variable (p : Profile)

abbrev Value := Vector UInt8 p.n
abbrev Secret := Vector UInt8 (2 * p.n)

def layers := p.lowerLayers ++ [p.top]
def bottom := p.lowerLayers.headD p.top
def positionBits := (p.layers.map Layer.fullHeight).sum
def liveBits := (p.layers.map Layer.regularHeight).sum
def openingBytes := (1 + forsHeight) * p.n
def otsSize := counterBytes + p.wotsChains * p.n
def forsEnd := p.n + p.forsTreeCount * p.openingBytes
def signatureSize := p.forsEnd + p.layers.length * p.otsSize + p.positionBits * p.n

def block : Bytes :=
  let fields := [p.n, p.forsTreeCount, forsHeight, p.grindBits, p.layers.length] ++
    p.layers.flatMap (fun l => [l.fullHeight, l.regularHeight]) ++
    [p.wotsDigitBits, p.wotsChains, p.wotsDigitSum, p.wotsLeadingZeroBits, counterBytes]
  fields.toArray.flatMap paramInt
    ++ paramBytes messagePersonalization.toArray ++ paramBytes digestPersonalization.toArray
    ++ paramBytes randomizerPersonalization.toArray ++ paramBytes digitPersonalization.toArray
    ++ paramBytes siblingPersonalization.toArray ++ paramBytes parentHashName

def forsIndices (D : Digest512) : Vector Nat p.forsTreeCount :=
  Vector.ofFn fun t => bits D.toArray (forsHeight * t) forsHeight

def index (D : Digest512) : UInt32 :=
  (bits D.toArray (p.forsTreeCount * forsHeight) p.positionBits).toUInt32

def grindOK (D : Digest512) : Bool :=
  bits D.toArray (p.forsTreeCount * forsHeight + p.positionBits) p.grindBits == 0

def inSlice (mode : Mode) : List Layer → UInt32 → Bool
  | [], _ => true
  | l :: rest, j =>
    let a := l.atIndex j
    decide (a.leaf.toNat < 2 ^ l.built mode) && inSlice mode rest a.tree

def accepts (mode : Mode) (D : Digest512) : Bool :=
  p.grindOK D && inSlice mode p.layers (p.index D)

def wotsDigitAt (G : p.Value) (i : Nat) := bits G.toArray (p.wotsLeadingZeroBits + p.wotsDigitBits * i) p.wotsDigitBits

def validWotsDigits (G : p.Value) : Bool :=
  bits G.toArray 0 p.wotsLeadingZeroBits == 0 &&
    (Vector.ofFn fun i : Fin p.wotsChains => p.wotsDigitAt G i).sum == p.wotsDigitSum

def read (b : Bytes) (off : Nat) : p.Value := Vector.ofFn fun i => b.getD (off + i) 0

def pack {k : Nat} (v : Vector p.Value k) : Bytes := v.toArray.flatMap (·.toArray)

/-- Both functions return the full digest. Arguments are personalization and message for s,
and key (empty for unkeyed), personalization and message for b. -/
structure Hash (m : Type → Type) where
  s : Bytes → Bytes → m (Vector UInt8 32)
  b : Bytes → Bytes → Bytes → m Digest512

structure Key where
  mode : Mode
  S : p.Value
  seed : p.Value
  prf : p.Value
  root : p.Value

def Key.public {p : Profile} (k : p.Key) : Bytes := k.S.toArray ++ k.root.toArray

variable {m : Type → Type} [Monad m] (H : Hash m)

def short (person msg : Bytes) : m p.Value := do
  let y ← H.s person msg
  return Vector.ofFn fun i : Fin p.n => y[i.val]'(Nat.lt_of_lt_of_le i.isLt p.fits)

def long (key person msg : Bytes) : m p.Value := do
  let y ← H.b key person msg
  return Vector.ofFn fun i : Fin p.n => y[i.val]'(Nat.lt_of_lt_of_le i.isLt
    (Nat.le_trans p.fits (by decide)))

def F (S : p.Value) (a : Address) (X : p.Value) :=
  p.short H #[] (S.toArray ++ zeros (64 - p.n) ++ a.encode ++ X.toArray)

def parent (S : p.Value) (addr : Nat → Nat → Address) (h i : Nat) (L R : p.Value) :=
  p.short H #[] (S.toArray ++ zeros (64 - p.n) ++ (addr h i).encode ++ L.toArray ++ R.toArray)

def T (S : p.Value) (a : Address) {k : Nat} (v : Vector p.Value k) :=
  p.long H #[] #[] (S.toArray ++ zeros (128 - p.n) ++ a.encode ++ p.pack v)

def G (S : p.Value) (a : Position) (V : p.Value) (c : UInt32) :=
  p.short H digitPersonalization.toArray (S.toArray ++ a.digitHash.encode ++ V.toArray ++ be32 c)

def digest (R S : p.Value) (pk msg : Bytes) : m Digest512 := do
  let I ← H.b #[] messagePersonalization.toArray (R.toArray ++ pk ++ msg)
  H.b #[] digestPersonalization.toArray (R.toArray ++ S.toArray ++ I.toArray)

def chainAt (S : p.Value) (a : Position) (i : Nat) (x : p.Value) (start stop : Nat) :=
  (List.range' start (stop - start)).foldlM (fun v j => p.F H S (a.chainStep i j) v) x

def steps := 2 ^ p.wotsDigitBits - 1

def chainValues (S seed : p.Value) (a : Position) (stop : Nat → Nat) :=
  Vector.ofFnM fun i : Fin p.wotsChains => do
    let x ← p.F H S (a.otsSecret i) seed
    p.chainAt H S a i x 0 (stop i)

def tree (S seed prf : p.Value) (mode : Mode) (l : Layer) (a : Position) :=
  prunedSubtree
    (fun i => do
      let b := { a with leaf := i.toUInt32 }
      p.T H S b.otsPublicKey (← p.chainValues H S seed b (fun _ => p.steps)))
    (p.parent H S a.treeNode)
    (fun h => p.long H prf.toArray siblingPersonalization.toArray
      (S.toArray ++ (a.treeNode h 1).encode))
    (l.built mode) a.leaf.toNat l.fullHeight

def keyGen (mode : Mode) (K : p.Secret) (S : p.Value) : m p.Key := do
  let P ← H.b #[] #[] p.block
  let derive := fun role => p.long H K.toArray #[] (#[mode.byte, role] ++ P.toArray)
  let seed ← derive 0
  let prf ← derive 1
  let (root, _) ← p.tree H S seed prf mode p.top (p.top.atIndex 0)
  return ⟨mode, S, seed, prf, root⟩

def randomizer (k : p.Key) (msg : Bytes) (c : UInt32) : m (Option (p.Value × Digest512)) := do
  let R ← p.long H k.prf.toArray randomizerPersonalization.toArray
    (k.S.toArray ++ msg ++ be32 c)
  let D ← p.digest H R k.S k.public msg
  return if p.accepts k.mode D then some (R, D) else none

/-- Build a signature at the first accepted randomizer and digest.
The remaining counter searches concern WOTS digits only. -/
def signAt (k : p.Key) (R : p.Value) (D : Digest512) : m (Except SignError Bytes) := do
  let indices := p.forsIndices D
  let mut j := p.index D
  let a := p.bottom.atIndex j
  let secret := fun x => p.F H k.S (a.forsSecret x) k.seed
  let proofs ← Vector.ofFnM fun t : Fin p.forsTreeCount => do
    let (root, path) ← subtree (fun x => do p.F H k.S (a.forsNode 0 x) (← secret x))
      (p.parent H k.S a.forsNode) indices[t] forsHeight t
    let x ← secret (2 ^ forsHeight * t + indices[t])
    pure (root, x.toArray ++ p.pack path)
  let mut sig := R.toArray ++ proofs.toArray.flatMap (·.2)
  let mut V ← p.T H k.S a.forsRoots (proofs.map (·.1))
  for l in p.layers do
    let b := l.atIndex j
    let some (c, g) ← smallestCounter (fun c => do
      let g ← p.G H k.S b V c
      return if p.validWotsDigits g then some g else none) | return .error .counterExhausted
    let values ← p.chainValues H k.S k.seed b (p.wotsDigitAt g)
    let (root, path) ← p.tree H k.S k.seed k.prf k.mode l b
    sig := sig ++ be32 c ++ p.pack values ++ p.pack path
    j := b.tree
    V := root
  return .ok sig

def sign (k : p.Key) (ctx M : Bytes) : m (Except SignError Bytes) := do
  let some msg := messageWithContext ctx M | return .error .contextTooLong
  let some (_, R, D) ← smallestCounter (p.randomizer H k msg) | return .error .counterExhausted
  p.signAt H k R D

def pathAt (sig : Bytes) (off h : Nat) :=
  (List.range h).map fun i => p.read sig (off + p.n * i)

def verify (pk ctx M sig : Bytes) : m Bool := do
  if pk.size != 2 * p.n || sig.size != p.signatureSize then return false
  let some msg := messageWithContext ctx M | return false
  let S := p.read pk 0
  let D ← p.digest H (p.read sig 0) S pk msg
  if !p.grindOK D then return false
  let mut j := p.index D
  let a := p.bottom.atIndex j
  let indices := p.forsIndices D
  let roots ← Vector.ofFnM fun t : Fin p.forsTreeCount => do
    let off := p.n + p.openingBytes * t
    let x := 2 ^ forsHeight * t + indices[t]
    let leaf ← p.F H S (a.forsNode 0 x) (p.read sig off)
    rootFromPath (p.parent H S a.forsNode) 0 x leaf (p.pathAt sig (off + p.n) forsHeight)
  let mut V ← p.T H S a.forsRoots roots
  let mut off := p.forsEnd
  for l in p.layers do
    let b := l.atIndex j
    let g ← p.G H S b V (be32At sig off)
    if !p.validWotsDigits g then return false
    let ends ← Vector.ofFnM fun i : Fin p.wotsChains =>
      p.chainAt H S b i (p.read sig (off + counterBytes + p.n * i)) (p.wotsDigitAt g i) p.steps
    let leaf ← p.T H S b.otsPublicKey ends
    V ← rootFromPath (p.parent H S b.treeNode) 0 b.leaf.toNat leaf
      (p.pathAt sig (off + p.otsSize) l.fullHeight)
    off := off + p.otsSize + p.n * l.fullHeight
    j := b.tree
  return V == p.read pk p.n

end Profile
end BonsaiSpec.Scheme
