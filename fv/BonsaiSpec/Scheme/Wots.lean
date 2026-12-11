import BonsaiSpec.Scheme.Counter
import BonsaiSpec.Scheme.Keys

/-!
# One-time signature (WOTS+C)

The one-time signature of a node: the digit hash and its digits, the chains, the one-time key
with its public key, the signature with its counter, and the public key recovered from a
signature.

Source: spec section 3 ("Digits"), spec section 4 (items 1 and 2), spec section 5 (step 3 and "One
counter per one-time key"), spec section 6 (step 4).

Every leaf of the hypertree is the public key of a one-time key, and in a signature the key at
the selected leaf of each layer signs one node: at layer 0 the FORS public key, above it the root
of the tree below (spec section 1.3). A one-time key has 53 chains of 7 steps of F. Its public
key is T over the 53 chain ends.

**WOTS+C.** WOTS+ signs the base-w digits of a node and adds checksum chains, so that a forger
who advances a revealed chain value, which raises its digit, must lower a checksum digit, which
needs a preimage. WOTS+C drops the checksum chains. The signer hashes the node with a 4-byte
counter into the digit hash G and searches for a counter for which G qualifies: the leading bit of
G is zero and its 53 three-bit digits sum to 232. Every qualifying digit set has the same sum, so
raising one digit forces another down, which needs a preimage of F. A signature is the counter
and each chain value at the step of its digit: 4 + 53 · 20 = 1,064 bytes. The verifier
recomputes G, checks both conditions and advances each chain from its digit to step 7, which is
53 · 7 − 232 = 139 steps of F for every valid signature.

**One digit set per key.** The signer takes the smallest qualifying counter, about 4,141 trials
on average. Each one-time key always signs the same node (OTS1, `signedNode` in `Sign.lean`), so
it releases one digit set however many signatures pass through it (OTS2,
`BonsaiProof/Scheme/OneTimeUse.lean`). The verifier accepts any qualifying counter and cannot check
the rule (`Counter.lean`).

The digit hash has the address of type 0 with words (leaf, 0, 0), the address of step 0 of chain
0. Its personalization `[WOT]` and its input length set it apart from that call of F
(`Address.lean`). Its input is the 66 bytes S || A || V || c, without the block of the public
seed that F, H and T start with.

- **Digits and chains.** `digitHash`, `digits` and `qualifies` are the digit hash G and the two
  conditions on it. `chain` advances a chain value, and `otsPublicKey` hashes the 53 chain ends.
  Key generation, signing and verification all use them.
- **The key.** `otsSecret` and `otsChainValue` are the values of a chain, from SK.seed.
  `otsLeaf` is the public key of a one-time key, a leaf of the hypertree.
- **Signing.** `otsCounter` is the smallest-counter search of one one-time key (OTS2), with
  `smallestCounter` of `Counter.lean`, and `otsSign` is the one-time signature. `otsAttempt` is
  the test of one counter.
- **Verification.** `otsPublicKeyFromSig` recovers the public key from a counter and 53 chain
  values. It evaluates G and tests `qualifies` itself rather than calling `otsAttempt`, so that
  the verifier's text shows the digit hash and the test as spec section 6 does.

The trees over these leaves are in `Xmss.lean`, and the bytes of a one-time signature in
`Signature.lean`.
-/

namespace BonsaiSpec.Scheme

variable {m : Type → Type} [Monad m]

/-! ## Digits (spec section 3) -/

/-- The digit hash G of the node `V` and the counter `c`, for the one-time key at `p`. Its address
has type 0 and words (leaf, 0, 0). -/
def digitHash (H : Hashes m) (S : Node) (p : Position) (V : Node) (c : UInt32) : m Node :=
  H.G S p.digitHash V c

/-- Whether the most significant bit of G is zero. -/
def isLeadingBitZero (G : Node) : Bool := bits G.toArray 0 leadingZeroBits == 0

/-- Digit `i` of G: bits `[1 + 3i, 4 + 3i)`, most significant first. -/
def digit (G : Node) (i : Nat) : Nat := bits G.toArray (leadingZeroBits + digitBits * i) digitBits

/-- The 53 digits of G: bits [1, 160) in order, three bits each. -/
def digits (G : Node) : Vector Nat chains := Vector.ofFn fun i => digit G i

/-- The two conditions on a digit hash: the leading bit is zero and the digits sum to 232. -/
def qualifies (G : Node) : Bool := isLeadingBitZero G && (digits G).sum == digitSum

/-! ## Chains and the one-time public key (spec section 4, item 2) -/

/-- The value at step `stop` of chain `index` of the one-time key at `p`, from the value `X` at
step `start`. Step `s` applies F with type 0 and words (leaf, index, s). For `stop ≤ start` the
result is `X`.

A toy one-time key with 4 chains of 3 steps (Bonsai has 53 chains of 7 steps):

```
            step 0           step 1           step 2           step 3
chain 0     secret ---F---> value ---F---> value ---F---> end
                 (leaf,0,0)      (leaf,0,1)      (leaf,0,2)
chain 1     secret ---F---> value ---F---> value ---F---> end
chain 2     secret ---F--->   X   ---F---> value ---F---> result
                              (leaf,2,1)      (leaf,2,2)
chain 3     secret ---F---> value ---F---> value ---F---> end
```

- `index` is the row: the chain, 0 to 3 here.
- Each chain has one value at each step. The value at step 0 is the secret of the chain, and the
  value at the last step, 3 here and `chainSteps` in Bonsai, is the chain end.
- An arrow is one application of F. The arrow that leaves step `s` has the address words
  (leaf, index, s), so every arrow of the key has its own address.
- `X` is the value at step `start` and the result is the value at step `stop`. The marked call is
  `chain H S p 2 X 1 3`: it applies F at (leaf, 2, 1) and then at (leaf, 2, 2).

Key generation runs every chain from step 0 to the last step. A signature reveals the value at
the step given by a digit, and the verifier runs the chain from that step to the last step. -/
def chain (H : Hashes m) (S : Node) (p : Position) (index : Nat) (X : Node) (start stop : Nat) :
    m Node :=
  (List.range' start (stop - start)).foldlM (fun value s => H.F S (p.chainStep index s) value) X

/-- The public key of the one-time key at `p`, from its 53 chain ends in order: T at type 1. It is
a leaf of the hypertree.

In the toy key with 4 chains of 3 steps:

```
chain 0     secret --F--> value --F--> value --F--> end 0 --+
chain 1     secret --F--> value --F--> value --F--> end 1 --+
chain 2     secret --F--> value --F--> value --F--> end 2 --+--T--> public key
chain 3     secret --F--> value --F--> value --F--> end 3 --+
```

`ends[i]` is the end of chain `i`. One call of T, at the address of type 1 with words
(leaf, 0, 0), hashes the ends in the order of their chains. -/
def otsPublicKey (H : Hashes m) (S : Node) (p : Position) (ends : Vector Node chains) : m Node :=
  H.T S p.otsPublicKey ends.toArray

/-! ## The one-time key (spec section 4, items 1 and 2) -/

/-- The secret of chain `index` of the one-time key at `p`: F(A, SK.seed) with A of type 5. -/
def otsSecret (H : Hashes m) (k : Seeds) (p : Position) (index : Nat) : m Node :=
  H.F k.S (p.otsSecret index) k.skSeed

/-- The value at step `step` of chain `index` of the one-time key at `p`: its secret advanced
through steps 0 to `step − 1`. -/
def otsChainValue (H : Hashes m) (k : Seeds) (p : Position) (index step : Nat) : m Node := do
  chain H k.S p index (← otsSecret H k p index) 0 step

/-- The public key of the one-time key at `p`, a leaf of the hypertree: each of the 53 secrets
advanced through seven chain steps, and the chain ends hashed in order with T at type 1. -/
def otsLeaf (H : Hashes m) (k : Seeds) (p : Position) : m Node := do
  let ends ← Vector.ofFnM fun i : Fin chains => otsChainValue H k p i chainSteps
  otsPublicKey H k.S p ends

/-! ## Signing (spec section 5, step 3) -/

/-- The digits that the counter `c` gives for the node `V` under the one-time key at `p`, if the
digit hash has a zero leading bit and digit sum 232. -/
def otsAttempt (H : Hashes m) (S : Node) (p : Position) (V : Node) (c : UInt32) :
    m (Option (Vector Nat chains)) := do
  let G ← digitHash H S p V c
  return if qualifies G then some (digits G) else none

/-- The smallest qualifying counter of the one-time key at `p` for the node `V`, with its
digits (spec section 5, "One counter per one-time key"). -/
def otsCounter (H : Hashes m) (S : Node) (p : Position) (V : Node) :
    m (Option (UInt32 × Vector Nat chains)) :=
  smallestCounter (otsAttempt H S p V)

/-- The one-time signature of the node `V` under the key at `p`: the smallest qualifying counter,
and each chain secret advanced by its digit. -/
def otsSign (H : Hashes m) (k : Seeds) (p : Position) (V : Node) :
    m (Option (UInt32 × Vector Node chains)) := do
  let some (counter, digits) ← otsCounter H k.S p V | return none
  let values ← Vector.ofFnM fun i : Fin chains => otsChainValue H k p i digits[i]
  return some (counter, values)

/-! ## Verification (spec section 6, step 4) -/

/-- The public key of the one-time key at `p` recovered from a counter and 53 chain values that
sign the node `V`, or `none` unless the leading bit of G is zero and the digits sum to 232. Each
chain value advances from its digit through step 7. -/
def otsPublicKeyFromSig (H : Hashes m) (S : Node) (p : Position) (V : Node) (counter : UInt32)
    (values : Vector Node chains) : m (Option Node) := do
  let G ← digitHash H S p V counter
  if qualifies G then
    let ends ← Vector.ofFnM fun i : Fin chains => chain H S p i values[i] (digit G i) chainSteps
    some <$> otsPublicKey H S p ends
  else
    return none

end BonsaiSpec.Scheme
