import BonsaiSpec.Scheme.Counter
import BonsaiSpec.Scheme.Digest
import BonsaiSpec.Scheme.Fors
import BonsaiSpec.Scheme.Pruning
import BonsaiSpec.Scheme.Signature
import BonsaiSpec.Scheme.Xmss

/-!
# Signing

`sign`, which refuses a context of more than 255 bytes and ends without a signature when a
counter search is exhausted.

Source: spec section 5.

`sign` takes the key, the context and the message. `signDetail` computes the signature together
with the intermediate values that the test vectors record, and `sign` is its signature. Both
form the message with its context M' (`messageWithContext` in `Digest.lean`) and run
`signMessageWithContext`, steps 1 to 3 on M'. Each step is a function of the file of its
component:

- step 1: `findRandomizer`, here, is the search `smallestCounter` (`Counter.lean`) for the first
  randomizer whose digest (`Digest.lean`) has a position that the key accepts (`acceptsPosition`
  in `Pruning.lean`). A candidate is `randomizerCandidate`: R from SK.prf, M' and the counter
  (`Hashes.randomizer`), then D and its position J. Custody accepts the first candidate, and
  regular the first with a live position, about one in 512;
- step 2: `forsSign` (`Fors.lean`) at the position J of the digest;
- step 3: `xmssSign` (`Xmss.lean`) at each of the three layers. It signs the node with `otsSign`
  (`Wots.lean`), whose counter is the smallest-counter search `otsCounter` (OTS2). Each layer signs
  the root of the layer below, and takes its tree and its leaf from the tree number of the layer
  below.

Signing is deterministic: the key, the context and the message decide the signature.

**The two ways to end without a signature.** `sign` returns `Except SignError Signature`: `.ok`
of the signature, or `.error` of the reason why there is none.

- `SignError.contextTooLong`: the context has more than 255 bytes. Spec section 5 makes a longer
  context an error. It has no M', so nothing is hashed. The Rust signer returns
  `Err(Error::ContextTooLong)`. `sign` returns this error exactly for these contexts
  (`sign_eq_contextTooLong` in `BonsaiProof/Scheme/SpecLemmas.lean`).
- `SignError.counterExhausted`: the randomizer search or a one-time counter search tried all
  2^32 counters without success. Spec section 5 says that exhausting a counter ends the
  operation without a signature. The Rust signer panics in that case, and its refinement
  theorems map the panic to this error.

The two are separate values because they are separate events. The first is a function of the
length of the context alone: the caller can predict it, and it says nothing about the key. The
second depends on the key and the hash values, and has a negligible probability
(`Counter.lean`). The security statements bound the second (`BonsaiSpec/Security/Statements.lean`)
and have nothing to bound for the first, so the answer of the signing oracle of the security
games, which is the answer of `sign`, keeps them apart (`BonsaiSpec/Security/Games.lean`). In the
games either answer is a failure that the adversary sees. The pair `(ctx, M)` of either query
is logged, so it cannot be the message of a forgery; only a query whose context has at most 255
bytes counts toward the signing budget.

The steps on M' keep the type `Option`: inside `signMessageWithContext` the only failure is an
exhausted search, as in the searches it runs (`Counter.lean`, `Wots.lean`, `Xmss.lean`).

`signedNode` is the node that the one-time key at a position signs (OTS1): the FORS public key at
layer 0, the root of the tree below at layers 1 and 2. It depends only on the seeds and the
position, not on the message. `sign` does not use it; it states, for the proofs
(`BonsaiProof/Scheme/OneTimeUse.lean`) and the signer refinement, what each one-time key signs.

Nothing here counts signatures: the signing budget of a key is a requirement on its operator
(`BonsaiSpec/Security/Assumptions.lean`).
-/

namespace BonsaiSpec.Scheme

variable {m : Type → Type} [Monad m]

/-! ## Step 1: the randomizer -/

/-- The randomizer candidate of counter `c` for the message with its context `M'`, and its
digest D, if the key accepts the position J of D. -/
def randomizerCandidate (H : Hashes m) (sk : SecretKey) (M' : Bytes) (c : UInt32) :
    m (Option (Node × Digest512)) := do
  let R ← H.randomizer sk.skPrf sk.S M' c
  let D ← messageDigest H R sk.publicKey M'
  return if acceptsPosition sk.mode (positionJ D) then some (R, D) else none

/-- The first accepted randomizer: its counter, R and D. -/
def findRandomizer (H : Hashes m) (sk : SecretKey) (M' : Bytes) :
    m (Option (UInt32 × Node × Digest512)) :=
  smallestCounter (randomizerCandidate H sk M')

/-! ## Steps 2 and 3, and the signature -/

/-- A signature with the intermediate values of its computation. -/
structure SignDetail where
  /-- The counter of the accepted randomizer. -/
  randomizerCounter : UInt32
  /-- The eighteen FORS indices of the digest. -/
  forsIndices : ForsIndices
  /-- The position J of the digest. -/
  J : HypertreeIndex
  /-- The public key of the FORS instance at J, which the one-time key of layer 0 signs. -/
  forsPublicKey : Node
  /-- The roots of the trees on the path, from layer 0. The one-time key of the next layer signs
  each of the first two, and the last is `PK.root`. -/
  layerRoots : Vector Node numLayers
  signature : Signature

/-- Steps 1 to 3 of signing (spec section 5) on the message with its context `M'`, keeping the
intermediate values. `none` if the randomizer search or a one-time counter search is
exhausted. -/
def signMessageWithContext (H : Hashes m) (sk : SecretKey) (M' : Bytes) :
    m (Option SignDetail) := do
  let k := sk.toSeeds
  let some (randomizerCounter, R, D) ← findRandomizer H sk M' | return none
  let J := positionJ D
  let p0 := position 0 J
  let (V0, fors) ← forsSign H k p0 (forsIndices D)
  let some (layer0, V1) ← xmssSign H k p0 V0 | return none
  let p1 := position 1 p0.tree
  let some (layer1, V2) ← xmssSign H k p1 V1 | return none
  let p2 := position 2 p1.tree
  let some (layer2, V3) ← xmssSign H k p2 V2 | return none
  return some
    { randomizerCounter
      forsIndices := forsIndices D
      J
      forsPublicKey := V0
      layerRoots := #v[V1, V2, V3]
      signature := { R, fors, layer0, layer1, layer2 } }

/-- Why signing ends without a signature (spec section 5). -/
inductive SignError where
  /-- The context is longer than 255 bytes: "a longer context is an error". -/
  | contextTooLong
  /-- The randomizer search or a one-time counter search tried all 2^32 counters: "exhausting a
  counter ends the operation without a signature". -/
  | counterExhausted
  deriving DecidableEq, Repr

/-- Signs the message `M` under the context `ctx` (spec section 5), keeping the intermediate
values. The result is `.error .contextTooLong` for a context of more than 255 bytes, which has
no M', and `.error .counterExhausted` if a counter search is exhausted. -/
def signDetail (H : Hashes m) (sk : SecretKey) (ctx M : Bytes) :
    m (Except SignError SignDetail) :=
  match messageWithContext ctx M with
  | none => pure (.error .contextTooLong)
  | some M' => do
    match ← signMessageWithContext H sk M' with
    | none => return .error .counterExhausted
    | some detail => return .ok detail

/-- Signs the message `M` under the context `ctx` (spec section 5): `.ok` of the signature, or
`.error` of the reason why the operation ends without one. -/
def sign (H : Hashes m) (sk : SecretKey) (ctx M : Bytes) : m (Except SignError Signature) := do
  return (← signDetail H sk ctx M).map (·.signature)

/-! ## The node that a one-time key signs -/

/-- The node that the one-time key at `p` signs: at layer 0 the public key of the FORS instance
at `p`, and at layers 1 and 2 the root of the tree below `p`. The tree below the leaf `leaf` of
tree `tree` has tree number `tree · 2^h + leaf` in the layer below, where `h` is the height of
the layer of `p`. The node is computed by `forsSign` and `xmssTree`, the functions that signing
uses, with every FORS index and the leaf set to zero. -/
def signedNode (H : Hashes m) (k : Seeds) (p : Position) : m Node :=
  match p.layer with
  | 0 => (·.1) <$> forsSign H k p (Vector.replicate forsTrees 0)
  | 1 => xmssRoot H k 0 (p.tree <<< (height 1).toUInt32 ||| p.leaf)
  | 2 => xmssRoot H k 1 (p.tree <<< (height 2).toUInt32 ||| p.leaf)

end BonsaiSpec.Scheme
