import Refinement.Readers
import BonsaiProof.Scheme.SpecLemmas

/-!
# Shared predicates for the signer and key generation

The reviewed statements in `Theorems.lean` and their proofs use the same description of the
cached tree. Key generation establishes it once and the signer consumes it directly.
-/

namespace Refinement

open Aeneas Aeneas.Std
open Refinement.Bytes
open BonsaiSpec.Scheme BonsaiProof.Generic BonsaiProof.Scheme.SpecLemmas
open zpq_blake2_160

/-- The leftmost node at height `h` of the tree of `p` for the seeds `k`, with the leaves built up
to height `built`: `PrunedExtraction.spine` with the one-time public keys, H at type 2 and the
derived siblings. -/
def treeSpine (k : Seeds) (p : Position) (built h : Nat) : Node :=
  PrunedExtraction.spine (fun i => Id.run (xmssLeaf Hashes.blake2 k p i))
    (fun h i L R => Id.run (treeParent Hashes.blake2 k.S p h i L R))
    (fun h => Id.run (derivedSibling Hashes.blake2 k.S k.skPrf p h)) built h

/-- The levels of a tree below height `h`: below the built height, level `j` holds the
`2^(built - j)` nodes of the full tree over the built leaves; from the built height, level `j`
holds the leftmost node and the derived sibling. -/
def LowerLevels (k : Seeds) (p : Position) (built h : Nat)
    (levels : List (alloc.vec.Vec (Std.Array U8 20#usize))) : Prop :=
  (∀ j < built, (levels[j]!).val.length = 2 ^ (built - j) ∧
    ∀ i < 2 ^ (built - j), node (levels[j]!).val[i]! =
      MerkleExtraction.node (fun i => Id.run (xmssLeaf Hashes.blake2 k p i))
        (fun h i L R => Id.run (treeParent Hashes.blake2 k.S p h i L R)) j i) ∧
  ∀ j, built ≤ j → j < h → ∃ a b, (levels[j]!).val = [a, b] ∧
    node a = treeSpine k p built j ∧
    node b = Id.run (derivedSibling Hashes.blake2 k.S k.skPrf p j)

/-- The levels of the tree at `p` for the seeds `k`: one level for each height up to the height
of the layer, the root of the specification's tree alone in the top level, and the levels below
as `LowerLevels` gives them. -/
def TreeLevels (k : Seeds) (p : Position)
    (levels : List (alloc.vec.Vec (Std.Array U8 20#usize))) : Prop :=
  levels.length = height p.layer + 1 ∧
  (∃ x, (levels[height p.layer]!).val = [x] ∧
    node x = Id.run (xmssRoot Hashes.blake2 k p.layer p.tree)) ∧
  LowerLevels k p (builtHeight k.mode p.layer) (height p.layer) levels

/-- The key `signer` holds the levels of the top tree for the seeds `k`: tree 0 of layer 2. -/
def TopLevels (signer : sign.SigningKey) (k : Seeds) : Prop :=
  TreeLevels k { layer := 2, tree := 0, leaf := 0 } signer.top.val

/-- The signer needs the hash state for its public seed, that seed at the start of its
public key, and the cached levels of the top tree. Key generation separately establishes
that the last 20 public-key bytes encode the root. -/
def KeyBuilt (key : sign.SigningKey) : Prop :=
  hash.Hashes.new key.hashes.pk_seed = Result.ok key.hashes ∧
  nodeAt (ofArray key.public_key) 0 = node key.hashes.pk_seed ∧
  TopLevels key (seedsOf key)

/-- The Rust signing key `key` signs as the specification's secret key `sk`, for every message and
context.

The Rust function is `SigningKey::sign(message, context)` and the specification's is
`sign sk ctx M`: the message and the context come in the other order. The message and the context
are byte slices of any length.

- If the specification returns the signature `σ`, the Rust function returns `Ok`, and the 7,812
  bytes it returns are `Signature.encode σ`.
- If the specification returns the error `contextTooLong`, for a context of more than 255 bytes,
  the Rust function returns `Err(Error::ContextTooLong)`.
- If the specification returns the error `counterExhausted`, when the randomizer search or a
  one-time counter search tried all 2^32 counters, the Rust function panics.

The model returns `ok v`, fails or diverges. In the first two cases the model returns `ok`, so the
Rust function does not panic, overflow or diverge. In the third the model is `fail panic`: the
`unreachable!` after the randomizer loop, or the `expect` on the result of the one-time counter
search. The model is the build without the `trace` feature, whose stopwatch and times are unit
values. -/
def SignsAs (key : sign.SigningKey) (sk : BonsaiSpec.Scheme.SecretKey) : Prop :=
  ∀ message context : Slice U8,
    match BonsaiSpec.Concrete.sign sk (ofSlice context) (ofSlice message) with
    | .ok σ =>
      ∃ signature,
        sign.SigningKey.sign key message context = Result.ok (.Ok signature) ∧
        ofArray signature = σ.encode
    | .error .contextTooLong =>
      sign.SigningKey.sign key message context = Result.ok (.Err mode.Error.ContextTooLong)
    | .error .counterExhausted =>
      sign.SigningKey.sign key message context = Result.fail Error.panic

/-- For every input and every pair of callbacks that return, the standard serial model
of `SigningKey::build` returns a key satisfying `post` relative to the specification key.
Neither the timings nor the final contents of the borrowed secret are constrained.
The `std` dispatch, including its division into chunks and thread scheduling, is outside
the extraction. -/
def Builds (post : sign.SigningKey → SecretKey → Prop) : Prop :=
  ∀ (T1 T2 : Type) (workersInst : core.ops.function.FnOnce T1 Unit Usize)
    (startInst : core.ops.function.FnOnce T2 Unit trace.NoClock)
    (mode : mode.KeyMode) (secret : Std.Array U8 40#usize)
    (pk_seed : Std.Array U8 20#usize) (workers : T1) (start : T2) (w : Usize)
    (clock : trace.NoClock),
    workersInst.call_once workers () = Result.ok w →
    startInst.call_once start () = Result.ok clock →
    ∃ key timings after,
      sign.SigningKey.build workersInst startInst mode secret pk_seed workers start =
        Result.ok ((key, timings), after) ∧
      post key (BonsaiSpec.Concrete.keyGen (secretOf secret) (node pk_seed) (modeOf mode))

/-- The invariant used by signing, all fields read by the specification, and the bytes
returned by the public Rust accessor. -/
def KeyMatches (key : sign.SigningKey) (sk : SecretKey) : Prop :=
  KeyBuilt key ∧ secretKeyOf key = sk ∧
    sign.SigningKey.impl.public_key key = Result.ok key.public_key ∧
    ofArray key.public_key = sk.publicKey.encode

end Refinement
