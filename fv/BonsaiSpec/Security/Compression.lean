import BonsaiSpec.Concrete.Blake2
import BonsaiSpec.Security.Statements

/-!
# Ideal compression functions

The concrete B6 (B6-C): the four hash primitives built from two ideal compression functions, and
the EU-CMA experiment with them.

**Why.** The random-oracle model of `BonsaiSpec/Security/Oracle.lean` treats each BLAKE2 call as one
random function, whatever the number of compressions it takes. An iterated hash with a 256-bit
chaining value, such as BLAKE2s-256, behaves like a random function only up to about `2^128`
queries, below the 160-bit target. Spec section 1.3 answers with a hash rule: BLAKE2s only where a
call is one compression after the block of the public seed (F and H), and BLAKE2b-512, with its
512-bit chaining value, for every longer input. The digit hash G is the one exception. It has no
seed block: its 66 bytes take two BLAKE2s compressions from the initial state of the
personalization `[WOT]`, the first over the public seed, the address, the signed node and the
high two bytes of the counter, the second over the low two bytes. This file is the model in which
that rule is checked: the hash primitives are composed from ideal compression functions exactly
as RFC 7693 composes them, and the adversary may query the compression functions directly.

**Model.** The compression function `F` of RFC 7693 section 3.2 (`BonsaiSpec/Concrete/Blake2.lean`)
is a function of the chaining value `h[0..7]`, the message block `m[0..15]`, the `2w`-bit offset
counter `t` and the final block flag `f`, and of nothing else. Here `F` is replaced by a random
function of `(h, m, t, f)`: one for BLAKE2s (32-bit words) and one for BLAKE2b (64-bit words).
Everything else is `BonsaiSpec/Concrete/Blake2.lean`, unchanged:

- the initial chaining value is `Blake2.initState kk nn person`, the IV with the parameter block
  folded in: the key length `kk` and the digest length `nn` into `h[0]`, and the personalization
  `person` into `h[6]` and `h[7]`. Calls with different personalizations differ only in it, and
  keyed and unkeyed calls only in it and in the key block. The model makes no assumption that
  calls with distinct parameter blocks are independent functions: they are chains of one
  compression function from distinct initial chaining values;
- the blocks are `Blake2.blocks key msg`: the zero-padded key block, then the zero-padded message;
- the chain of compressions is that of `Blake2.compressBlocks`: every block but the last with the
  byte offset at its end and `f = false`, the last with the message length (plus one block when
  keyed) and `f = true`;
- the digest is the little-endian encoding of the final chaining value, as in `Blake2.hash`.

The counter of a query is the byte offset modulo `2 ^ (2 * w)`, which is all of it that `F`
reads (`v[12]` and `v[13]` in section 3.2).

- `Input W`, `compSpec`: a query is a primitive (BLAKE2s or BLAKE2b) and an input `(h, m, t, f)`;
  the answer is a chaining value of eight words.
- `compressBlocksWith`, `BLAKE2With`, `hashWith`: `compressBlocks`, `BLAKE2` and `hash` of
  `BonsaiSpec/Concrete/Blake2.lean` for a compression function `C` in a monad. With `C = pure ∘ F`
  they are the functions of `BonsaiSpec/Concrete/Blake2.lean`.
- `compressS`, `compressB`: one compression, as a query to `compSpec`.
- `Scheme.Hashes.compression`: the four primitives of the specification, at the key and the
  personalization of each point, with every compression one query to `compSpec`, as
  `Scheme.Hashes.blake2` (`BonsaiSpec/Concrete/Scheme.lean`) builds them from `Blake2.blake2s` and
  `Blake2.blake2b`.
- `experiment`, `advantage`: the experiment of `BonsaiSpec/Security/Games.lean`, with the hash
  oracles replaced by the compression oracles: the adversary queries compressions, and key
  generation, the signing oracle and the final verification use `Hashes.compression`. `advantage`
  answers the compression queries with a lazily sampled random oracle.
- `Adversary.QueryBound`: the cost model of `BonsaiSpec/Security/Games.lean`, with the cost counted
  in compressions, and a bound of `2^64` bytes on the message with its context of each signing
  query.
- `BoundC`, `SecurityLevelC`, `CustodyBoundC`, `RegularBoundC`: the statements of
  `BonsaiSpec/Security/Statements.lean` for the compression experiment, with the same lower-order
  condition `Statements.LowerOrder`.

**Cost.** The cost `q` of an adversary is the number of its compression queries, including those of
the verification of its output: the convention of `BonsaiSpec/Security/Games.lean`, that the
adversary has checked its forgery. A hash of the idealized model takes at least one compression, so
`q` also bounds the number of hash queries that the adversary and the verification make when the
hashes are composed.

The verification has no constant cost in this model. Its first digest stage I hashes the
`62 + |ctx| + |M|` bytes of the randomizer, the public key and the message with its context M'
with BLAKE2b, one compression for each 128 bytes: one compression while M' has at most 68 bytes
(spec section 5), and more for a longer M'. So the compressions of a verification grow with the
length of the forged context and message. In `BonsaiSpec/Security/Games.lean` an adversary that
does not verify its output is covered by adding the constant 656 to its hash queries. Here the
number to add depends on the context and the message that the adversary outputs, and no constant
`c₀` accounts for it. The cost therefore counts the verification, and the release statements
have `c₀ = 0`.

The signing oracle hashes the message with its context M' of a query with BLAKE2b, about
`|M'| / 128` compressions per hash and up to `2^33` hashes per query, and these compressions are
not counted in `q`. In the compression model two long M' can share a chaining value inside the
signer's hashes, with a probability that grows with their length and that `q` and `qs` do not
bound. So the cost model also bounds the signing queries: the M' of each has fewer than `2^64`
bytes (`Adversary.QueryBound.signLength`). A query with a context of more than 255 bytes has no
M': the signer refuses it and hashes nothing. Such a query is free, as in
`BonsaiSpec/Security/Games.lean`: `qs` counts the signing queries with a context of at most 255
bytes, and the answer to a refused query is the same for every key. BLAKE2b itself accepts up
to `2^128` bytes.

**The claim.** `CustodyBoundC` and `RegularBoundC` are release statements, checked by `#release` in
`Audit.lean`: a release theorem of `BonsaiProof/Theorems.lean` states one of them at explicit
constants `c` and `c₀` and an explicit lower-order term `η`, which must satisfy
`Statements.LowerOrder`: at most `2^-160` up to `2^160` compressions. The term `η` carries the
loss of the model against the random-oracle model of `BonsaiSpec/Security/Oracle.lean`. The loss
has two sources, the two kinds of chaining value that the compression model has and the
random-oracle model hides:

- the 256-bit chaining values of BLAKE2s. F and H under a public seed S share one, the value
  after the seed block of S. The digit hash G has one for each first block, and its first block
  holds the signed node and the high two bytes of the counter, so the chaining values of G
  under S are as many as the pairs of a one-time key and a node, times `2^16`. A second node
  whose first block has the chaining value of an honestly signed node, at the same one-time key,
  has the digits of that node for the same low counter bytes;
- the 512-bit chaining values of BLAKE2b, along the chains of compressions of T, of the two
  digest stages, of the parameter hash and of the keyed calls, those of the signing queries and
  of key generation included.

The proofs for this model are in `BonsaiProof/Compression/`. The release theorems that state
`Statements.CustodyBound` and `Statements.RegularBound` do not depend on this file.
-/

open OracleSpec OracleComp ENNReal

namespace BonsaiSpec.Security.Compression

open Scheme Concrete.Blake2

open Concrete.Blake2.Word (w ofNat toUInt8)

/-! ## The ideal compression functions -/

/-- An input of the compression function `F` of RFC 7693 section 3.2: the chaining value
`h[0..7]`, the message block `m[0..15]`, the `2w`-bit offset counter `t` and the final block flag
`f`. -/
structure Input (W : Type) [Word W] where
  h : Vector W 8
  m : Vector W 16
  t : Fin (2 ^ (2 * w W))
  f : Bool
  deriving DecidableEq

/-- A compression query: BLAKE2s or BLAKE2b, and its input. -/
inductive Query where
  | blake2s (x : Input UInt32)
  | blake2b (x : Input UInt64)
  deriving DecidableEq

/-- The answer to a compression query: a chaining value of eight words. -/
def Query.Out : Query → Type
  | .blake2s _ => Vector UInt32 8
  | .blake2b _ => Vector UInt64 8

/-- The compression oracles: one oracle with a query for each `Query`. Queries of different
primitives or with different inputs are different queries. -/
abbrev compSpec : OracleSpec Query := Query.Out

/-- Uniform sampling of an answer: eight uniform words. -/
instance : (x : Query) → SampleableType x.Out
  | .blake2s _ => inferInstanceAs (SampleableType (Vector UInt32 8))
  | .blake2b _ => inferInstanceAs (SampleableType (Vector UInt64 8))

/-! ## BLAKE2 from a compression function (RFC 7693 section 3.3) -/

variable {m : Type → Type} [Monad m] {W : Type} [Word W]

/-- The `2w`-bit offset counter of the byte offset `t`. -/
def counter (t : Nat) : Fin (2 ^ (2 * w W)) := Fin.ofNat _ t

/-- `Blake2.compressBlocks` with the compression function `C`: the compression loop of section 3.3
from chaining value `h`, for blocks `d` that start at byte offset `t`. Every block but the last is
compressed with the byte offset at its end and `f = false`; the last block with counter `tLast`
and `f = true`. -/
def compressBlocksWith (C : Input W → m (Vector W 8)) (h : Vector W 8) (t tLast : Nat) :
    List (Vector W 16) → m (Vector W 8)
  | [] => pure h
  | [di] => C ⟨h, di, counter tLast, true⟩
  | di :: d => do
    let h ← C ⟨h, di, counter (t + bb W), false⟩
    compressBlocksWith C h (t + bb W) tLast d

/-- `Blake2.BLAKE2` with the compression function `C`: the final chaining value for the padded
blocks `d`, message length `ll`, key length `kk`, digest length `nn` and personalization `person`,
from `initState kk nn person`. -/
def BLAKE2With (C : Input W → m (Vector W 8)) (d : List (Vector W 16)) (ll kk nn : Nat)
    (person : Array UInt8) : m (Vector W 8) :=
  compressBlocksWith C (initState kk nn person) 0 (if kk = 0 then ll else ll + bb W) d

/-- The `nn` digest bytes of a final chaining value: bytes `0..nn-1` of its little-endian
encoding, as in `Blake2.hash`. -/
def digest (nn : Nat) (h : Vector W 8) : Vector UInt8 nn :=
  (Vector.range nn).map fun j =>
    toUInt8 (h.toArray.getD (j / wb W) (ofNat 0) >>> ofNat (8 * (j % wb W)))

/-- `Blake2.hash` with the compression function `C`: the `nn`-byte digest of `msg` under `key`
(empty for unkeyed hashing) and the personalization `person` (empty for the all-zero
personalization). -/
def hashWith (C : Input W → m (Vector W 8)) (nn : Nat) (key person msg : Array UInt8) :
    m (Vector UInt8 nn) := do
  let h ← BLAKE2With C (blocks key msg) msg.size key.size nn person
  pure (digest nn h)

/-! ## The primitives of the specification -/

/-- One BLAKE2s compression: a query to `compSpec`. -/
def compressS {m : Type → Type} [HasQuery compSpec m] (x : Input UInt32) : m (Vector UInt32 8) :=
  HasQuery.query (spec := compSpec) (.blake2s x)

/-- One BLAKE2b compression: a query to `compSpec`. -/
def compressB {m : Type → Type} [HasQuery compSpec m] (x : Input UInt64) : m (Vector UInt64 8) :=
  HasQuery.query (spec := compSpec) (.blake2b x)

/-- The four primitives as BLAKE2 (spec section 3), with every compression one query to
`compSpec`: a 32-byte BLAKE2s digest cut to its first 20 bytes, and a 64-byte BLAKE2b digest,
unkeyed or keyed, each with the personalization of the point in its initial chaining value. This
is `Scheme.Hashes.blake2` with the compression function `F` replaced by the oracles. -/
def _root_.BonsaiSpec.Scheme.Hashes.compression {m : Type → Type} [Monad m]
    [HasQuery compSpec m] : Hashes m where
  query
    | .blake2s person input => do
      let digest ← hashWith compressS 32 #[] person.toArray input
      pure (Vector.ofFn fun i : Fin 20 => digest[i])
    | .blake2b person input => hashWith compressB 64 #[] person.toArray input
    | .blake2bKey40 key person input => hashWith compressB 64 key.toArray person.toArray input
    | .blake2bKey20 key person input => hashWith compressB 64 key.toArray person.toArray input

/-! ## The experiment -/

/-- The oracles of the experiment: uniform sampling (`unifSpec`) and the compression oracles. -/
abbrev gameSpec := unifSpec + compSpec

/-- An adversary: from the public-key bytes it outputs a context, a message and signature bytes,
`(ctx, M, sig)`, using uniform sampling, the compression oracles and the signing oracle. -/
structure Adversary where
  main (pk : Bytes) : OracleComp (gameSpec + Games.signSpec) (Bytes × Bytes × Bytes)

/-- The signing oracle of the key `sk`: the specification's `sign` with the hashes built from the
compression oracles, on the context `query.1` and the message `query.2`, with the signature
encoded. The answer `.error .contextTooLong` is a context of more than 255 bytes, and
`.error .counterExhausted` an exhausted counter search. -/
def signingOracle (sk : SecretKey) : QueryImpl Games.signSpec (OracleComp gameSpec) :=
  ⟨fun query => do return (← sign Hashes.compression sk query.1 query.2).map Signature.encode⟩

/-- The EU-CMA experiment of `Games.experiment` for a key of mode `mode`, with the hashes built
from the compression oracles. It returns whether the adversary wins. -/
def experiment (mode : Mode) (A : Adversary) : OracleComp gameSpec Bool := do
  let K ← $ᵗ Vector UInt8 40
  let S ← $ᵗ Node
  let sk ← keyGen Hashes.compression ⟨K⟩ S mode
  let pk := sk.publicKey.encode
  let ((ctx, M, sig), signed) ← runWithLoggedOracle (signingOracle sk) (A.main pk)
  let valid ← verify Hashes.compression pk ctx M sig
  return valid && !signed.wasQueried (ctx, M)

/-- The EU-CMA advantage: the probability that the adversary wins when the compression oracles are
lazily sampled random oracles, starting from the empty table. -/
noncomputable def advantage (mode : Mode) (A : Adversary) : ℝ≥0∞ :=
  Pr{let win ← (simulateQ compSpec.romImpl (experiment mode A)).run' ∅}[win = true]

/-! ## Query counting -/

/-- Whether a query of the adversary goes to the compression oracles. -/
def isCompQuery : (gameSpec + Games.signSpec).Domain → Bool
  | .inl (.inr _) => true
  | _ => false

/-- Whether a query of the adversary is a signing query with a valid context: the queries
`.inr (ctx, M)` whose context `ctx` has at most 255 bytes (`maxContextBytes`), as
`Games.isSignQuery`. They are the signing queries that have a message with its context M'
(`messageWithContext ctx M` is `some`), and the ones that the cost model counts. A signing query
with a longer context is not among them: `sign` answers it with `.error .contextTooLong` and
makes no compression query. -/
def isSignQuery : (gameSpec + Games.signSpec).Domain → Bool
  | .inr (ctx, _) => decide (ctx.size ≤ maxContextBytes)
  | _ => false

/-- The adversary's program followed by the verification of its output under `pk`. Its
compression queries are the adversary's cost. -/
def Adversary.forgeAndVerify (A : Adversary) (pk : Bytes) :
    OracleComp (gameSpec + Games.signSpec) Bool := do
  let (ctx, M, sig) ← A.main pk
  verify Hashes.compression pk ctx M sig

/-- The bound on the length of the message with its context M' of a signing query: `2^64`
bytes. -/
def signLengthBound : ℕ := 2 ^ 64

/-- Whether a query of the adversary is a signing query whose message with its context M'
(`messageWithContext`) has `2^64` bytes or more. A signing query with a context of more than 255
bytes has no M' and is not long: the signer refuses it without hashing. -/
def isLongSignQuery : (gameSpec + Games.signSpec).Domain → Bool
  | .inr (ctx, M) =>
    match messageWithContext ctx M with
    | some M' => decide (signLengthBound ≤ M'.size)
    | none => false
  | _ => false

/-- The adversary has cost at most `q` and makes at most `qs` signing queries with a valid
context, one of at most 255 bytes, each with a message with its context M' of fewer than `2^64`
bytes, for every public key and on every execution path. The cost is the number of compression
queries, repeated ones included, of the adversary followed by the verification of its output.
Signing queries with a longer context, which the signer refuses, have no M' and are not
limited. -/
structure Adversary.QueryBound (A : Adversary) (q qs : ℕ) : Prop where
  /-- At most `q` compression queries, including those that verify the output. -/
  comp : ∀ pk, IsQueryBoundP (A.forgeAndVerify pk) (isCompQuery · = true) q
  /-- At most `qs` signing queries with a context of at most 255 bytes. -/
  sign : ∀ pk, IsQueryBoundP (A.main pk) (isSignQuery · = true) qs
  /-- No signing query whose message with its context M' has `2^64` bytes or more. -/
  signLength : ∀ pk, IsQueryBoundP (A.main pk) (isLongSignQuery · = true) 0

/-! ## Statements

The release statements of `BonsaiSpec/Security/Statements.lean` for the compression experiment. They
have the form of `Statements.Bound`, `Statements.SecurityLevel`, `Statements.CustodyBound` and
`Statements.RegularBound`, with `advantage` and `Adversary.QueryBound` of this file in place of
those of `BonsaiSpec/Security/Games.lean`, and the same lower-order condition
`Statements.LowerOrder`: at most `2^-160` up to `2^160` compressions. The remarks of
`BonsaiSpec/Security/Statements.lean` on reading a release statement apply unchanged. -/

open NNReal in
/-- The EU-CMA bound in the compression model for a key of mode `mode`. For every adversary of
cost at most `q` (`Adversary.QueryBound`: compression queries, including the verification of its
output) that makes at most `qs` signing queries with a valid context, one of at most 255 bytes,
with `qs` within the signing budget (`signingBudget`),

  advantage ≤ c · (q + c₀) / 2^160 + η q qs. -/
def BoundC (mode : Mode) (c c₀ : ℝ≥0∞) (η : ℕ → ℕ → ℝ≥0∞) : Prop :=
  ∀ (A : Adversary) (q qs : ℕ), qs ≤ signingBudget mode → A.QueryBound q qs →
    advantage mode A ≤ c * (q + c₀) / 2 ^ Statements.securityBits + η q qs

open NNReal in
/-- A key of mode `mode` has security level `160 − log₂ c` in the compression model: the bound
holds with finite constants `c`, `c₀` and a lower-order term `η` that is at most `2^-160`. -/
def SecurityLevelC (mode : Mode) (c c₀ : ℝ≥0) (η : ℕ → ℕ → ℝ≥0∞) : Prop :=
  BoundC mode c c₀ η ∧ Statements.LowerOrder mode η

open NNReal in
/-- The custody release statement in the compression model, at finite constants `c`, `c₀` and
lower-order term `η`. -/
def CustodyBoundC (c c₀ : ℝ≥0) (η : ℕ → ℕ → ℝ≥0∞) : Prop := SecurityLevelC .custody c c₀ η

open NNReal in
/-- The regular release statement in the compression model, at finite constants `c`, `c₀` and
lower-order term `η`. -/
def RegularBoundC (c c₀ : ℝ≥0) (η : ℕ → ℕ → ℝ≥0∞) : Prop := SecurityLevelC .regular c c₀ η

end BonsaiSpec.Security.Compression
