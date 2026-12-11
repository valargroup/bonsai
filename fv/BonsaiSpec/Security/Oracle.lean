import BonsaiSpec.Scheme.Hash
import VCVio.OracleComp.Constructions.SampleableType.Basic

/-!
# Random-oracle declaration

The BLAKE2 oracles (idealized B6). This is the only file that introduces oracles.

The release theorems on security are proven in the classical random-oracle model (ROM). This
file states what that model is for Bonsai: which functions become random oracles, and how the
specification is run against them. It is the modelling assumption of those theorems, and a
reviewer must agree with it for their bounds to say anything about BLAKE2.

**Modelling assumption A-ROM.** The four hash primitives of the specification, at each
personalization and each key, behave as independent random functions on their exact input bytes:

- BLAKE2s-256 with an 8-byte personalization, truncated to its first 20 bytes;
- unkeyed BLAKE2b-512 with a 16-byte personalization;
- BLAKE2b-512 with a 40-byte key and a 16-byte personalization;
- BLAKE2b-512 with a 20-byte key and a 16-byte personalization.

The personalization and, for the keyed primitives, the key are part of the query, so one
primitive under two personalizations or under two keys is two independent random functions. This
is the assumption of spec section 3 on the parameter block of BLAKE2, which holds the key length
and the personalization: calls with distinct parameter blocks behave as independent functions,
including when they hash identical bytes. The all-zero personalization, the default of BLAKE2, is
one personalization among the others. The assumption hides the block structure of BLAKE2: it is
B6 in idealized form, and the step from the iterated hash to these oracles is not proven here
(B6 of `fv/sphincs-roadmap.typ`).

**What the declaration covers.** Every hash of the scheme, the ten calls of spec section 3
(`Call` in `BonsaiSpec/Scheme/Hash.lean`), is one evaluation of one of the four primitives, so every
hash of key generation, signing and verification is one oracle query. Some roles share a
primitive and a personalization: F and H share BLAKE2s, and T and the parameter hash share
unkeyed BLAKE2b, each without a personalization. But distinct calls evaluate distinct points
(ENC2, `BonsaiProof/Scheme/Encodings.lean`), so the roles behave as separate random functions. The
oracle answers 20 bytes for BLAKE2s and 64 bytes for BLAKE2b, and the specification truncates
the BLAKE2b answers where spec section 3 does. The adversary queries the same oracles, at any
personalization and any key.

**What it does not cover.** The compression function and the block structure of BLAKE2. An iterated
hash with a 256-bit chaining value behaves like a random function only up to about 2^128 queries,
below the 160-bit target, and the hash rule of spec section 1.3 (BLAKE2s only where a call is one
compression after the seed block) is the design's answer. The model that keeps the block structure,
with two ideal compression functions, is `BonsaiSpec/Security/Compression.lean`; its release
statements hold at the constants of the shared-budget release theorems with a loss added
(`custody_releaseC`, `regular_releaseC` in `BonsaiProof/Theorems.lean`).

The assumption is a modelling choice, expressed by definitions. Nothing is postulated in Lean:

- `Oracle.hashSpec` is the oracle interface. A query is a `Point`, that is, a primitive, its key
  where it has one, its personalization, and the input bytes. The answer at `p` has type
  `p.Out`: 20 or 64 bytes.
- `Hashes.oracle` is the instance of `Hashes` in which every primitive is one query to
  `Oracle.hashSpec`, in any monad that can make such queries. With it, `keyGen Hashes.oracle`,
  `sign Hashes.oracle` and `verify Hashes.oracle` are the specification run against the oracles.
  They make no random choice of their own.

These definitions use the library VCVio. The section "How to read the VCVio definitions" below
explains its five notions that the security statements rest on: `OracleSpec`, `OracleComp`,
`HasQuery`, `QueryImpl` and `simulateQ`.

`BonsaiSpec/Security/Games.lean` answers the queries with a lazily sampled random oracle: each point
gets a uniform answer, independent of all other points, the first time it is queried, and the same
answer afterwards. The instances below are what this needs: equality of points is decidable (derived
in `BonsaiSpec/Scheme/Hash.lean`), and each answer type has a uniform sampler.

**The ROM line.** The standard-model modules must not import this file, `BonsaiProof/ROM/` or
`BonsaiProof/Compression/`, which CI checks (`STANDARD_MODEL` and `ORACLE_MODULES` in
`fv/scripts/ci_checks.py`). They are the specification (`BonsaiSpec/Scheme/`,
`BonsaiSpec/Concrete/`), the notions (`BonsaiSpec/Security/Notions.lean`), the generic lemmas
and the arithmetic (`BonsaiProof/Generic/`, `BonsaiProof/Numerics/`), the lemmas about the
specification (`BonsaiProof/Scheme/`), and the proof of the standard-model theorem T6-B
(`BonsaiProof/StandardModel/`), up to the files that state T6-B against the experiment of
`BonsaiSpec/Security/Games.lean`. The notions of `BonsaiSpec/Security/Notions.lean` treat the hash
as a function, and the statement `StandardModel` of `BonsaiSpec/Security/Statements.lean` answers
the queries of this interface with a fixed hash family, so no random oracle appears in either.

## How to read the VCVio definitions

The oracles, and the programs that query them, are written with the library VCVio. Five of its
definitions are enough to read this file, `BonsaiSpec/Security/Games.lean` and
`BonsaiSpec/Security/Statements.lean`. The namespace `Oracle.Demo` at the end of this file has the
examples below in compiled form.

**`OracleSpec ι`: an oracle interface.** It is a type `ι` of queries and, for each query
`t : ι`, the type of its answer. It says what can be asked and what kind of answer comes back,
and nothing about how an answer is computed.

- `hashSpec : OracleSpec Point` has the queries `Point` and the answer type `Point.Out`.
- `spec₁ + spec₂` is the interface with the queries of both: `.inl t` is a query to `spec₁` and
  `.inr t` a query to `spec₂`.
- `unifSpec` is the interface of uniform sampling.

**`OracleComp spec α`: a program with oracle access.** It may query the oracles of `spec`, and
it returns a value of type `α`. A program is one of two things:

- a result, `pure x`; or
- a query together with a continuation, which is a function from the answer of the query to the
  rest of the program.

The continuation receives the answer, so the program may use it to decide what to ask next, and
the whole program returns an `α`. A program fixes the questions and not the answers: it is a
tree with one branch for each possible answer of each query. In `do` notation a line
`let y ← …query…` is a query, and the lines after it are its continuation. `ProbComp α` is
`OracleComp unifSpec α`, a program whose only queries are uniform samples.

```lean
def checkDigest (input : Bytes) (expected : Node) : OracleComp hashSpec Bool := do
  let digest ← HasQuery.query (spec := hashSpec) (.blake2s noPersonalization input)
  return decide (digest = expected)
```

`Demo.checkDigest` asks for BLAKE2s of `input`, without a personalization, and returns whether
the answer is `expected`.
`Demo.hashTwice` makes a second query whose input is the answer to the first.

**`HasQuery spec m`: the monad `m` can query `spec`.** `HasQuery.query t` is the program in `m`
that asks `t` and returns the answer. `OracleComp spec` has it, and so does `OracleComp` of a
sum of interfaces that contains `spec`. The specification is generic in the monad `m` of its
hash family `Hashes m`, and this is how it becomes an oracle program:

- with `m = OracleComp hashSpec`, the family `Hashes.oracle` makes each evaluation of a primitive
  one query, so `H.F S A X` is the single query at the point `(Call.F S A X).point`;
- `verify Hashes.oracle pk M sig` is then a program of type `OracleComp hashSpec Bool`, with one
  query for each hash of the verification.

**`QueryImpl spec m`: a handler.** It answers each query `t` of `spec` by a computation in the
monad `m` that returns an answer of the type of `t`.

**`simulateQ impl prog`: run a program with a handler.** It replaces each query of `prog` by the
handler's computation, passes the answer to the continuation, and so on to the result. What
comes out is a computation in `m` that makes no query to `spec`. The handler is the model in
which the program runs:

- **A fixed function**, in the monad `Id`. Every query is answered by a function that is chosen
  before the program runs. This is the standard model. `Statements.tableOf H` answers the point
  `p` with the value of the hash family `H` at `p`. `Demo.fixed answer` is such a handler, and
  the two examples of `Demo` compute the results of `checkDigest` and `hashTwice` under it.
- **The lazily sampled random oracle** `hashSpec.romImpl`, in the monad
  `StateT hashSpec.QueryCache ProbComp`. Its state is the table of the answers given so far. A
  query at a point of the table is answered from the table. A query at a new point is answered
  with a fresh uniform sample, which is added to the table. A uniform sample of the program is
  passed on unchanged. `Games.advantage` runs the experiment with this handler from the empty
  table.

The same program can therefore be run in both models, and the statements differ only in the
handler: `Games.advantage` (random oracle) and `Statements.advantageAt` (fixed hash family) run
the one experiment `Games.experiment`.
-/

open OracleSpec OracleComp

namespace BonsaiSpec.Security

open Scheme

namespace Oracle

/-- The hash oracles: one oracle with a query for each `Point`, answering in `Point.Out`. Points of
different primitives, with different keys, with different personalizations, or with different
input bytes are different queries. -/
abbrev hashSpec : OracleSpec Point := Point.Out

/-- Uniform sampling of the answer at a point: 20 uniform bytes for BLAKE2s, 64 for BLAKE2b. -/
instance : (point : Point) → SampleableType point.Out
  | .blake2s _ _ => inferInstanceAs (SampleableType (Vector UInt8 20))
  | .blake2b _ _ => inferInstanceAs (SampleableType (Vector UInt8 64))
  | .blake2bKey40 _ _ _ => inferInstanceAs (SampleableType (Vector UInt8 64))
  | .blake2bKey20 _ _ _ => inferInstanceAs (SampleableType (Vector UInt8 64))

end Oracle

/-- The four primitives as oracle queries, in any monad `m` that can query `Oracle.hashSpec`: each
evaluation of a primitive is one query at the corresponding point. -/
def _root_.BonsaiSpec.Scheme.Hashes.oracle {m : Type → Type} [HasQuery Oracle.hashSpec m] :
    Hashes m where
  query point := HasQuery.query (spec := Oracle.hashSpec) point

/-! ## Examples

Two programs, a handler, and the results of running the programs with the handler. Nothing
outside this section uses them. -/

namespace Oracle.Demo

/-- A program with one query: ask for BLAKE2s of `input`, without a personalization, and return
whether the answer is `expected`. -/
def checkDigest (input : Bytes) (expected : Node) : OracleComp hashSpec Bool := do
  let digest ← HasQuery.query (spec := hashSpec) (.blake2s noPersonalization input)
  return decide (digest = expected)

/-- A program whose second query depends on the answer to the first: BLAKE2s of `input`, then
BLAKE2s of that answer, both without a personalization. -/
def hashTwice (input : Bytes) : OracleComp hashSpec Node := do
  let first ← HasQuery.query (spec := hashSpec) (.blake2s noPersonalization input)
  HasQuery.query (spec := hashSpec) (.blake2s noPersonalization first.toArray)

/-- With `Hashes.oracle`, the call `F S A X` is one query, at the point of the call. -/
example (S : Node) (A : Address) (X : Node) :
    (Hashes.oracle (m := OracleComp hashSpec)).F S A X =
      HasQuery.query (spec := hashSpec) (Call.F S A X).point :=
  rfl

/-- The handler that answers every query with the value of the fixed function `answer`. -/
def fixed (answer : (point : Point) → point.Out) : QueryImpl hashSpec Id :=
  ⟨fun point => pure (answer point)⟩

/-- `checkDigest` run with the handler `fixed answer`: the query is replaced by the value of
`answer`, and the result is the comparison of that value with `expected`. -/
example (answer : (point : Point) → point.Out) (input : Bytes) (expected : Node) :
    (simulateQ (fixed answer) (checkDigest input expected)).run =
      decide (answer (.blake2s noPersonalization input) = expected) :=
  rfl

/-- `hashTwice` run with the handler `fixed answer`: the answer to the first query is the input
of the second. -/
example (answer : (point : Point) → point.Out) (input : Bytes) :
    (simulateQ (fixed answer) (hashTwice input)).run =
      answer (.blake2s noPersonalization
        (answer (.blake2s noPersonalization input)).toArray) :=
  rfl

end Oracle.Demo

end BonsaiSpec.Security
