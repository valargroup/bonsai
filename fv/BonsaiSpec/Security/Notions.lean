import BonsaiSpec.Scheme.Sign
import VCVio.CryptoFoundations.PRF
import VCVio.OracleComp.SimSemantics.Append
import VCVio.OracleComp.Constructions.SampleableType.Basic

/-!
# Notions

Definitions D4 to D14 of the notes as experiments and advantages, and the rows A-… for Bonsai.

Source: `fv/sphincs-roadmap.typ`, sections
"The assumptions, formally" and "Where Bonsai bends the roadmap".

The notions are standard-model notions: the hash is a function, not an oracle, and each
experiment is a `ProbComp`. This file does not import the oracle declaration.

**Role.** These are the security properties of the hash functions in the standard-model proof of
SPHINCS+, as the notes (`fv/sphincs-roadmap.typ`) present it, instantiated for Bonsai.
The standard-model theorem T6-B (`Statements.StandardModel`; `t6b_custody` and `t6b_regular` in
`BonsaiProof/Theorems.lean`) bounds the EU-CMA advantage against a hash family `H` by a sum of
advantages against these notions, each for an explicit adversary built from the forger. The release
theorems do not use this file: they are proven in the random-oracle model, where each of these
properties becomes a bound on an oracle event. Every notion is a definition, an advantage, never
an `axiom`; a statement that uses one says how large it may be.

**Generic part.** A collection (D4) is a family of tweakable hash functions, the members, under
one public parameter. The definitions of the generic part take the following type parameters.
The last column is their instantiation for Bonsai.

| Letter | Meaning | Bonsai |
| --- | --- | --- |
| `P` | public parameter, sampled uniformly by each game | the public seed `S : Node` |
| `T` | tweak space of the collection, shared by all members | `Tweak = Role × Address` |
| `Q` | a query to the collection; it bundles member, tweak and payload | `Query` |
| `Y` | digests | `Node` |
| `A` | a member's own tweaks, embedded into `T` by `Member.tweak` | `Address`; `Position` for G |
| `X` | member messages | `Node` (F), `Node × Node` (H), `Vector Node n` (T), `Node × UInt32` (G) |
| `R` | counters (S-TCR(Prop)): the member's messages are `X × R` | `UInt32`, with `X = Node` (G) |
| `L` | an entry of the record of the challenge oracle | per notion, e.g. `A × X` in SM-TCR |

The collection and the members of Bonsai, with their types:

| Lean | Type | `A` | `X` |
| --- | --- | --- | --- |
| `collection H` | `Collection Node Tweak Query Node` | | |
| `memberF H` | `Member Node Tweak Address Node Node` | `Address` | `Node` |
| `memberH H` | `Member Node Tweak Address (Node × Node) Node` | `Address` | `Node × Node` |
| `memberT H n` | `Member Node Tweak Address (Vector Node n) Node` | `Address` | `Vector Node n` |
| `memberG H` | `Member Node Tweak Position (Node × UInt32) Node` | `Position` | `Node × UInt32` |

A query `q : Q` of the collection carries its tweak inside (`Collection.tweak q : T`). A member
keeps its tweak `a : A` and its message `x : X` apart, because the challenge queries of a notion
are to one member and the game needs both: the tweak for `Valid`, the message for the win
condition. `Member.tweak` places the tweaks of a member among those of the collection, so that
`Valid` can compare the challenge tweaks of a member with the tweaks of the collection queries
of all roles.

**The common shape of the two-stage notions.** SM-TCR, SM-PRE (with hidden or uniform targets),
SM-UD, SM-DSPR, T-openPRE and S-TCR(Prop) are experiments of one shape, for a collection `C`, a
member `m` and an adversary `adv`:

```text
p ← $ᵗ P                          public parameter; the first stage never sees it
first stage: adv.choose (adv.pick in SM-UD), without p, on the oracles stageOracles chal C p
  | uniform sampling              unifSpec
  | challenge oracle chal         answers a challenge query of the notion and appends one
  |   (tcrChallenge m p, ...)     entry to targets (record)
  | collection oracle             answers q : Q with C.eval p q and appends C.tweak q to coll
  |   (collectionOracle C p)
  | records start empty           .run ([], [])
  +-> (state, targets, coll)      targets : List L, each entry starting with its tweak a : A;
  |                               coll : List T
second stage: adv.forge targets state p (adv.distinguish in SM-UD, adv.decide in SM-DSPR)
  | gets p, the targets and its state, and has no oracle
  +-> output                      in most notions an index j of a target and a message
win: the condition of the notion on the output and targets[j]?
     && Valid (targets.map fun t => m.tweak t.1) coll
```

Each notion below is then given by what its challenge oracle answers and records, and by what
wins. The departures from the shape: SM-PRE and T-openPRE hand the second stage the targets
without their hidden messages (SM-PRE with uniform targets has none); the second stage of
T-openPRE has an opening oracle; SM-UD wins with the bit of the adversary and has no index;
SM-DSPR compares the bit with the predicate SP of the target.

The first stage fixes the targets before the public parameter is known, which models the targets
that a signer fixes before an attacker sees them; the collection oracle models the other hashes of
the scheme that the adversary may see. The second stage has no oracle, since with the public
parameter the hash is a known function. Informally, the adversary wins:

- **SM-TCR** (multi-target target-collision resistance): with a second message that collides with
  one target message under that target's tweak;
- **SM-PRE** (multi-target preimage resistance): with a preimage of one target digest, the digest
  of a hidden uniform message; with uniform targets, of one uniform digest;
- **SM-UD** (multi-target undetectability): by telling digests of hidden uniform messages from
  uniform digests;
- **SM-DSPR** (decisional second-preimage resistance): by deciding whether a target has a second
  preimage better than the trivial guess;
- **T-openPRE**: as SM-PRE, but the second stage may open targets, learning their hidden
  messages, and must invert one it did not open; this is the situation of the FORS secrets, of
  which signatures reveal some;
- **PRF**: by telling a keyed function from a random function;
- **ITSR** (interleaved target subset resilience): with a new randomizer, public key and message
  whose digest is covered by the digests of the signing queries, so that a FORS signature for it
  would reveal no new secret; the message of ITSR is the byte string that the digest hashes,
  which for Bonsai is the message with its context M';
- **S-TCR(Prop)**: as SM-TCR for the digit hash, where the challenge oracle picks the counter of
  each target by the signer's search, and the adversary needs another node and counter with the
  same digit hash.

| Notes | Here |
| --- | --- |
| D4, collection, DIST, tweak-disjoint oracles | `Collection`, `Member`, `Valid` |
| D5, SM-TCR | `smTcr`, `tcrAdvantage` |
| D6, SM-PRE | `smPre`, `preAdvantage` |
| D6 with uniform targets (A-PREU-H) | `smPreU`, `preUAdvantage` |
| D7, SM-UD | `smUd`, `udAdvantage` |
| D8, SM-DSPR | `smDspr`, `dsprAdvantage` |
| T-openPRE of [BH19], the notion of L7 | `openPre`, `openPreAdvantage` |
| D9, PRF | VCVio's `PRFScheme.prfAdvantage` |
| D10, ITSR | `itsr`, `itsrAdvantage` |
| D14, S-TCR(Prop) | `sTcr`, `sTcrAdvantage` |

`Valid` is checked at the end of the first stage, on all its queries: the challenge tweaks are
pairwise distinct (DIST), and none of them is the tweak of a collection query. An adversary that
violates it loses. The second stage receives the list of challenge queries in the order they were
made, with the answers where the notion draws them, and names a target by its index in that
list. The games put no cap on the number of targets; how many targets an adversary of T6-B uses
is a theorem about that adversary (the target counts: `CollisionTargetCounts.lean`,
`OpenPreTargetCounts.lean` and `WotsTargetCounts.lean` in `BonsaiProof/StandardModel/`).

**Bonsai.** The collection of Bonsai (`collection`) has the four roles F, G, H and T under one
public seed. Its tweak is the pair of the role and the address (`Tweak`), not the address alone: the
digit hash G and step 0 of chain 0 of F have the same address, and D4 forbids a tweak that is both a
challenge tweak and the tweak of a collection query (the row on the digit hash G in the table
of "Where Bonsai bends the roadmap", `fv/sphincs-roadmap.typ`). The hash separates the two
roles as the tweak does: G has the personalization `[WOT]` and F has none, so they are different
functions at the same address. The rows for Bonsai:

| Row | Notion | Member or scheme |
| --- | --- | --- |
| A-PRF-K | `prfAdvantage` | `prfK` |
| A-PRF-SEED | `prfAdvantage` | `prfSeed` |
| A-PRF-MSG, A-PRF-SIB | `prfAdvantage` | `prfPrf` (one key SK.prf for its two roles, `PrfRole`) |
| A-ITSR | `itsrAdvantage` | the digest D(I(·)) of the specification |
| A-UD-F | `udAdvantage` | `memberF` |
| A-TCR-F | `tcrAdvantage` | `memberF` |
| A-PRE-F | `preAdvantage` | `memberF` |
| A-TCR-H | `tcrAdvantage` | `memberH` |
| A-TCR-T18 | `tcrAdvantage` | `memberT 18` |
| A-TCR-T53 | `tcrAdvantage` | `memberT 53` |
| A-FORS-SK | `openPreAdvantage`; by L7, `3 · tcrAdvantage + dsprAdvantage` | `memberF` |
| A-STCR-G | `sTcrAdvantage` | `memberG`, `qualifies`, `smallest` |
| A-PREU-H | `preUAdvantage` | `memberH` |

What each row protects in the scheme:

- A-PRF-K: SK.seed and SK.prf, derived from K. A-PRF-SEED: the one-time and FORS secrets, F of
  SK.seed. A-PRF-MSG and A-PRF-SIB: the randomizer candidates and the derived siblings, both
  BLAKE2b keyed by SK.prf, under the personalizations `[RND]` and `[PRN]`. The input of `prfPrf`
  is the pair of the role (`PrfRole`: the randomizer or the derived sibling) and the bytes, so
  one PRF term covers both. The two roles are the whole domain: the assumption is about BLAKE2b
  keyed by SK.prf under the two personalizations with which the scheme calls it, and says
  nothing about that key under another personalization.
- A-ITSR: FORS coverage, for the digest D(I(·)) of a randomizer, a public key and a message with
  its context M'. `itsrOracle` draws uniform randomizers, at most 2^32, until the key mode
  accepts the position, as a regular signer grinds its randomizer; for a custody key it answers
  with the first. The notion ranges over all byte strings M', whether or not they encode a
  context and a message; two different pairs of a context of at most 255 bytes and a message
  give two different M' (`messageWithContext`), so a fresh pair is a fresh M'.
- A-UD-F, A-TCR-F, A-PRE-F: the chains (unrevealed chain values, chain-step collisions, chain
  values at signature positions) and, for A-TCR-F, the FORS leaves. A-TCR-H: Merkle collisions in
  FORS and XMSS trees. A-TCR-T18 and A-TCR-T53: the FORS public keys and the one-time public keys.
- A-FORS-SK: the unopened FORS secrets.
- A-STCR-G: a second node and counter with the digit set of a one-time key; the counter of each
  target is the signer's smallest qualifying counter (`smallest` with `qualifies`).
- A-PREU-H: paths through the pruned subtrees of a regular key. After the PRF hop a derived
  sibling is a uniform value, and a forged path that computes it from children below gives a
  preimage of a uniform target under H.

A-PRF-K, A-PRF-SIB and A-PREU-H have no counterpart in SPHINCS+ or SPHINCS+C.
-/

open OracleSpec OracleComp ENNReal

namespace BonsaiSpec.Security.Notions

/-! ## Collections (D4) -/

/-- **D4.** A collection of tweakable hash functions with public parameter `P`, tweak space `T`,
queries `Q` and digests `Y` (the legend of the module docstring). `eval p q` is the digest of the
query `q` under the public parameter `p`, and `tweak q` is its tweak.

`Q` already bundles the member, the tweak and the payload into one query. For example, in
Bonsai's `collection H`, `Query.F A X` carries the role F, the address `A` and the payload `X`.
Evaluating it under the public seed `S` calls `H.F S A X`, and its tweak is `(.F, A)`.

`tweak : Q → T` lets the game look at the tweak alone. `Query.F A X` and `Query.F A X'` are
different queries with the same tweak. The collection oracle records only `(.F, A)`, so that the
game can check whether that tweak is also a challenge tweak (`Valid`); it still uses the full
query to compute the digest. -/
structure Collection (P T Q Y : Type) where
  tweak : Q → T
  eval : P → Q → Y

/-- **D4.** A member of a collection: one tweakable hash function, with its own tweaks `A`, its
messages `X` and digests `Y`, under the public parameter `P` of the collection. `eval p a x` is
the digest of the message `x` under the tweak `a`, and `tweak a` is the tweak of `a` in the tweak
space `T` of the collection.

A notion attacks one member: its challenge queries are a tweak `a : A` and a message `x : X`, or a
tweak alone when the game draws the message, never a query `Q` of the collection. For example,
`memberH H` has `A = Address` and `X = Node × Node`, and `eval S A (L, R)` is `H.H S A L R`.
`tweak A = (.H, A)` places its tweak in the collection's tweak space `Tweak`. This is how `Valid`
compares the challenge tweaks of a member with the collection queries of all roles: a target
`(A, (L, R))` of `memberH H` has the tweak of the collection query `Query.H A L' R'`, and not that
of `Query.F A X`. -/
structure Member (P T A X Y : Type) where
  tweak : A → T
  eval : P → A → X → Y

variable {P T Q A X Y R : Type}

/-- **D4.** The condition on a first stage: the challenge tweaks are pairwise distinct (DIST), and
no challenge tweak is the tweak of a collection query. The experiments pass the tweaks of the
targets, sent into `T` by `Member.tweak`, as `challenge`, and the tweaks recorded by the
collection oracle as `collection`. -/
def Valid [DecidableEq T] (challenge collection : List T) : Bool :=
  decide (challenge.Nodup ∧ ∀ t ∈ challenge, t ∉ collection)

/-- The collection oracle at the public parameter `p`. It answers a query `q` with its digest
`C.eval p q`, and appends its tweak `C.tweak q` to the second component of the state, `coll`. The
first component, the record of the challenge oracle (the targets, of entries `L`), is unchanged.

For example, for Bonsai's `collection H` at the public seed `S`, the query `Query.F A X` is
answered with `(H.F S A X).run` and appends `(.F, A)`; the query `Query.F A X'` appends the same
tweak again. The first stage is then valid only if no target has the tweak `(.F, A)`, such as a
target `(A, x)` of SM-TCR for `memberF H`. -/
def collectionOracle {L : Type} (C : Collection P T Q Y) (p : P) :
    QueryImpl (Q →ₒ Y) (StateT (List L × List T) ProbComp) where
  toFun q := do
    modify fun s => (s.1, s.2 ++ [C.tweak q])
    return C.eval p q

/-- The oracles of a first stage, in the order of the oracle specification
`unifSpec + (chal + (Q →ₒ Y))`: uniform sampling, the challenge oracle `challenge` of the notion
(with oracle specification `chal`), and the collection oracle at `p`. All three run over the
state `(targets, coll)`: the record of the challenge oracle and the tweaks of the collection
queries. Uniform sampling leaves the state unchanged. -/
def stageOracles {ι : Type} {chal : OracleSpec ι} {L : Type}
    (challenge : QueryImpl chal (StateT (List L × List T) ProbComp)) (C : Collection P T Q Y)
    (p : P) : QueryImpl (unifSpec + (chal + (Q →ₒ Y))) (StateT (List L × List T) ProbComp) :=
  (QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (List L × List T) ProbComp) +
    (challenge + collectionOracle (L := L) C p)

/-- Appends an entry to the record of the challenge oracle, the first component of the state:
the entry becomes a target. -/
def record {L : Type} (entry : L) : StateT (List L × List T) ProbComp Unit :=
  modify fun s => (s.1 ++ [entry], s.2)

/-! ## SM-TCR (D5) -/

/-- An SM-TCR adversary. `choose` has no public parameter; it queries the challenge oracle on
pairs of a tweak and a message, and the collection oracle. `forge` receives the public parameter
and the targets, and names a target by its index and a message. -/
structure TcrAdversary (P Q A X Y : Type) where
  State : Type
  choose : OracleComp (unifSpec + ((A × X →ₒ Y) + (Q →ₒ Y))) State
  forge : List (A × X) → State → P → ProbComp (ℕ × X)

/-- The challenge oracle of SM-TCR. On a tweak `a` and a message `x` it answers with the digest
`m.eval p a x` and records `(a, x)` as a target. -/
def tcrChallenge (m : Member P T A X Y) (p : P) :
    QueryImpl (A × X →ₒ Y) (StateT (List (A × X) × List T) ProbComp) where
  toFun q := do
    record q
    return m.eval p q.1 q.2

/-- **D5, SM-TCR.** The adversary wins if it names a target `(a, x)` and a message `x' ≠ x` with
the same digest under the tweak `a`, and its first stage is valid.

For Bonsai, a target of A-TCR-H (`memberH`) is an honest node of a FORS or XMSS tree: its address
and the pair of its children; a win is another pair of children with the same parent. A target of
A-TCR-F (`memberF`) is a chain step or a FORS leaf: its address and its input. A target of
A-TCR-T18 (`memberT 18`) or A-TCR-T53 (`memberT 53`) is a FORS public key or a one-time public
key: its address and its 18 FORS roots or 53 chain ends. -/
def smTcr [SampleableType P] [DecidableEq T] [DecidableEq X] [DecidableEq Y]
    (C : Collection P T Q Y) (m : Member P T A X Y) (adv : TcrAdversary P Q A X Y) :
    ProbComp Bool := do
  let p ← $ᵗ P
  let (state, targets, coll) ← (simulateQ (stageOracles (tcrChallenge m p) C p) adv.choose).run
    ([], [])
  let (j, x') ← adv.forge targets state p
  return match targets[j]? with
    | none => false
    | some (a, x) => decide (x' ≠ x ∧ m.eval p a x' = m.eval p a x) &&
        Valid (targets.map fun t => m.tweak t.1) coll

/-- The SM-TCR advantage. -/
noncomputable def tcrAdvantage [SampleableType P] [DecidableEq T] [DecidableEq X] [DecidableEq Y]
    (C : Collection P T Q Y) (m : Member P T A X Y) (adv : TcrAdversary P Q A X Y) : ℝ≥0∞ :=
  Pr{let win ← smTcr C m adv}[win = true]

/-! ## SM-PRE (D6) -/

/-- An adversary of SM-PRE, SM-PRE with uniform targets and T-openPRE's first stage. `choose` has
no public parameter; it queries the challenge oracle on tweaks, and the collection oracle. `forge`
receives the public parameter and the targets, each a tweak and a digest, and names a target by
its index and a message. -/
structure PreAdversary (P Q A X Y : Type) where
  State : Type
  choose : OracleComp (unifSpec + ((A →ₒ Y) + (Q →ₒ Y))) State
  forge : List (A × Y) → State → P → ProbComp (ℕ × X)

/-- The challenge oracle of SM-PRE. On a tweak `a` it draws a hidden uniform message `x` and
answers with the digest `m.eval p a x`. The record keeps the tweak, the hidden message and the
digest; the second stage sees only the tweak and the digest. -/
def preChallenge [SampleableType X] (m : Member P T A X Y) (p : P) :
    QueryImpl (A →ₒ Y) (StateT (List (A × X × Y) × List T) ProbComp) where
  toFun a := do
    let x ← (($ᵗ X : ProbComp X) : StateT _ ProbComp X)
    record (a, x, m.eval p a x)
    return m.eval p a x

/-- **D6, SM-PRE.** The adversary wins if it names a target `(a, y)` and a message whose digest
under the tweak `a` is `y`, and its first stage is valid.

For Bonsai (A-PRE-F, `memberF`), a target is a step of a chain of a one-time key: its address and
the value after the step, computed from a hidden uniform value; a win is a value before the step
with that result. -/
def smPre [SampleableType P] [SampleableType X] [DecidableEq T] [DecidableEq Y]
    (C : Collection P T Q Y) (m : Member P T A X Y) (adv : PreAdversary P Q A X Y) :
    ProbComp Bool := do
  let p ← $ᵗ P
  let (state, targets, coll) ← (simulateQ (stageOracles (preChallenge m p) C p) adv.choose).run
    ([], [])
  let (j, x') ← adv.forge (targets.map fun t => (t.1, t.2.2)) state p
  return match targets[j]? with
    | none => false
    | some (a, _, y) => decide (m.eval p a x' = y) && Valid (targets.map fun t => m.tweak t.1) coll

/-- The SM-PRE advantage. -/
noncomputable def preAdvantage [SampleableType P] [SampleableType X] [DecidableEq T]
    [DecidableEq Y] (C : Collection P T Q Y) (m : Member P T A X Y)
    (adv : PreAdversary P Q A X Y) : ℝ≥0∞ :=
  Pr{let win ← smPre C m adv}[win = true]

/-- The challenge oracle of SM-PRE with uniform targets. On a tweak `a` it answers with a uniform
digest `y` and records `(a, y)`. There is no hidden message. -/
def preUChallenge [SampleableType Y] (_m : Member P T A X Y) :
    QueryImpl (A →ₒ Y) (StateT (List (A × Y) × List T) ProbComp) where
  toFun a := do
    let y ← (($ᵗ Y : ProbComp Y) : StateT _ ProbComp Y)
    record (a, y)
    return y

/-- **SM-PRE with uniform targets** (A-PREU-H). As SM-PRE, with each target a uniform digest
instead of the digest of a uniform message.

For Bonsai (A-PREU-H, `memberH`), a target is a derived sibling of a regular key: its address and
a uniform node, which is what the sibling is after the PRF hop. A win is a pair of children whose
parent under H at that address is the sibling, as a forged path through a pruned subtree
computes. -/
def smPreU [SampleableType P] [SampleableType Y] [DecidableEq T] [DecidableEq Y]
    (C : Collection P T Q Y) (m : Member P T A X Y) (adv : PreAdversary P Q A X Y) :
    ProbComp Bool := do
  let p ← $ᵗ P
  let (state, targets, coll) ← (simulateQ (stageOracles (preUChallenge m) C p) adv.choose).run
    ([], [])
  let (j, x') ← adv.forge targets state p
  return match targets[j]? with
    | none => false
    | some (a, y) => decide (m.eval p a x' = y) && Valid (targets.map fun t => m.tweak t.1) coll

/-- The advantage of SM-PRE with uniform targets. -/
noncomputable def preUAdvantage [SampleableType P] [SampleableType Y] [DecidableEq T]
    [DecidableEq Y] (C : Collection P T Q Y) (m : Member P T A X Y)
    (adv : PreAdversary P Q A X Y) : ℝ≥0∞ :=
  Pr{let win ← smPreU C m adv}[win = true]

/-! ## SM-UD (D7) -/

/-- An SM-UD adversary. `pick` has no public parameter; it queries the challenge oracle on
tweaks, and the collection oracle. `distinguish` receives the public parameter and the targets,
each a tweak and the answer to it, and outputs a bit. -/
structure UdAdversary (P Q A Y : Type) where
  State : Type
  pick : OracleComp (unifSpec + ((A →ₒ Y) + (Q →ₒ Y))) State
  distinguish : List (A × Y) → State → P → ProbComp Bool

/-- The challenge oracle of SM-UD. On a tweak `a`, in the real world (`real = true`) it answers
with the digest of a hidden uniform message under `a`, and in the ideal world with a uniform
digest. It records `(a, y)` for the answer `y`. -/
def udChallenge [SampleableType X] [SampleableType Y] (m : Member P T A X Y) (p : P)
    (real : Bool) : QueryImpl (A →ₒ Y) (StateT (List (A × Y) × List T) ProbComp) where
  toFun a := do
    let y ← ((if real then (fun x => m.eval p a x) <$> ($ᵗ X) else ($ᵗ Y) : ProbComp Y) :
      StateT _ ProbComp Y)
    record (a, y)
    return y

/-- **D7, SM-UD**, one world: the bit of the adversary, and its first stage is valid.

For Bonsai (A-UD-F, `memberF`), a target is a step of a chain of a one-time key: its address and
the value after the step, computed from a hidden uniform value in the real world and uniform in
the ideal world. -/
def smUd [SampleableType P] [SampleableType X] [SampleableType Y] [DecidableEq T]
    (C : Collection P T Q Y) (m : Member P T A X Y) (real : Bool) (adv : UdAdversary P Q A Y) :
    ProbComp Bool := do
  let p ← $ᵗ P
  let (state, targets, coll) ← (simulateQ (stageOracles (udChallenge m p real) C p) adv.pick).run
    ([], [])
  let bit ← adv.distinguish targets state p
  return bit && Valid (targets.map fun t => m.tweak t.1) coll

/-- The SM-UD advantage: the distance between the probabilities of output 1 in the two
worlds. -/
noncomputable def udAdvantage [SampleableType P] [SampleableType X] [SampleableType Y]
    [DecidableEq T] (C : Collection P T Q Y) (m : Member P T A X Y) (adv : UdAdversary P Q A Y) :
    ℝ≥0∞ :=
  𝒟[smUd C m true adv].boolDist 𝒟[smUd C m false adv]

/-! ## SM-DSPR (D8) -/

/-- An SM-DSPR adversary. `choose` is the first stage of SM-TCR. `decide` receives the public
parameter and the targets, and names a target by its index and a bit: whether the target has a
second preimage. -/
structure DsprAdversary (P Q A X Y : Type) where
  State : Type
  choose : OracleComp (unifSpec + ((A × X →ₒ Y) + (Q →ₒ Y))) State
  decide : List (A × X) → State → P → ProbComp (ℕ × Bool)

/-- **D8.** The predicate SP: the message `x` has a second preimage under the tweak `a`. -/
def SecondPreimage (m : Member P T A X Y) (p : P) (a : A) (x : X) : Prop :=
  ∃ x', x' ≠ x ∧ m.eval p a x' = m.eval p a x

open scoped Classical in
/-- **D8, SM-DSPR**, one experiment. The challenge oracle is that of SM-TCR (`tcrChallenge`).
With `trivial = false` it returns whether the bit of the adversary is SP of the target it names
(succ). With `trivial = true` it returns SP of that target (triv). Both require a valid first
stage.

For Bonsai, SM-DSPR enters through L7 for A-FORS-SK (`memberF`): a target is a FORS leaf, its
address and its secret. -/
noncomputable def smDspr [SampleableType P] [DecidableEq T] (C : Collection P T Q Y)
    (m : Member P T A X Y) (trivial : Bool) (adv : DsprAdversary P Q A X Y) : ProbComp Bool := do
  let p ← $ᵗ P
  let (state, targets, coll) ← (simulateQ (stageOracles (tcrChallenge m p) C p) adv.choose).run
    ([], [])
  let (j, b) ← adv.decide targets state p
  return match targets[j]? with
    | none => false
    | some (a, x) => (decide (SecondPreimage m p a x) == (trivial || b)) &&
        Valid (targets.map fun t => m.tweak t.1) coll

/-- The SM-DSPR advantage: `max 0 (succ − triv)`. -/
noncomputable def dsprAdvantage [SampleableType P] [DecidableEq T] (C : Collection P T Q Y)
    (m : Member P T A X Y) (adv : DsprAdversary P Q A X Y) : ℝ≥0∞ :=
  Pr{let win ← smDspr C m false adv}[win = true] - Pr{let win ← smDspr C m true adv}[win = true]

/-! ## T-openPRE (the notion of L7) -/

/-- A T-openPRE adversary. `choose` is the first stage of SM-PRE. `forge` receives the public
parameter and the targets, and may open targets: a query `i` is answered with the hidden message
of target `i`. It names a target by its index and a message. -/
structure OpenPreAdversary (P Q A X Y : Type) where
  State : Type
  choose : OracleComp (unifSpec + ((A →ₒ Y) + (Q →ₒ Y))) State
  forge : List (A × Y) → State → P → OracleComp (unifSpec + (ℕ →ₒ Option X)) (ℕ × X)

/-- The opening oracle: the hidden message of target `i`. It records the opened indices. -/
def openOracle (targets : List (A × X × Y)) :
    QueryImpl (ℕ →ₒ Option X) (StateT (List ℕ) ProbComp) where
  toFun i := do
    modify fun opened => opened ++ [i]
    return targets[i]?.map fun t => t.2.1

/-- **T-openPRE** ([BH19]; L7). As SM-PRE, except that the second stage may open targets. The
adversary wins if it names a target that it did not open and a message with the digest of that
target, and its first stage is valid.

For Bonsai (A-FORS-SK, `memberF`), a target is a FORS leaf: its address and the leaf F of a hidden
uniform FORS secret. Opening a target is a signature revealing that secret; a win inverts a leaf
whose secret no signature revealed. -/
def openPre [SampleableType P] [SampleableType X] [DecidableEq T] [DecidableEq Y]
    (C : Collection P T Q Y) (m : Member P T A X Y) (adv : OpenPreAdversary P Q A X Y) :
    ProbComp Bool := do
  let p ← $ᵗ P
  let (state, targets, coll) ← (simulateQ (stageOracles (preChallenge m p) C p) adv.choose).run
    ([], [])
  let ((j, x'), opened) ← (simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget
    (StateT (List ℕ) ProbComp) + openOracle targets)
    (adv.forge (targets.map fun t => (t.1, t.2.2)) state p)).run []
  return match targets[j]? with
    | none => false
    | some (a, _, y) => decide (j ∉ opened ∧ m.eval p a x' = y) &&
        Valid (targets.map fun t => m.tweak t.1) coll

/-- The T-openPRE advantage. -/
noncomputable def openPreAdvantage [SampleableType P] [SampleableType X] [DecidableEq T]
    [DecidableEq Y] (C : Collection P T Q Y) (m : Member P T A X Y)
    (adv : OpenPreAdversary P Q A X Y) : ℝ≥0∞ :=
  Pr{let win ← openPre C m adv}[win = true]

/-! ## S-TCR(Prop) (D14) -/

/-- An S-TCR(Prop) adversary, for a member whose messages are pairs of a message `X` and a
counter `R`. The challenge oracle answers a tweak and a message with a digest and a counter, or
with `none`. `forge` receives the public parameter and the targets, each with the counter of its
answer, and names a target by its index, a message and a counter. -/
structure STcrAdversary (P Q A X R Y : Type) where
  State : Type
  choose : OracleComp (unifSpec + ((A × X →ₒ Option (Y × R)) + (Q →ₒ Y))) State
  forge : List (A × X × Option R) → State → P → ProbComp (ℕ × X × R)

/-- The challenge oracle of S-TCR(Prop). On a tweak `a` and a message `x`, `search` selects a
counter `c` from the set of counters whose digest of `(x, c)` satisfies `prop`, or none; the
oracle answers with the digest and the counter. The record keeps the tweak, the message and the
selected counter. -/
def sTcrChallenge (m : Member P T A (X × R) Y) (prop : Y → Bool)
    (search : (R → Bool) → Option R) (p : P) :
    QueryImpl (A × X →ₒ Option (Y × R)) (StateT (List (A × X × Option R) × List T) ProbComp) where
  toFun q := do
    let c := search fun c => prop (m.eval p q.1 (q.2, c))
    record (q.1, q.2, c)
    return c.map fun c => (m.eval p q.1 (q.2, c), c)

/-- **D14, S-TCR(Prop).** The adversary wins if it names a target `(a, x)` with counter `c`, a
message `x' ≠ x` and a counter `c'` such that `(x', c')` and `(x, c)` have the same digest under
the tweak `a`, and its first stage is valid. A target without a counter cannot be named.

For Bonsai (A-STCR-G, `memberG` with `qualifies` and `smallest`), a target is a node signed by a
one-time key, by the position of the key, with its smallest qualifying counter; a win is another
node and a counter with the same digit hash, hence the same digits. -/
def sTcr [SampleableType P] [DecidableEq T] [DecidableEq X] [DecidableEq Y]
    (C : Collection P T Q Y) (m : Member P T A (X × R) Y) (prop : Y → Bool)
    (search : (R → Bool) → Option R) (adv : STcrAdversary P Q A X R Y) : ProbComp Bool := do
  let p ← $ᵗ P
  let (state, targets, coll) ←
    (simulateQ (stageOracles (sTcrChallenge m prop search p) C p) adv.choose).run ([], [])
  let (j, x', c') ← adv.forge targets state p
  return match targets[j]? with
    | some (a, x, some c) => decide (x' ≠ x ∧ m.eval p a (x', c') = m.eval p a (x, c)) &&
        Valid (targets.map fun t => m.tweak t.1) coll
    | _ => false

/-- The S-TCR(Prop) advantage. -/
noncomputable def sTcrAdvantage [SampleableType P] [DecidableEq T] [DecidableEq X] [DecidableEq Y]
    (C : Collection P T Q Y) (m : Member P T A (X × R) Y) (prop : Y → Bool)
    (search : (R → Bool) → Option R) (adv : STcrAdversary P Q A X R Y) : ℝ≥0∞ :=
  Pr{let win ← sTcr C m prop search adv}[win = true]

/-! ## Bonsai: the collection -/

open Scheme

/-- The four roles of the collection. -/
inductive Role where
  | F
  | G
  | H
  | T
  deriving DecidableEq, Repr

/-- The tweak of Bonsai's collection: the role and the address. The address alone is not a
tweak, because the digit hash G and step 0 of chain 0 of F share an address. -/
abbrev Tweak := Role × Address

/-- A query to the collection: a role, an address and the payload of that role. It is the type
`Q` of `collection`. -/
inductive Query where
  | F (A : Address) (X : Node)
  | G (A : Address) (V : Node) (c : UInt32)
  | H (A : Address) (L R : Node)
  | T (A : Address) (X : Array Node)

/-- The tweak of a query. -/
def Query.tweak : Query → Tweak
  | .F A _ => (.F, A)
  | .G A _ _ => (.G, A)
  | .H A _ _ => (.H, A)
  | .T A _ => (.T, A)

/-- The call of the specification that a query is, under the public seed `S`. -/
def Query.call (S : Node) : Query → Call
  | .F A X => .F S A X
  | .G A V c => .G S A V c
  | .H A L R => .H S A L R
  | .T A X => .T S A X

/-- The digest of a query under the public seed `S`: the 20-byte result of its call. -/
def Query.eval (H : Hashes Id) (S : Node) : Query → Node
  | .F A X => (H.F S A X).run
  | .G A V c => (H.G S A V c).run
  | .H A L R => (H.H S A L R).run
  | .T A X => (H.T S A X).run

/-- **D4 for Bonsai.** The collection of F, G, H and T under the public seed, for the hash
family `H`. -/
def collection (H : Hashes Id) : Collection Node Tweak Query Node where
  tweak := Query.tweak
  eval S q := q.eval H S

/-- The member F: tweaks are addresses, messages are nodes. Its tweak `A` is `(.F, A)` in
`Tweak`. -/
def memberF (H : Hashes Id) : Member Node Tweak Address Node Node where
  tweak A := (.F, A)
  eval S A X := (H.F S A X).run

/-- The member H: tweaks are addresses, messages are pairs of nodes, the children. Its tweak `A`
is `(.H, A)` in `Tweak`. -/
def memberH (H : Hashes Id) : Member Node Tweak Address (Node × Node) Node where
  tweak A := (.H, A)
  eval S A X := (H.H S A X.1 X.2).run

/-- The member T over `n` nodes: `memberT H 18` is T over the FORS roots and `memberT H 53` is T
over the chain ends. -/
def memberT (H : Hashes Id) (n : ℕ) : Member Node Tweak Address (Vector Node n) Node where
  tweak A := (.T, A)
  eval S A X := (H.T S A X.toArray).run

/-- The member G, the digit hash: its tweaks are the one-time keys, by the address of the digit
hash of the key at a position, and its messages are pairs of a node and a counter. Its tweak `p`
is `(.G, p.digitHash)`; step 0 of chain 0 of F has the same address and the tweak
`(.F, p.digitHash)`, a different tweak. -/
def memberG (H : Hashes Id) : Member Node Tweak Position (Node × UInt32) Node where
  tweak p := (.G, p.digitHash)
  eval S p X := (digitHash H S p X.1 X.2).run

/-- The counter search of the specification on a set of counters: the smallest counter of the
set, from 0 to 2^32 − 1. -/
def smallest (accept : UInt32 → Bool) : Option UInt32 :=
  ((smallestCounter (m := Id) fun c => pure (if accept c then some () else none)).run).map (·.1)

/-! ## Bonsai: the keyed functions (D9) -/

/-- **A-PRF-K.** BLAKE2b-512 keyed by the 40-byte secret K, without a personalization, as the
seed derivation calls it. The key is the bytes of K (`MasterKey.bytes`), as at the oracle point
`blake2bKey40`, not the type `MasterKey`. -/
def prfK (H : Hashes Id) : PRFScheme (Vector UInt8 40) Bytes Digest512 where
  keygen := $ᵗ Vector UInt8 40
  eval K input := (H.query (.blake2bKey40 K noPersonalization input)).run

/-- **A-PRF-SEED.** F with the key SK.seed in the message position; the input is the public seed
and the address. -/
def prfSeed (H : Hashes Id) : PRFScheme Node (Node × Address) Node where
  keygen := $ᵗ Node
  eval skSeed input := (H.F input.1 input.2 skSeed).run

/-- The two roles of the key SK.prf: the two calls of the specification that it keys, and the
only ones. -/
inductive PrfRole where
  /-- The randomizer candidates (`Call.randomizer`), with the personalization `[RND]`. -/
  | randomizer
  /-- The derived siblings (`Call.sibling`), with the personalization `[PRN]`. -/
  | sibling
  deriving DecidableEq, Repr

/-- The personalization of a role of SK.prf: `[RND]` for the randomizer and `[PRN]` for the
derived sibling. -/
def PrfRole.personalization : PrfRole → Vector UInt8 16
  | .randomizer => randomizerPersonalization
  | .sibling => siblingPersonalization

/-- **A-PRF-MSG and A-PRF-SIB.** BLAKE2b-512 keyed by the 20-byte secret SK.prf, in its two
roles. Its input is the pair of a role and the input bytes, and its value is the keyed hash of
the bytes under the personalization of the role (`PrfRole.personalization`), under the one key
SK.prf:

- the randomizer candidate `Hashes.randomizer skPrf S M' c` is the first 20 bytes of the value at
  `(.randomizer, S || M' || be32(c))`;
- the derived sibling `Hashes.sibling skPrf S A` is the first 20 bytes of the value at
  `(.sibling, S || A)`.

The domain has the two personalizations of these calls and no other, with arbitrary input
bytes. So the adversary of the PRF game evaluates the keyed function under `[RND]` and `[PRN]`
only, and the assumption is that BLAKE2b keyed by SK.prf is a pseudorandom function under these
two personalizations. It does not ask for pseudorandomness under any other personalization. -/
def prfPrf (H : Hashes Id) : PRFScheme Node (PrfRole × Bytes) Digest512 where
  keygen := $ᵗ Node
  eval skPrf input := (H.query (.blake2bKey20 skPrf input.1.personalization input.2)).run

/-! ## Bonsai: ITSR (D10) -/

/-- The digest D(I(·)) of a randomizer, a public key and a message with its context `M'`. -/
def digest (H : Hashes Id) (R : Node) (pk : PublicKey) (M' : Bytes) : Digest512 :=
  (messageDigest H R pk M').run

/-- `Covered D Ds`: the position of the digest `D` and, in each of the eighteen FORS trees, its
index are those of some digest of `Ds` with the same position. -/
def Covered (D : Digest512) (Ds : List Digest512) : Prop :=
  ∀ t : Fin forsTrees, ∃ D' ∈ Ds,
    positionJ D' = positionJ D ∧ (forsIndices D')[t] = (forsIndices D)[t]

instance (D : Digest512) (Ds : List Digest512) : Decidable (Covered D Ds) := by
  unfold Covered
  infer_instance

/-- The oracle of ITSR for a key of mode `mode`. On a public key and a message with its context
it draws uniform randomizers, at most 2^32, until the key mode accepts the position of the digest
(every position for a custody key, a live position for a regular key), and answers with the
accepted randomizer, or with `none`. It records the query with the accepted randomizer. -/
def itsrOracle (H : Hashes Id) (mode : Mode) :
    QueryImpl (PublicKey × Bytes →ₒ Option Node)
      (StateT (List (Node × PublicKey × Bytes)) ProbComp) where
  toFun q := do
    let found ← ((smallestCounter fun _ => do
      let R ← $ᵗ Node
      return if acceptsPosition mode (positionJ (digest H R q.1 q.2)) then some R else none :
        ProbComp (Option (UInt32 × Node))) : StateT _ ProbComp _)
    match found with
    | none => return none
    | some (_, R) =>
      modify fun log => log ++ [(R, q.1, q.2)]
      return some R

/-- **D10, ITSR**, for the digest of Bonsai and a key of mode `mode`. The adversary outputs a
randomizer, a public key and a message with its context. It wins if they are not an answered
query with its randomizer, and the digests of the answered queries cover their digest. -/
def itsr (H : Hashes Id) (mode : Mode)
    (adv : OracleComp (unifSpec + (PublicKey × Bytes →ₒ Option Node)) (Node × PublicKey × Bytes)) :
    ProbComp Bool := do
  let (out, log) ← (simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget
    (StateT (List (Node × PublicKey × Bytes)) ProbComp) + itsrOracle H mode) adv).run []
  return decide (out ∉ log ∧
    Covered (digest H out.1 out.2.1 out.2.2)
      (log.map fun (e : Node × PublicKey × Bytes) => digest H e.1 e.2.1 e.2.2))

/-- The ITSR advantage. -/
noncomputable def itsrAdvantage (H : Hashes Id) (mode : Mode)
    (adv : OracleComp (unifSpec + (PublicKey × Bytes →ₒ Option Node)) (Node × PublicKey × Bytes)) :
    ℝ≥0∞ :=
  Pr{let win ← itsr H mode adv}[win = true]

end BonsaiSpec.Security.Notions
