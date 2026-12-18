import BonsaiSpec.Security.Games
import BonsaiSpec.Security.Assumptions

/-!
# Statements

The release statements (the custody and regular bounds) and the other headline statements, as
`def … : Prop`.

This file says what the development claims. Each release theorem has as its type one of the
definitions here, or of `BonsaiSpec/Security/Compression.lean`, applied to explicit constants
(`BonsaiProof/Theorems.lean`). A reviewer reads the claim here and the constants in one line,
without opening a proof, and the claim cannot drift when a proof changes.

- `securityBits` is the security parameter, 160.
- `Bound mode c c₀ η` is the EU-CMA bound for a key mode, with the constants `c`, `c₀` and the
  lower-order term `η` as parameters.
- `LowerOrder mode η` is the condition on `η`: at most `2^-160` up to `2^160` hash queries.
- `SecurityLevel mode c c₀ η` is both, for finite constants `c` and `c₀`: the mode has security
  level `160 − log₂ c`. `CustodyBound` and `RegularBound` are its two instances.
- `Complete mode` is completeness of the specification, for arbitrary hash functions.

The constants are parameters, not definitions of this file. A release theorem states
`CustodyBound c c₀ η` at the values that the proof establishes, so the definitions here do not
change when the values do.

**The security claim.** The experiment is single-key EU-CMA at the byte level in the random-oracle
model (`BonsaiSpec/Security/Games.lean`, `BonsaiSpec/Security/Oracle.lean`). An adversary's cost `q`
is its number of hash queries, repeated ones included, together with those that verify its forgery,
and `qs` is its number of signing queries with a valid context, one of at most 255 bytes, within the
signing budget of the mode (`signingBudget` in `BonsaiSpec/Security/Assumptions.lean`: `2^21`
regular, `2^28` custody). A signing query with a longer context is refused and is free: the signer
answers it without hashing, and the answer is the same for every key. The claim is that the
advantage is at most `c · q / 2^160` up to a lower-order term: a forger that succeeds with
probability close to 1 needs about `2^160 / c` hash queries, so the key mode has a security level of
`160 − log₂ c` bits, against the 160-bit target of the specification.

**The security parameter.** The number 160 is `securityBits = 8 · nodeBytes`, the bits of a
node: one hash query hits a given node with probability `2^-160`. `Bound` and `LowerOrder` are
written with `2 ^ securityBits`, and so is `BoundC` of `BonsaiSpec/Security/Compression.lean`. The
docstrings write 160, and so do the constants of the release theorems, which are numerals: the
summand `2/2^160` of `c` is the number that the proof reaches.

**Reading a release statement.** `CustodyBound c c₀ η` says: for every adversary within the
resources, `advantage ≤ c · (q + c₀) / 2^160 + η q qs`, and `η q qs ≤ 2^-160` whenever
`q ≤ 2^160`. Its content is in the values of `c` and `c₀`:

- `c` and `c₀` have type `ℝ≥0`, so neither is infinite. `Bound` takes them in `ℝ≥0∞`, where
  `c = ⊤` makes the bound hold for every scheme.
- The bound says nothing once `c · (q + c₀) ≥ 2^160`, since an advantage is at most 1. A
  statement with `c · c₀ ≥ 2^160` is true of every scheme.
- `η` is an arbitrary function, and `LowerOrder` is the only condition on it. `Bound` alone, with
  `η` unconstrained, holds for every scheme (take `η = 1`), and so it is not a release
  statement.

**The release theorems** (`BonsaiProof/Theorems.lean`, each checked by `#release` in `Audit.lean`).
All have `c₀ = 0`, because the cost `q` counts the hash queries that verify the forgery (the
convention of `BonsaiSpec/Security/Games.lean`, which also says how the bounds apply to an adversary
that does not verify). The form keeps `c₀` for the compositional route: there the generic bounds
have the form `(q + 1) / 2^n`, with `q` the adversary's queries only, and give `c₀ = 1`
(`BonsaiProof/Numerics/CompositionalConstants.lean`). The four security theorems of the
random-oracle model:

| Theorem | Statement | `c` | `160 − log₂ c` |
| --- | --- | --- | --- |
| `custody_release` | `CustodyBound` | `33/8 + 1/2^160` | about 157.96 |
| `regular_release` | `RegularBound` | `11/2 + 1/2^160` | about 157.54 |
| `custody_release_shared` | `CustodyBound` | `17/8 + 1/2^160` | about 158.91 |
| `regular_release_shared` | `RegularBound` | `9/4 + 1/2^160` | about 158.83 |

**How the bounds are proven: two finishes.** Every proof runs one game sequence, the hops of T6
(`fv/sphincs-roadmap.typ`) with Bonsai's hops inserted. A hop is lost only on a bad event: a
collision of F, H or T at an honest node, a digit-hash match, a query keyed by K, SK.seed or SK.prf
(a guess of the key), a preimage of a hidden chain value, of an unrevealed FORS secret or of a
derived sibling, a digest covered by the revealed FORS secrets, or an exhausted counter search. The
two finishes in the random-oracle model, T8 and T9, sort these events into the same classes:

- the *target hits*: a fresh answer equals a value fixed before the adversary runs. These are a
  collision of F, H or T, the digit-hash match, the preimage of a derived sibling, and a
  randomizer of the signer that the adversary guessed (custody) or prepared before the signer
  accepted it (regular);
- the *hidden inputs*: a query whose input is a hidden chain value, an unrevealed FORS secret or
  SK.seed, or a query keyed by SK.prf. Each is a guess of a value that the adversary has not
  seen, and one bound of about `q / 2^160` covers them together, with the hop for K paid once;
- the *covered digests*: a forged digest covered by the revealed FORS secrets;
- the exhausted counter searches, which go to the lower-order term.

The finishes differ in how they bound the classes:

```
direct (T8)   each class → a ROM bound against all q queries      → sum
shared (T9)   target hits → one potential, each query charged once → + the other classes
```

- **Direct** (T8: `custody_release`, `regular_release`). Each class of events is bounded in the
  ROM on its own, against the full budget of `q` queries, and the bounds are added; the target
  hits are bounded kind by kind. In the ROM an honest value that the adversary has not seen is a
  fresh uniform string, the answer to every query is uniform, and the address in every input
  makes a query relevant to at most one honest target. So a query hits with probability about
  `2^-160`, a kind of event costs about `q / 2^160`, and `c` is about the number of kinds.
  Custody keys have `33/8 = 1 + 1 + 1 + 1 + 1/8`: the collisions of F, H and T, the digit-hash
  match, the guessed randomizers, the hidden inputs, the covered digests. Regular keys have
  `11/2 = 1 + 1 + 1 + 5/4 + 1 + 1/4`: the collisions, the digit-hash match, the preimage of a
  derived sibling, the accepted randomizers, the hidden inputs, the covered digests. Their signer
  searches its randomizers (about 512 candidates per signature), and the bound
  `q / (2^160 − (q + 2^32))` of that search is at most `5/4 · q / 2^160` wherever the whole bound
  is below 1.
- **Shared budget** (T9: `custody_release_shared`, `regular_release_shared`). The sum counts a
  query once for each kind of target hit, yet its one uniform answer hits a target in at most one
  way. This finish charges each query once across the target hits: one potential, which each
  query raises by its probability of a hit, bounds them together by `q / 2^160`. For a regular
  key this needs `q + 2^32 ≤ 2^159`: an accepted randomizer that the adversary prepared costs one
  of its first-stage queries and one of its digest queries, each charged at most `2^-160`. The
  other classes stay added: the hidden inputs (a query whose input is a hidden value can be the
  same query whose answer hits a target) and the covered digests. Custody keys have
  `17/8 = 1 + 1 + 1/8` and regular keys `9/4 = 1 + 1 + 1/4`: the target hits, the hidden inputs,
  the covered digests. For a regular key with `q + 2^32 > 2^159` the bound is at least 1. A
  provisional generic-attack estimate gives `c ≥ 1.93` for every bound of this form, so at most
  about 159.05 bits; `c ≤ 2` is a research target.

Two other statements bound the same events outside the random-oracle model:

- **Compression model** (`custody_releaseC`, `regular_releaseC`). BLAKE2 is built from two ideal
  compression functions and the cost is counted in compressions
  (`BonsaiSpec/Security/Compression.lean`). The proof is an event-level bound from the split of
  a win of T6: at the hash family of a uniform compression table, each event of the split is
  bounded against a lazily sampled compression function, and each compression query counts in
  at most two of the events. With the terms of second order and the covered digests,
  `c = 5/2` (custody) and `41/16` (regular), about 158.68 and 158.64 bits, with `c₀ = 0` and
  no lower-order term.
- **Compositional** (T6: `t6_custody`, `t6_regular`, not release statements). In place of the
  ROM, each event but the exhausted search is bounded by the advantage of an explicit adversary,
  built from the forger, against a notion of a tweakable hash (`BonsaiSpec/Security/Notions.lean`):
  an inequality between advantages for every hash family, with no random oracle (`StandardModel`). A
  number needs generic bounds for the notions (T7, deferred); classically they would give
  `c = 161/8` (custody) and `85/4` (regular) with `c₀ = 1`, about 155.67 and 155.59 bits. The
  compression model bounds the events directly: `c = 5/2` and `41/16` (`custody_releaseC`,
  `regular_releaseC`). The value of T6 is its shape: the modular statement of the literature,
  for every hash family that meets the notions, and the one that carries over to quantum
  statements. A QROM statement is future work along this route: T6 with quantum generic
  bounds for the notions.

The numbers of the release theorems are upper bounds on the advantage of a forger against a
single key in the classical ROM; the best proven levels are about 158.91 bits (custody) and
158.83 bits (regular), and about 158.68 and 158.64 bits in the compression model.

**The lower-order term** of the four theorems is

- custody: `η q qs = 2 / 2^1496310 + q · qs / 2^512 + (q + qs)² / 2^513`;
- regular: `η q qs = 2 / 2^1496310 + (q + 2^32 qs)² / 2^512 + (q + 2^32 qs)² / 2^513`.

The first summand bounds the exhausted counter searches; the others are the terms of the 512-bit
first digest stage I, where a regular key tries up to `2^32` randomizers per signature. The summand
`1/2^160` of `c` accounts for the key-guess term `q / 2^320` of the hidden inputs, at most
`2^-160 · q / 2^160`. The release theorems `custody_releaseC` and `regular_releaseC` state the bounds
`5/2 · q / 2^160` and `41/16 · q / 2^160` in the compression model, with no lower-order term
(`BonsaiSpec/Security/Compression.lean`), and `completeness` states `Completeness`: seven release
theorems in all.

**Completeness.** `Complete mode` says that every signature that `sign` produces under a key of
`keyGen`, for a context of at most 255 bytes and a message, is accepted by `verify` under the
same context and message, at the byte level, for every deterministic hash family, not only
BLAKE2. Signing may end without a signature (an exhausted counter search); the statement is
about the signatures it does produce. A longer context is outside the statement: `sign` refuses
it, and `verify` rejects every signature under it. `Completeness` is both modes.

**The standard model.** `StandardModel mode bound` is the form of T6: for every hash family `H`
and every adversary, the advantage in the experiment of `BonsaiSpec/Security/Games.lean` with every
hash query answered by `H` (`advantageAt`) is at most `bound H A`. It is not a release statement: it
holds with `bound = 1`, and its content is the bound, a sum of advantages against the notions of
`BonsaiSpec/Security/Notions.lean` for explicit adversaries plus the probability of an exhausted
search. `t6_custody` and `t6_regular` in `BonsaiProof/Theorems.lean` state it.

The refinement statement for the Rust verifier, `VerifyRefines`, mentions extracted Rust code. It
and its theorem `verify_refines` are in `fv/Refinement/Theorems.lean`.

This file imports the oracle declaration through `BonsaiSpec/Security/Games.lean`. The
standard-model modules therefore do not import it (the ROM line of
`BonsaiSpec/Security/Oracle.lean`): the theorem `completeness` is stated in
`BonsaiProof/Theorems.lean`, from the completeness proof `verify_sign` of
`BonsaiProof/Scheme/Functional.lean`, which is below the ROM line.
-/

open ENNReal NNReal

namespace BonsaiSpec.Security.Statements

open Scheme Games

/-! ## Security -/

/-- The security parameter in bits: the bits of a node, `8 · 20 = 160`. The bounds are stated
relative to `2 ^ securityBits`, the number of values of a node. -/
def securityBits : ℕ := 8 * nodeBytes

/-- The EU-CMA bound for a key of mode `mode`. For every adversary of cost at most `q`
(`Adversary.QueryBound`: hash queries, including the verification of its output) that makes at
most `qs` signing queries with a valid context, one of at most 255 bytes, with `qs` within the
signing budget (`signingBudget`),

  advantage ≤ c · (q + c₀) / 2^160 + η q qs,

where `2^160` is `2 ^ securityBits`.

The premises are the signing budget and the adversary's resources, and nothing else
(`BonsaiSpec/Security/Assumptions.lean` lists everything that the statement assumes). -/
def Bound (mode : Mode) (c c₀ : ℝ≥0∞) (η : ℕ → ℕ → ℝ≥0∞) : Prop :=
  ∀ (A : Adversary) (q qs : ℕ), qs ≤ signingBudget mode → A.QueryBound q qs →
    advantage mode A ≤ c * (q + c₀) / 2 ^ securityBits + η q qs

/-- The lower-order term `η` is at most `2^-160` for up to `2^160` hash queries and every number
of signing queries within the budget, with 160 written as `securityBits`. -/
def LowerOrder (mode : Mode) (η : ℕ → ℕ → ℝ≥0∞) : Prop :=
  ∀ q qs : ℕ, q ≤ 2 ^ securityBits → qs ≤ signingBudget mode → η q qs ≤ 1 / 2 ^ securityBits

/-- A key of mode `mode` has security level `160 − log₂ c`: the bound holds
with finite constants `c`, `c₀` and a lower-order term `η` that is at most `2^-160`. -/
def SecurityLevel (mode : Mode) (c c₀ : ℝ≥0) (η : ℕ → ℕ → ℝ≥0∞) : Prop :=
  Bound mode c c₀ η ∧ LowerOrder mode η

/-- The custody release statement, at finite constants `c`, `c₀` and lower-order term `η`. -/
def CustodyBound (c c₀ : ℝ≥0) (η : ℕ → ℕ → ℝ≥0∞) : Prop := SecurityLevel .custody c c₀ η

/-- The regular release statement, at finite constants `c`, `c₀` and lower-order term `η`. -/
def RegularBound (c c₀ : ℝ≥0) (η : ℕ → ℕ → ℝ≥0∞) : Prop := SecurityLevel .regular c c₀ η

/-! ## Functional correctness -/

/-- Completeness for a key of mode `mode`, for arbitrary hash functions `H`: for every context
`ctx` of at most 255 bytes and every message `M`, every signature that `sign` produces under a
key from `keyGen` is accepted by `verify`, at the byte level, under the public key of that key
and the same context and message. Signing may end without a signature
(`.error .counterExhausted`); the statement is about the signatures it produces. -/
def Complete (mode : Mode) : Prop :=
  ∀ (H : Hashes Id) (K : MasterKey) (S : Node) (ctx M : Bytes) (sig : Signature),
    ctx.size ≤ maxContextBytes →
    let sk := (keyGen H K S mode).run
    (sign H sk ctx M).run = .ok sig → (verify H sk.publicKey.encode ctx M sig.encode).run = true

/-- Completeness in both key modes. -/
def Completeness : Prop := ∀ mode : Mode, Complete mode

/-! ## The standard model (T6) -/

section StandardModel

open OracleSpec OracleComp

/-- The hash oracles answered by the hash family `H`: the answer at a point is the value of its
primitive. -/
def tableOf (H : Hashes Id) : QueryImpl Oracle.hashSpec Id := ⟨fun point => H.query point⟩

/-- The EU-CMA advantage against a fixed hash family `H`, for a key of mode `mode`: the probability
that the adversary wins the experiment of `BonsaiSpec/Security/Games.lean` when uniform sampling is
passed on and every hash query, of key generation, of the signing oracle, of the adversary and of
the final verification, is answered by `H`. No random oracle is involved: `H` is an arbitrary
function. -/
noncomputable def advantageAt (H : Hashes Id) (mode : Mode) (A : Adversary) : ℝ≥0∞ :=
  Pr{let win ← simulateQ (unifFwdAnswerImpl (tableOf H)) (experiment mode A)}[win = true]

/-- **T6, the form of the statement.** For every hash family `H` and every adversary `A`, the
EU-CMA advantage against `H` is at most `bound H A`.

The content of a theorem of this form is its `bound`. In T6 it is a sum of advantages against the
notions of `BonsaiSpec/Security/Notions.lean`, each for an explicit adversary that is a function of
`H` and `A`, plus the probability of an exhausted counter search. The statement holds for every
scheme with `bound = 1`, and with adversaries that are only claimed to exist: a reader checks the
bound and the definitions of the adversaries in the line that states the theorem. -/
def StandardModel (mode : Mode) (bound : Hashes Id → Adversary → ℝ≥0∞) : Prop :=
  ∀ (H : Hashes Id) (A : Adversary), advantageAt H mode A ≤ bound H A

end StandardModel

end BonsaiSpec.Security.Statements
