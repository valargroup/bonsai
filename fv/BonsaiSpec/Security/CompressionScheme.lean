import BonsaiSpec.Scheme.Profile
import BonsaiSpec.Security.Compression

/-!
# The compression experiment of a byte-level scheme

The experiment and the statements of `BonsaiSpec/Security/Compression.lean`, for a signature
scheme given as a parameter. A `ByteScheme` packages the key type, algorithms
over the compression oracles and node bit width used by the experiment.
`ofProfile` derives all these fields from one profile. Both key modes use
the same package. The adversary, the
compression oracles, the signing-oracle interface and the cost predicates are those of
`BonsaiSpec/Security/Compression.lean`, unchanged.

- `ByteScheme`: the algorithms of a scheme, with keys, messages and signatures as bytes.
  Verification is a program over the compression functions alone, in every monad that
  answers compression queries: it cannot sample and cannot sign.
- `ByteScheme.experiment`, `ByteScheme.advantage`: single-key EU-CMA. The verification of the
  adversary's output is the last step of the adversary's program, so its compressions are
  the adversary's. It makes no signing query, so the log of the run is the adversary's.
- `ByteScheme.QueryBound`: the cost model of `Adversary.QueryBound`.
- `ByteScheme.BoundC`, `ByteScheme.SecurityLevelC`: the statements `BoundC` and
  `SecurityLevelC`, with the signing budget as a parameter and `2 ^ bits` of the scheme in
  place of `2 ^ 160`.
- `standard`: standard Bonsai. `standard.SecurityLevelC mode (signingBudget mode) c c₀ η` is
  `SecurityLevelC mode c c₀ η`, the release statement of the compression model
  (`standard_securityLevelC_iff` in `BonsaiProof/Compression/StandardScheme.lean`).

`BonsaiSpec/Security/Lite.lean` declares Bonsai Lite as a second `ByteScheme`.
-/

open OracleSpec OracleComp ENNReal

namespace BonsaiSpec.Security.Compression

open Scheme

/-- A signature scheme at the byte level over the compression oracles. -/
structure ByteScheme where
  /-- The signing key. -/
  Key : Type
  /-- The bits of a node. The statements are relative to `2 ^ bits`. -/
  bits : ℕ
  /-- Key generation for a key mode, with its own sampling. -/
  keyGen : Mode → OracleComp gameSpec Key
  /-- The public-key bytes: the input of the adversary and of verification. -/
  publicKey : Key → Bytes
  /-- Signing of the context and the message. -/
  sign : Key → Bytes → Bytes → OracleComp gameSpec (Except SignError Bytes)
  /-- Verification of `(pk, ctx, M, sig)`. -/
  verify : {m : Type → Type} → [Monad m] → [HasQuery compSpec m] →
    Bytes → Bytes → Bytes → Bytes → m Bool

namespace ByteScheme

variable (P : ByteScheme)

/-- The signing oracle of the key `sk`, on the context `query.1` and the message `query.2`. -/
def signer (sk : P.Key) : QueryImpl Games.signSpec (OracleComp gameSpec) :=
  ⟨fun query => P.sign sk query.1 query.2⟩

/-- The adversary's program followed by the verification of its output `(ctx, M, sig)` under
`pk`. It returns whether the output verifies, with `(ctx, M)`. Its compression queries are the
adversary's cost. -/
def checked (A : Adversary) (pk : Bytes) :
    OracleComp (gameSpec + Games.signSpec) (Bool × Bytes × Bytes) := do
  let (ctx, M, sig) ← A.main pk
  let valid ← P.verify pk ctx M sig
  return (valid, ctx, M)

/-- The adversary wins when its output verifies and `(ctx, M)` is not in the signing log. -/
def win (z : (Bool × Bytes × Bytes) × QueryLog Games.signSpec) : Bool :=
  z.1.1 && !z.2.wasQueried z.1.2

/-- The EU-CMA experiment for a key of mode `mode`. It returns whether the adversary wins. -/
def experiment (mode : Mode) (A : Adversary) : OracleComp gameSpec Bool := do
  let sk ← P.keyGen mode
  return win (← runWithLoggedOracle (P.signer sk) (P.checked A (P.publicKey sk)))

/-- The EU-CMA advantage: the probability that the adversary wins when the compression oracles
are lazily sampled random oracles, starting from the empty table. -/
noncomputable def advantage (mode : Mode) (A : Adversary) : ℝ≥0∞ :=
  Pr{let b ← (simulateQ compSpec.romImpl (P.experiment mode A)).run' ∅}[b = true]

/-- `Adversary.QueryBound` for the scheme `P`: at most `q` compression queries, repeated ones
included, of the adversary followed by the verification of its output, at most `qs` signing
queries with a context of at most 255 bytes, and no signing query whose message with its
context has `2^64` bytes or more. -/
structure QueryBound (A : Adversary) (q qs : ℕ) : Prop where
  /-- At most `q` compression queries, including those that verify the output. -/
  comp : ∀ pk, IsQueryBoundP (P.checked A pk) (isCompQuery · = true) q
  /-- At most `qs` signing queries with a context of at most 255 bytes. -/
  sign : ∀ pk, IsQueryBoundP (A.main pk) (isSignQuery · = true) qs
  /-- No signing query whose message with its context M' has `2^64` bytes or more. -/
  signLength : ∀ pk, IsQueryBoundP (A.main pk) (isLongSignQuery · = true) 0

open NNReal in
/-- The EU-CMA bound for a key of mode `mode` at the signing budget `budget`. For every
adversary of cost at most `q` that makes at most `qs ≤ budget` signing queries with a valid
context,

  advantage ≤ c · (q + c₀) / 2^bits + η q qs. -/
def BoundC (mode : Mode) (budget : ℕ) (c c₀ : ℝ≥0∞) (η : ℕ → ℕ → ℝ≥0∞) : Prop :=
  ∀ (A : Adversary) (q qs : ℕ), qs ≤ budget → P.QueryBound A q qs →
    P.advantage mode A ≤ c * (q + c₀) / 2 ^ P.bits + η q qs

open NNReal in
/-- A key of mode `mode` has security level `bits − log₂ c` at the signing budget `budget`:
the bound holds with finite constants `c`, `c₀` and a lower-order term `η` that is at most
`2^-bits` up to `2^bits` compressions. The remarks of `BonsaiSpec/Security/Statements.lean` on
reading a release statement apply. -/
def SecurityLevelC (mode : Mode) (budget : ℕ) (c c₀ : ℝ≥0) (η : ℕ → ℕ → ℝ≥0∞) : Prop :=
  P.BoundC mode budget c c₀ η ∧
    ∀ q qs : ℕ, q ≤ 2 ^ P.bits → qs ≤ budget → η q qs ≤ 1 / 2 ^ P.bits

end ByteScheme

/-- The two hashes of the profile as BLAKE2 over the compression oracles: a 32-byte BLAKE2s
digest and a 64-byte BLAKE2b digest. -/
def hashes {m : Type → Type} [Monad m] [HasQuery compSpec m] : Profile.Hash m where
  s := hashWith compressS 32 #[]
  b := hashWith compressB 64

/-- Instantiate the byte experiment with a profile. The master key contains
two nodes and the public seed contains one, sampled independently. -/
def ofProfile (p : Profile) : ByteScheme where
  Key := p.Key
  bits := 8 * p.n
  keyGen mode := do
    let K ← $ᵗ p.Secret
    let S ← $ᵗ p.Value
    p.keyGen hashes mode K S
  publicKey sk := sk.public
  sign sk ctx M := p.sign hashes sk ctx M
  verify pk ctx M sig := p.verify hashes pk ctx M sig

/-- Standard Bonsai uses the typed signer and signature encoder of the
original experiment. Keeping this adapter makes the release theorem apply
directly, without assuming that the two implementations are equivalent. -/
def standard : ByteScheme where
  Key := SecretKey
  bits := Statements.securityBits
  keyGen mode := do
    let K ← $ᵗ Vector UInt8 40
    let S ← $ᵗ Node
    keyGen Hashes.compression ⟨K⟩ S mode
  publicKey sk := sk.publicKey.encode
  sign sk ctx M := do return (← sign Hashes.compression sk ctx M).map Signature.encode
  verify pk ctx M sig := Scheme.verify Hashes.compression pk ctx M sig

end BonsaiSpec.Security.Compression
