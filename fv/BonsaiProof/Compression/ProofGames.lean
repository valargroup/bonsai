import BonsaiProof.Compression.Simulator
import VCVio.OracleComp.QueryTracking.RandomOracle.Commute

/-!
# The experiment of the proof

One experiment over honest hash queries and the adversary's compression queries, and the
handler that turns it into the compression experiment.

- `xSpec`, `xExp`: the experiment after the sampling of `K` and `S`, with the hash evaluations of
  key generation, of the signing oracle and of the final verification as queries to the hash
  oracles (`embH`), and the compression queries of the adversary as queries to the compression
  oracles (`advX`).
- `rhoR`, `implR`: every honest hash is composed from compressions, and one lazily sampled
  compression function answers all compressions. This is the compression experiment.
- `GoodPt`: the points whose start is a start of the scheme; a good point of BLAKE2s has two
  blocks.
- `midCount`: the number of chaining values inside the hash at a point of BLAKE2b.
-/

open OracleSpec OracleComp ENNReal

namespace BonsaiProof.Compression

open BonsaiSpec BonsaiSpec.Scheme BonsaiSpec.Concrete.Blake2 BonsaiSpec.Security
  BonsaiSpec.Security.Compression

/-! ## The experiment -/

/-- The oracles of the experiment of the proof: uniform sampling, the hash oracles for the honest
parts, and the compression oracles for the adversary. -/
abbrev xSpec := unifSpec + (Oracle.hashSpec + compSpec)

/-- An honest hash evaluation: a query to the hash oracles. -/
def honQ (p : Point) : OracleComp xSpec p.Out := liftM (xSpec.query (.inr (.inl p)))

/-- The oracles of the idealized experiment inside `xSpec`. -/
def embH : QueryImpl Games.gameSpec (OracleComp xSpec) :=
  ⟨fun t => match t with
    | .inl n => liftM (xSpec.query (.inl n))
    | .inr p => honQ p⟩

/-- The signing oracle of the key `sk`, with its hash evaluations as queries to the hash
oracles. -/
def signX (sk : SecretKey) : QueryImpl Games.signSpec (OracleComp xSpec) :=
  ⟨fun query => simulateQ embH (Games.signingOracle sk query)⟩

/-- The oracles of a compression adversary inside `xSpec`, with the signing oracle. -/
def advX : QueryImpl advSpecC (OracleComp (xSpec + Games.signSpec)) :=
  ⟨fun t => match t with
    | .inl (.inl n) => liftM ((xSpec + Games.signSpec).query (.inl (.inl n)))
    | .inl (.inr x) => liftM ((xSpec + Games.signSpec).query (.inl (.inr (.inr x))))
    | .inr M => liftM ((xSpec + Games.signSpec).query (.inr M))⟩

/-- The experiment from a key: the adversary with the signing oracle, the verification of its
output, and the freshness check. -/
def xBody (A : Security.Compression.Adversary) (sk : SecretKey) : OracleComp xSpec Bool := do
  let pk := sk.publicKey.encode
  let ((ctx, M, sig), signed) ← runWithLoggedOracle (signX sk) (simulateQ advX (A.main pk))
  let valid ← simulateQ embH (verify Hashes.oracle pk ctx M sig)
  return valid && !signed.wasQueried (ctx, M)

/-- **The experiment of the proof**, after the sampling of `K` and `S`: key generation, then
`xBody` for its key. The public seed of the key is `S`. -/
def xExp (mode : Mode) (A : Security.Compression.Adversary) (K : Vector UInt8 40) (S : Node) :
    OracleComp xSpec Bool := do
  let sk ← simulateQ embH (keyGen Hashes.oracle ⟨K⟩ S mode)
  xBody A { sk with S := S }

/-! ## The compression experiment -/

/-- The honest hashes composed from compressions. -/
def rhoR : QueryImpl xSpec (OracleComp Security.Compression.gameSpec) :=
  ⟨fun t => match t with
    | .inl n => liftM (Security.Compression.gameSpec.query (.inl n))
    | .inr (.inl p) =>
      (Hashes.compression : Hashes (OracleComp Security.Compression.gameSpec)).query p
    | .inr (.inr x) => liftM (Security.Compression.gameSpec.query (.inr x))⟩

/-- The handler of the compression experiment: the honest hashes are composed from compressions,
and a lazily sampled compression function answers all compressions. -/
noncomputable def implR : QueryImpl xSpec (StateT compSpec.QueryCache ProbComp) :=
  compSpec.romImpl ∘ₛ rhoR

/-! ## The good points -/

/-- A good point: its start is a start of the scheme, and a point of BLAKE2s has two blocks. -/
def GoodPt : Point → Prop
  | .blake2s person msg =>
    person ∈ startsS ∧ ∃ b m₂, (blocks #[] msg : List (Vector UInt32 16)) = [b, m₂]
  | .blake2b person _ => (0, person) ∈ startsB
  | .blake2bKey40 _ person _ => (40, person) ∈ startsB
  | .blake2bKey20 _ person _ => (20, person) ∈ startsB

/-! ## Costs -/

/-- The number of chaining values inside the hash at a point of BLAKE2b: one less than the number
of its blocks. -/
def midCount : Point → ℕ
  | .blake2s _ _ => 0
  | .blake2b _ msg => (blocks #[] msg : List (Vector UInt64 16)).length - 1
  | .blake2bKey40 key _ msg => (blocks key.toArray msg : List (Vector UInt64 16)).length - 1
  | .blake2bKey20 key _ msg => (blocks key.toArray msg : List (Vector UInt64 16)).length - 1

end BonsaiProof.Compression
