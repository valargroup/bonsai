import BonsaiProof.Compression.Simulator
import VCVio.OracleComp.QueryTracking.RandomOracle.Commute

/-!
# The games of the simulation bound

The definitions that the proof of the simulation bound shares: one experiment over honest hash
queries and the adversary's compression queries, and the handlers that turn it into the
compression experiment, into the experiment of the simulated adversary, and into the two games
between them.

- `xSpec`, `xExp`: the experiment after the sampling of `K` and `S`, with the hash evaluations of
  key generation, of the signing oracle and of the final verification as queries to the hash
  oracles (`embH`), and the compression queries of the adversary as queries to the compression
  oracles (`advX`).
- `rhoR`, `implR`: every honest hash is composed from compressions, and one lazily sampled
  compression function answers all compressions. This is the compression experiment.
- `sem`: a handler whose steps are programs over the table `tapeSpec`, run against a lazily
  sampled table.
- `progI`: an honest hash is one read of the table at its point, and a compression is a step of
  the simulator. This is the experiment of the simulated adversary.
- `progL`: `progI`, with a list of the table entries that the compression experiment samples
  during an honest hash and the simulator does not (`pts`): the chaining values inside a
  BLAKE2b hash, and for a BLAKE2s hash of two blocks the chaining value after its first block
  and the last 12 digest bytes.
- `progE`: `progL` with these entries sampled at the honest hash. `fill` samples the listed
  entries of a state of `progL`.
- `viewR`: the table of the compression function that a table of `progE` stands for.
- `Bad`: the table has two chains with one chaining value, an own answer of the simulator at a
  query that extends or completes a chain, or a hash entry at a point that is not good
  (`GoodPt`).
- `midCount`, `wtX`, `wtSX`, `GoodX`: the cost of a query of the experiment in sampled chaining
  values of BLAKE2b and of BLAKE2s, and the condition on its points.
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

/-! ## Handlers over the table -/

/-- An entry of the table. -/
abbrev TapePt := tapeSpec.Domain

/-- The table entry of the simulator's own answer at a compression query. -/
abbrev ownPt (x : Security.Compression.Query) : TapePt := .inr (.inl x)

/-- The table entry of the chaining value of a chain. -/
abbrev midPt (c : ChainPt) : TapePt := .inr (.inr (.inl c))

/-- The table entry of the last 12 digest bytes of a point of BLAKE2s. -/
abbrev tailPt (p : TailPt) : TapePt := .inr (.inr (.inr p))

/-- The semantics of a handler whose steps are programs over the table: uniform sampling passes
through, and a step runs against the lazily sampled table. -/
noncomputable def sem {σ : Type}
    (h : QueryImpl (Oracle.hashSpec + compSpec) (StateT σ (OracleComp tapeSpec))) :
    QueryImpl xSpec (StateT (σ × tapeSpec.QueryCache) ProbComp) :=
  ⟨fun t => match t with
    | .inl n => (liftM (liftM (unifSpec.query n) : ProbComp (unifSpec.Range n)) :
        StateT (σ × tapeSpec.QueryCache) ProbComp (unifSpec.Range n))
    | .inr t => StateT.mk fun st => do
      let r ← (simulateQ tapeSpec.randomOracle ((h t).run st.1)).run st.2
      pure (r.1.1, (r.1.2, r.2))⟩

/-- The handler of the experiment of the simulated adversary: an honest hash is the table entry
of its point, and a compression is a step of the simulator. -/
def progI : QueryImpl (Oracle.hashSpec + compSpec) (StateT SimCore (OracleComp tapeSpec)) :=
  ⟨fun t => match t with
    | .inl p => (liftM (tFin p) : StateT SimCore (OracleComp tapeSpec) p.Out)
    | .inr x => simStep x⟩

/-- The chains of the proper prefixes of the blocks `d`, from the start `kk`: the chaining values
inside a hash with these blocks. -/
def midPts (kk : StartB) (d : List (Vector UInt64 16)) : List TapePt :=
  (List.range (d.length - 1)).map fun i => midPt (kk, d.take (i + 1))

/-- The start of the chain of a point of BLAKE2b: its key length and its personalization. -/
def startOf : Point → StartB
  | .blake2s _ _ => (0, noPersonalization)
  | .blake2b person _ => (0, person)
  | .blake2bKey40 _ person _ => (40, person)
  | .blake2bKey20 _ person _ => (20, person)

/-- The table entries that the compression experiment samples during an honest hash at `p` and
that the simulator does not, at a point whose start is a start of the scheme: the chaining values
inside a BLAKE2b hash, and for a BLAKE2s hash of two blocks the chaining value after its first
block, which is the own answer at its compression, and the last 12 digest bytes of the point. -/
def pts : Point → List TapePt
  | .blake2s person msg =>
    if person ∈ startsS then
      match (blocks #[] msg : List (Vector UInt32 16)) with
      | [b, _] => [ownPt (.blake2s (firstQ (person, b))), tailPt (person, msg)]
      | _ => []
    else []
  | .blake2b person msg =>
    if (0, person) ∈ startsB then midPts (0, person) (blocks #[] msg) else []
  | .blake2bKey40 key person msg =>
    if (40, person) ∈ startsB then midPts (40, person) (blocks key.toArray msg) else []
  | .blake2bKey20 key person msg =>
    if (20, person) ∈ startsB then midPts (20, person) (blocks key.toArray msg) else []

/-- The state of the two games between the experiments: the core of the simulator and the list of
the table entries that are still to sample. -/
abbrev GCore := SimCore × List TapePt

/-- The lazy game: `progI`, where an honest hash also lists the entries of `pts`. -/
def progL : QueryImpl (Oracle.hashSpec + compSpec) (StateT GCore (OracleComp tapeSpec)) :=
  ⟨fun t => match t with
    | .inl p => StateT.mk fun st => do
      let r ← tFin p
      pure (r, (st.1, st.2 ++ pts p))
    | .inr x => StateT.mk fun st => do
      let r ← (simStep x).run st.1
      pure (r.1, (r.2, st.2))⟩

/-- The eager game: `progL`, where an honest hash samples the entries of `pts` instead of listing
them. -/
def progE : QueryImpl (Oracle.hashSpec + compSpec) (StateT GCore (OracleComp tapeSpec)) :=
  ⟨fun t => match t with
    | .inl p => StateT.mk fun st => do
      tapeSpec.queryAll (pts p)
      let r ← tFin p
      pure (r, st)
    | .inr x => StateT.mk fun st => do
      let r ← (simStep x).run st.1
      pure (r.1, (r.2, st.2))⟩

/-- Sampling the listed entries of a state of the lazy game. -/
noncomputable def fill (st : GCore × tapeSpec.QueryCache) :
    ProbComp (GCore × tapeSpec.QueryCache) := do
  let z ← (simulateQ tapeSpec.randomOracle (tapeSpec.queryAll st.1.2)).run st.2
  pure ((st.1.1, []), z.2)

/-! ## The compression function of a table -/

/-- The chaining value `h` is the end of the chain `ch` in the table `c`: the initial chaining
value of a start of the scheme for the empty chain, or the table entry of the chain. -/
def IsCV (c : tapeSpec.QueryCache) (ch : ChainPt) (h : Vector UInt64 8) : Prop :=
  (ch.2 = [] ∧ ch.1 ∈ startsB ∧ h = initB ch.1) ∨ c (midPt ch) = some h

/-- The compression `x` extends the chain `ch` by a block, or completes a message after it. -/
def Shape (ch : ChainPt) (x : Input UInt64) : Prop :=
  (x.f = false ∧ x.t = counter (bb UInt64 * (ch.2.length + 1))) ∨
    (x.f = true ∧
      ((decodeFinal ch.1.1 ch.2 x.m x.t).bind fun km => pointB ch.1.2 km.1 km.2).isSome)

/-- The chaining value `h` is the end of the chain `ch` of BLAKE2s in the table `c`: the own
answer of the table at the compression of its block, for a start of the scheme. -/
def IsCVs (c : tapeSpec.QueryCache) (ch : ChainS) (h : Vector UInt32 8) : Prop :=
  ch.1 ∈ startsS ∧ c (ownPt (.blake2s (firstQ ch))) = some h

open Classical in
/-- **The compression function of a table.** The answer at a final BLAKE2s compression at the end
of a chain of the table that completes a message is the BLAKE2s answer at that message, completed
with the last 12 digest bytes of the table; at every other BLAKE2s compression it is the own
answer. The answer at a BLAKE2b compression at the end of a chain of the table is the chaining
value of the longer chain, or the BLAKE2b answer at the message that it completes; at every other
compression it is the own answer. -/
noncomputable def viewR (c : tapeSpec.QueryCache) : compSpec.QueryCache := QueryCache.ofFn fun x =>
  match x with
  | Security.Compression.Query.blake2s x =>
    if h : ∃ ch, IsCVs c ch x.h then
      let ch := Classical.choose h
      if x.f = true then
        match decodeFinal 0 [ch.2] x.m x.t with
        | some km =>
          (c (.inl (.blake2s ch.1 km.2))).bind fun r =>
            (c (tailPt (ch.1, km.2))).map fun v => joinS (r, v)
        | none => c (ownPt (.blake2s x))
      else c (ownPt (.blake2s x))
    else c (ownPt (.blake2s x))
  | Security.Compression.Query.blake2b x =>
    if h : ∃ ch, IsCV c ch x.h then
      let ch := Classical.choose h
      if x.f = true then
        match (decodeFinal ch.1.1 ch.2 x.m x.t).bind fun km => pointB ch.1.2 km.1 km.2 with
        | some p => (c (.inl p)).map fun r => wordsOf UInt64 (outBytes p r)
        | none => c (ownPt (.blake2b x))
      else if x.t = counter (bb UInt64 * (ch.2.length + 1)) then c (midPt (ch.1, ch.2 ++ [x.m]))
      else c (ownPt (.blake2b x))
    else c (ownPt (.blake2b x))

/-! ## The bad event -/

/-- The point is one that the simulator serves: its start is a start of the scheme, and a point
of BLAKE2s has two blocks. -/
def GoodPt : Point → Prop
  | .blake2s person msg =>
    person ∈ startsS ∧ ∃ b m₂, (blocks #[] msg : List (Vector UInt32 16)) = [b, m₂]
  | .blake2b person _ => (0, person) ∈ startsB
  | .blake2bKey40 _ person _ => (40, person) ∈ startsB
  | .blake2bKey20 _ person _ => (20, person) ∈ startsB

/-- **The bad event** of a table: two chains of BLAKE2b with one chaining value; an own answer of
the simulator at a BLAKE2b compression that extends or completes a chain of the table; a hash
entry at a point that is not good; two chains of BLAKE2s with one chaining value; or an own
answer of the simulator at a final BLAKE2s compression that completes a chain of the table. -/
def Bad (c : tapeSpec.QueryCache) : Prop :=
  (∃ ch₁ ch₂ v, ch₁ ≠ ch₂ ∧ IsCV c ch₁ v ∧ IsCV c ch₂ v) ∨
  (∃ x ch, c (ownPt (.blake2b x)) ≠ none ∧ IsCV c ch x.h ∧ Shape ch x) ∨
  (∃ p, c (.inl p) ≠ none ∧ ¬ GoodPt p) ∨
  (∃ ch₁ ch₂ v, ch₁ ≠ ch₂ ∧ IsCVs c ch₁ v ∧ IsCVs c ch₂ v) ∨
  (∃ x ch, x.f = true ∧ c (ownPt (.blake2s x)) ≠ none ∧ IsCVs c ch x.h ∧
    (decodeFinal 0 [ch.2] x.m x.t).isSome)

/-! ## Costs -/

/-- The number of chaining values inside the hash at a point of BLAKE2b: one less than the number
of its blocks. -/
def midCount : Point → ℕ
  | .blake2s _ _ => 0
  | .blake2b _ msg => (blocks #[] msg : List (Vector UInt64 16)).length - 1
  | .blake2bKey40 key _ msg => (blocks key.toArray msg : List (Vector UInt64 16)).length - 1
  | .blake2bKey20 key _ msg => (blocks key.toArray msg : List (Vector UInt64 16)).length - 1

/-- The cost of a query of the idealized experiment in chaining values of BLAKE2b: those inside
a hash. -/
def wtH : Games.gameSpec.Domain → ℕ
  | .inl _ => 0
  | .inr p => midCount p

/-- The cost of a query of the idealized experiment in chaining values of BLAKE2s: one for a
hash of BLAKE2s. -/
def wtSH : Games.gameSpec.Domain → ℕ
  | .inr (.blake2s _ _) => 1
  | _ => 0

/-- The condition on a query of the idealized experiment: its point is good. -/
def GoodH : Games.gameSpec.Domain → Prop
  | .inr p => GoodPt p
  | _ => True

/-- The cost of a query of the experiment of the proof in chaining values of BLAKE2b: the
chaining values inside an honest hash, and one for a BLAKE2b compression of the adversary. -/
def wtX : xSpec.Domain → ℕ
  | .inr (.inl p) => midCount p
  | .inr (.inr (.blake2b _)) => 1
  | _ => 0

/-- The cost of a query of the experiment of the proof in chaining values of BLAKE2s: one for an
honest hash of BLAKE2s, and one for a BLAKE2s compression of the adversary. -/
def wtSX : xSpec.Domain → ℕ
  | .inr (.inl (.blake2s _ _)) => 1
  | .inr (.inr (.blake2s _)) => 1
  | _ => 0

/-- The condition on a query of the experiment of the proof: the point of an honest hash is
good. -/
def GoodX : xSpec.Domain → Prop
  | .inr (.inl p) => GoodPt p
  | _ => True

end BonsaiProof.Compression
