import BonsaiProof.Scheme.Sim
import VCVio.OracleComp.Constructions.SampleableType.Basic
import VCVio.OracleComp.QueryTracking.LoggingOracle.Core
import ToMathlib.Control.WriterT.Map

/-!
# T6-B: the standard-model experiment on messages with their contexts

The EU-CMA experiment for a fixed hash family `H : Hashes Id` and the signer and the verifier on
the message with its context M', and the form of it in which the hash family of the honest signer
is a parameter. Compositional finish.

Source: `fv/sphincs-roadmap.typ` (D1, T6-B).

**The scheme on M'.** The specification's `sign` and `verify` take a context and a message, form
the message with its context M' (`messageWithContext`, spec section 3), and then work on M'
alone: `signMessageWithContext` and `verifySignature`. The games and the reductions of T6-B are
about this inner scheme, whose message is the byte string M':

- `signMsg H sk M'` is the signature of `signMessageWithContext H sk M'`, or `none` for an
  exhausted counter search;
- `verifyMsg H pk M' sig` decodes the public key and the signature and runs `verifySignature`.

They range over all byte strings M', whether or not they encode a context and a message.
`BonsaiProof/StandardModel/ContextExperiment.lean` translates an adversary of the specification's
interface, with contexts, into an adversary of this file, and proves that the two experiments are
the same.

**The experiment.** `experiment H mode A` has every hash query answered by `H`: the key is
`keyGen H` of a uniform `K` and a uniform public seed, the adversary samples uniformly, evaluates
the four primitives of `H` at points of its choice and queries the signing oracle `signMsg H`, and
it wins if `verifyMsg H` accepts its output on an M' that was not a signing query.
`advantage H mode A` is the probability that it wins. This file does not import the oracle
declaration: `BonsaiProof/StandardModel/TableExperiment.lean` proves that the experiment of
`BonsaiSpec/Security/Games.lean` with the hash oracles answered by a table is this experiment for
the translated adversary.

**The signer's hash family as a parameter.** The game hops of the compositional finish change
how the honest signer computes its hashes and leave the adversary's hash queries and the final
verification with `H`. The games are therefore instances of three computations in a monad `m`
with a handler `unif` of uniform sampling:

- `forge unif H sgn pk A` runs the adversary on `pk` with its hash queries answered by `H` and its
  signing queries answered by `sgn` and logged, and checks its output with `verifyMsg H`;
- `attack unif H Hs A sk` is `forge` with the signing oracle `signMsg Hs sk`, for a hash family
  `Hs : Hashes m` of the signer;
- `seedsGame unif H Hs A k` computes `PK.root` from the seeds `k` with `Hs`, and then is `attack`.

`experiment_eq` writes the experiment as `attack` with the hash family `lifted H`, which is `H` in
the monad `ProbComp`.

**Lemmas.** The three computations commute with monad morphisms (`map_forge`, `map_attack`,
`map_seedsGame`): a morphism acts on the handler of uniform sampling and on the signer's hash
family. Two hash families that simulate each other on the honest computations
(`BonsaiProof.Scheme.Sim`) give the same `attack` and the same `seedsGame` (`Sim.attack_eq`,
`Sim.seedsGame_eq`). Key generation followed by `attack` is the seed derivations followed by
`seedsGame` (`keyGen_bind_attack`).
-/

open OracleSpec OracleComp ENNReal

namespace BonsaiProof.StandardModel

open BonsaiSpec.Scheme BonsaiProof.Scheme

/-! ## The scheme on the message with its context -/

section Msg

variable {m n : Type → Type} [Monad m] [Monad n]

/-- **The signer on the message with its context M'**: the signature of
`signMessageWithContext`, or `none` when a counter search is exhausted. The specification's
`sign` on a context of at most 255 bytes and a message is this signer on their M'. -/
def signMsg (H : Hashes m) (sk : SecretKey) (M' : Bytes) : m (Option Signature) := do
  return (← signMessageWithContext H sk M').map (·.signature)

/-- **The verifier on the message with its context M'**: it decodes the public key and the
signature and runs `verifySignature`. The specification's `verify` on a context of at most 255
bytes and a message is this verifier on their M'. -/
def verifyMsg (H : Hashes m) (pk M' sig : Bytes) : m Bool :=
  match PublicKey.decode pk, Signature.decode sig with
  | some pk, some sig => verifySignature H pk M' sig
  | _, _ => pure false

/-- A monad morphism acts on `signMsg` through the hash family. -/
@[simp] theorem map_signMsg [LawfulMonad m] [LawfulMonad n] (F : m →ᵐ n) (H : Hashes m)
    (sk : SecretKey) (M' : Bytes) : F (signMsg H sk M') = signMsg (H.map F) sk M' := by
  simp [signMsg]

/-- The specification's `sign` on a context and a message with the message with its context
`M'` is `signMsg` on `M'`, with `none` read as an exhausted counter search. -/
theorem sign_eq_signMsg [LawfulMonad m] (H : Hashes m) (sk : SecretKey) {ctx M M' : Bytes}
    (hM' : messageWithContext ctx M = some M') :
    sign H sk ctx M = (fun o : Option Signature =>
      match o with
      | some sig => Except.ok sig
      | none => Except.error SignError.counterExhausted) <$> signMsg H sk M' := by
  simp only [sign, signDetail, hM', signMsg, bind_pure_comp, Functor.map_map, map_bind]
  rw [map_eq_bind_pure_comp]
  refine bind_congr (m := m) fun o => ?_
  cases o <;> simp [Except.map]

/-- The specification's `sign` refuses a context without a message with its context. -/
theorem sign_of_none (H : Hashes m) [LawfulMonad m] (sk : SecretKey) {ctx M : Bytes}
    (hM' : messageWithContext ctx M = none) :
    sign H sk ctx M = pure (.error .contextTooLong) := by
  simp [sign, signDetail, hM', Except.map]

/-- The specification's `verify` on a context and a message with the message with its context
`M'` is `verifyMsg` on `M'`. -/
theorem verify_eq_verifyMsg (H : Hashes m) (pk sig : Bytes) {ctx M M' : Bytes}
    (hM' : messageWithContext ctx M = some M') :
    verify H pk ctx M sig = verifyMsg H pk M' sig := by
  simp only [verify, verifyMsg, hM']
  cases PublicKey.decode pk <;> cases Signature.decode sig <;> rfl

/-- The specification's `verify` rejects a context without a message with its context. -/
theorem verify_of_none (H : Hashes m) (pk sig : Bytes) {ctx M : Bytes}
    (hM' : messageWithContext ctx M = none) : verify H pk ctx M sig = pure false := by
  simp only [verify, hM']
  cases PublicKey.decode pk <;> rfl

/-- A signature that `verifyMsg` accepts decodes, with its public key, to a signature that
`verifySignature` accepts. -/
theorem verifyMsg_run_true (H : Hashes Id) (pk M' sig : Bytes)
    (hverify : (verifyMsg H pk M' sig).run = true) :
    ∃ pk' σ, PublicKey.decode pk = some pk' ∧ Signature.decode sig = some σ ∧
      (verifySignature H pk' M' σ).run = true := by
  unfold verifyMsg at hverify
  cases hpk : PublicKey.decode pk with
  | none => simp [hpk] at hverify
  | some pk' =>
    cases hsig : Signature.decode sig with
    | none => simp [hpk, hsig] at hverify
    | some σ => exact ⟨pk', σ, rfl, rfl, by simpa [hpk, hsig] using hverify⟩

end Msg

/-! ## The adversary -/

/-- The hash interface of the adversary: one query for each `Point`, answered in `Point.Out`. It
is the term of `BonsaiSpec.Security.Oracle.hashSpec`. -/
abbrev pointSpec : OracleSpec Point := Point.Out

/-- The signing oracle on messages with their contexts: a byte string M' is answered with
signature bytes, or with `none` for an exhausted counter search. -/
abbrev signSpec : OracleSpec Bytes := Bytes →ₒ Option Bytes

/-- An adversary against the scheme on messages with their contexts: from the public-key bytes it
outputs a byte string M' and signature bytes, using uniform sampling, the hash interface and the
signing oracle. -/
structure Adversary where
  main (pk : Bytes) : OracleComp ((unifSpec + pointSpec) + signSpec) (Bytes × Bytes)

/-- A signing query of the adversary. -/
def IsSignQ : (ℕ ⊕ Point) ⊕ Bytes → Prop
  | .inr _ => True
  | .inl _ => False

instance : DecidablePred IsSignQ := fun t =>
  match t with
  | .inl _ => isFalse id
  | .inr _ => isTrue trivial

section Games

variable {m : Type → Type} [Monad m]

/-- The hash interface answered by the hash family `H`. -/
def hashImpl (H : Hashes Id) : QueryImpl pointSpec m := ⟨fun point => pure (H.query point).run⟩

/-- The handler of the adversary's oracles in the monad `m`: uniform sampling is answered by
`unif`, a hash query by `H`, and a signing query by `sgn`. The signing queries and their answers
are logged. -/
def advImpl (unif : QueryImpl unifSpec m) (H : Hashes Id) (sgn : Bytes → m (Option Bytes)) :
    QueryImpl ((unifSpec + pointSpec) + signSpec) (WriterT (QueryLog signSpec) m) :=
  (unif + (hashImpl H : QueryImpl pointSpec m)).liftTarget (WriterT (QueryLog signSpec) m) +
    (⟨sgn⟩ : QueryImpl signSpec m).withLogging

/-- The run of the adversary on the public-key bytes `pk` against the signing oracle `sgn`, and
the check of its output: `verifyMsg H` accepts it and its M' was not a signing query. -/
def forge (unif : QueryImpl unifSpec m) (H : Hashes Id) (sgn : Bytes → m (Option Bytes))
    (pk : Bytes) (A : Adversary) : m Bool := do
  let ((M, sig), signed) ← (simulateQ (advImpl unif H sgn) (A.main pk)).run
  return (verifyMsg H pk M sig).run && !signed.wasQueried M

/-- The run of the adversary against the key `sk` and the check of its output. The signing oracle
is `signMsg` with the hash family `Hs` of the signer; the adversary's hash queries and the final
verification use `H`. -/
def attack (unif : QueryImpl unifSpec m) (H : Hashes Id) (Hs : Hashes m) (A : Adversary)
    (sk : SecretKey) : m Bool :=
  forge unif H (fun M => (·.map Signature.encode) <$> signMsg Hs sk M) sk.publicKey.encode A

/-- The game from the seeds `k`: `PK.root` is the root of the top tree computed with the hash
family `Hs` of the signer, and then the adversary attacks the key. -/
def seedsGame (unif : QueryImpl unifSpec m) (H : Hashes Id) (Hs : Hashes m) (A : Adversary)
    (k : Seeds) : m Bool := do
  let root ← xmssRoot Hs k 2 0
  attack unif H Hs A (keyOf k root)

end Games

/-! ## The experiment -/

/-- **The EU-CMA experiment in the standard model on messages with their contexts**, for the hash
family `H` and a key of mode `mode`. `K` (40 bytes) and the public seed `S` (20 bytes) are uniform
and independent, and the key is `keyGen H` of them. The adversary receives the public-key bytes,
samples uniformly, has its hash queries answered by `H`, and has a signing query `M`, a message
with its context, answered by `signMsg H` under the key, with the signature encoded. It wins if
`verifyMsg H` accepts its output under the public key and its M' was never a signing query. -/
def experiment (H : Hashes Id) (mode : Mode) (A : Adversary) : ProbComp Bool := do
  let K ← $ᵗ Vector UInt8 40
  let S ← $ᵗ Node
  let sk := (keyGen H ⟨K⟩ S mode).run
  let pk := sk.publicKey.encode
  let ((M, sig), signed) ← (simulateQ (advImpl (QueryImpl.id' unifSpec) H fun M =>
    pure (((signMsg H sk M).run).map Signature.encode)) (A.main pk)).run
  return (verifyMsg H pk M sig).run && !signed.wasQueried M

/-- The EU-CMA advantage against the hash family `H`: the probability that the adversary wins. -/
noncomputable def advantage (H : Hashes Id) (mode : Mode) (A : Adversary) : ℝ≥0∞ :=
  Pr{let win ← experiment H mode A}[win = true]

/-! ## Monad morphisms -/

section Natural

variable {m n : Type → Type} [Monad m] [Monad n] [LawfulMonad m] [LawfulMonad n]

/-- The hash family `H` in the monad `m`. -/
def lifted (H : Hashes Id) : Hashes m := H.map (MonadHom.pure m)

/-- A monad morphism leaves the hash family `H`. -/
theorem lifted_map (F : m →ᵐ n) (H : Hashes Id) : (lifted H : Hashes m).map F = lifted H := by
  simp [lifted, Hashes.map]

/-- A monad morphism acts on `forge` through the handler of uniform sampling and the signing
oracle. -/
theorem map_forge (F : m →ᵐ n) (unif : QueryImpl unifSpec m) (H : Hashes Id)
    (sgn : Bytes → m (Option Bytes)) (pk : Bytes) (A : Adversary) :
    F (forge unif H sgn pk A) = forge ⟨fun t => F (unif t)⟩ H (fun M => F (sgn M)) pk A := by
  have h := simulateQ_natural (advImpl unif H sgn) (WriterT.mapBaseAppendHom F) (A.main pk)
  have hi : (⟨fun t => WriterT.mapBaseAppendHom F (advImpl unif H sgn t)⟩ :
      QueryImpl ((unifSpec + pointSpec) + signSpec) (WriterT (QueryLog signSpec) n)) =
      advImpl ⟨fun t => F (unif t)⟩ H (fun M => F (sgn M)) := by
    ext t : 1
    apply WriterT.ext
    rcases t with (t | point) | M
    · simp [advImpl]
    · simp [advImpl, hashImpl]
    · simp [advImpl]
  rw [hi] at h
  simp only [forge, MonadHom.mmap_bind, MonadHom.mmap_pure]
  rw [← h]
  rfl

/-- A monad morphism acts on `attack` through the handler of uniform sampling and the signer's
hash family. -/
theorem map_attack (F : m →ᵐ n) (unif : QueryImpl unifSpec m) (H : Hashes Id) (Hs : Hashes m)
    (A : Adversary) (sk : SecretKey) :
    F (attack unif H Hs A sk) = attack ⟨fun t => F (unif t)⟩ H (Hs.map F) A sk := by
  simp only [attack, map_forge, MonadHom.mmap_map, map_signMsg]

/-- A monad morphism acts on `seedsGame` through the handler of uniform sampling and the signer's
hash family. -/
theorem map_seedsGame (F : m →ᵐ n) (unif : QueryImpl unifSpec m) (H : Hashes Id) (Hs : Hashes m)
    (A : Adversary) (k : Seeds) :
    F (seedsGame unif H Hs A k) = seedsGame ⟨fun t => F (unif t)⟩ H (Hs.map F) A k := by
  simp only [seedsGame, MonadHom.mmap_bind, map_xmssRoot, map_attack]

end Natural

/-- The experiment is `attack` on the generated key, with the hash family `H` of the signer. -/
theorem experiment_eq (H : Hashes Id) (mode : Mode) (A : Adversary) :
    experiment H mode A = (do
      let K ← $ᵗ Vector UInt8 40
      let S ← $ᵗ Node
      attack (QueryImpl.id' unifSpec) H (lifted H) A (keyGen H ⟨K⟩ S mode).run) := by
  have hs : ∀ (sk : SecretKey) (M : Bytes),
      (·.map Signature.encode) <$> signMsg (lifted H : Hashes ProbComp) sk M =
        pure (((signMsg H sk M).run).map Signature.encode) := fun sk M => by
    rw [lifted, ← map_signMsg, MonadHom.pure_apply, map_pure]
  simp only [experiment, attack, forge, hs]

/-! ## Hash families that simulate each other -/

section Sim

variable {m : Type → Type} [Monad m] {Hs Hs' : Hashes m} {k k' : Seeds}

/-- Hash families that simulate each other give the same signatures on a message with its
context. -/
theorem _root_.BonsaiProof.Scheme.Sim.signMsg_eq (h : Sim Hs Hs' k k') (root : Node)
    (M' : Bytes) : signMsg Hs' (keyOf k' root) M' = signMsg Hs (keyOf k root) M' := by
  simp only [signMsg, h.signMessageWithContext_eq]

/-- Hash families of the signer that simulate each other give the same attack on the key with
root `root`. -/
theorem _root_.BonsaiProof.Scheme.Sim.attack_eq (h : Sim Hs Hs' k k') (unif : QueryImpl unifSpec m)
    (H : Hashes Id) (A : Adversary) (root : Node) :
    attack unif H Hs' A (keyOf k' root) = attack unif H Hs A (keyOf k root) := by
  have hs : (fun M => (·.map Signature.encode) <$> signMsg Hs' (keyOf k' root) M) =
      fun M => (·.map Signature.encode) <$> signMsg Hs (keyOf k root) M :=
    funext fun M => congrArg _ (h.signMsg_eq root M)
  have hp : (keyOf k' root).publicKey = (keyOf k root).publicKey := by
    simp only [keyOf, SecretKey.publicKey, h.S]
  simp only [attack, hs, hp]

/-- Hash families of the signer that simulate each other give the same game from the seeds. -/
theorem _root_.BonsaiProof.Scheme.Sim.seedsGame_eq (h : Sim Hs Hs' k k')
    (unif : QueryImpl unifSpec m)
    (H : Hashes Id) (A : Adversary) :
    seedsGame unif H Hs' A k' = seedsGame unif H Hs A k := by
  simp only [seedsGame, h.xmssRoot_eq, h.attack_eq]

end Sim

/-- Key generation followed by the attack is the seed derivations followed by `seedsGame`. -/
theorem keyGen_bind_attack {m : Type → Type} [Monad m] [LawfulMonad m]
    (unif : QueryImpl unifSpec m) (H : Hashes Id) (Hs : Hashes m) (A : Adversary)
    (K : MasterKey) (S : Node) (mode : Mode) :
    keyGen Hs K S mode >>= attack unif H Hs A = (do
      let s ← deriveSeeds Hs K mode
      seedsGame unif H Hs A { mode, S, skSeed := s.1, skPrf := s.2 }) := by
  simp [keyGen, seedsGame, keyOf]

end BonsaiProof.StandardModel
