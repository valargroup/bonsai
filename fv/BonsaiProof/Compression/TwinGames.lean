import BonsaiProof.Compression.IcmAssembly

/-!
# The run of an adversary under a table, with its compression queries

The run of the adversary `stdAdv g A` of T6-B in a game is the run of the compression adversary
`A` with its compression queries answered by the table `g`. This is the form in which the games
and the reductions of T6-B, at the hash family of a table, are programs with a compression
oracle.

- `compImpl unif cq sgn`: the handler of the oracles of a compression adversary in a monad:
  uniform sampling by `unif`, a compression query by `cq`, a signing query on a context and a
  message by `sgn`, logged.
- `forgeRunC`: the run of a compression adversary under `compImpl`, with its output and its log
  read on messages with their contexts.
- `map_forgeRunC`: a monad morphism acts on `forgeRunC` through the three handlers.
- `forgeRun_stdAdv`: the run of `stdAdv g A` in a game of T6-B is `forgeRunC` with the
  compression queries answered by `g`.
- `seedsRunC`, `map_seedsRunC`, `seedsRun_stdAdv`: the same for `seedsRun`, the run of the
  adversary against a key from its seeds, with the final verification in the monad.
- `hashesX`, `map_hashesX`: the hash family of honest hash queries of `xSpec` is, under the
  table `g`, the hash family of `g`.
- `answerX`, `evalAt_eq`, `avg_evalAt`: the average over the tables of an event of a program
  over `xSpec` is its probability with a lazily sampled compression function.
- `compression_map`, `hashesC`, `map_hashesC`: the hash family composed from compression
  queries of the program, for the final verification, is under the table `g` the hash family of
  `g`.
- `game0X`, `simulateQ_evalAt_game0X`, `avg_game0`: G0 of T6-B as a program with a compression
  oracle, and its average.
- `hop_key_of_lazy`: the hop for `K` follows from an inequality between the compression
  experiment and `game0X`, both with a lazily sampled compression function.
-/

open OracleSpec OracleComp ENNReal

namespace BonsaiProof.Compression

open BonsaiSpec BonsaiSpec.Scheme BonsaiSpec.Security BonsaiSpec.Security.Notions
  BonsaiProof.Scheme BonsaiProof.StandardModel

section Run

variable {m n : Type → Type} [Monad m] [Monad n]

/-- The handler of the oracles of a compression adversary in the monad `m`: uniform sampling is
answered by `unif`, a compression query by `cq`, and a signing query on a context and a message
by `sgn`. The signing queries and their answers are logged. -/
def compImpl (unif : QueryImpl unifSpec m) (cq : QueryImpl Security.Compression.compSpec m)
    (sgn : Bytes × Bytes → m (Except SignError Bytes)) :
    QueryImpl advSpecC (WriterT (QueryLog ctxSignSpec) m) :=
  (unif + cq).liftTarget (WriterT (QueryLog ctxSignSpec) m) +
    (⟨sgn⟩ : QueryImpl ctxSignSpec m).withLogging

/-- **The run of a compression adversary** on the public-key bytes `pk` against the signing
oracle `sgn` on messages with their contexts, with its compression queries answered by `cq`: its
output and its signing log, read on messages with their contexts. -/
def forgeRunC (unif : QueryImpl unifSpec m) (cq : QueryImpl Security.Compression.compSpec m)
    (sgn : Bytes → m (Option Bytes)) (pk : Bytes) (A : Security.Compression.Adversary) :
    m ((Bytes × Bytes) × QueryLog signSpec) :=
  (fun z => (msgOutput z.1, toMsgLog z.2)) <$>
    (simulateQ (compImpl unif cq (ctxSgn sgn)) (A.main pk)).run

variable [LawfulMonad m] [LawfulMonad n]

/-- A monad morphism acts on the signing oracle with contexts through the signing oracle. -/
theorem map_ctxSgn (F : m →ᵐ n) (sgn : Bytes → m (Option Bytes)) (q : Bytes × Bytes) :
    F (ctxSgn sgn q) = ctxSgn (fun M => F (sgn M)) q := by
  unfold ctxSgn
  cases messageWithContext q.1 q.2 <;> simp

/-- A monad morphism acts on `forgeRunC` through the handlers of uniform sampling, of the
compression queries and of the signing queries. -/
theorem map_forgeRunC (F : m →ᵐ n) (unif : QueryImpl unifSpec m)
    (cq : QueryImpl Security.Compression.compSpec m) (sgn : Bytes → m (Option Bytes)) (pk : Bytes)
    (A : Security.Compression.Adversary) :
    F (forgeRunC unif cq sgn pk A) =
      forgeRunC ⟨fun t => F (unif t)⟩ ⟨fun x => F (cq x)⟩ (fun M => F (sgn M)) pk A := by
  have h := simulateQ_natural (compImpl unif cq (ctxSgn sgn)) (WriterT.mapBaseAppendHom F)
    (A.main pk)
  have hi : (⟨fun t => WriterT.mapBaseAppendHom F (compImpl unif cq (ctxSgn sgn) t)⟩ :
      QueryImpl advSpecC (WriterT (QueryLog ctxSignSpec) n)) =
      compImpl ⟨fun t => F (unif t)⟩ ⟨fun x => F (cq x)⟩ (ctxSgn fun M => F (sgn M)) := by
    ext t : 1
    apply WriterT.ext
    rcases t with (t | x) | q
    · simp [compImpl]
    · simp [compImpl]
    · simp [compImpl, map_ctxSgn]
  rw [hi] at h
  simp only [forgeRunC, MonadHom.mmap_map]
  rw [← h]
  rfl

/-- **The run of the adversary of T6-B for the table `g`** against the signing oracle `sgn` is
the run of the compression adversary with its compression queries answered by `g`. -/
theorem forgeRun_stdAdv (unif : QueryImpl unifSpec m) (g : Table) (H : Hashes Id)
    (sgn : Bytes → m (Option Bytes)) (pk : Bytes) (A : Security.Compression.Adversary) :
    forgeRun unif H sgn pk (stdAdv g A) = forgeRunC unif ⟨fun x => pure (g x)⟩ sgn pk A := by
  have hc : ∀ {α : Type} (oa : OracleComp advSpecC α),
      simulateQ (ctxImpl unif H (ctxSgn sgn)) (simulateQ (fixImpl g) oa) =
        simulateQ (compImpl unif ⟨fun x => pure (g x)⟩ (ctxSgn sgn)) oa := fun oa => by
    rw [← QueryImpl.simulateQ_compose]
    congr 1
    ext t : 1
    apply WriterT.ext
    rcases t with (t | x) | q
    · simp [fixImpl, ctxImpl, compImpl]
    · simp [fixImpl, ctxImpl, compImpl]
    · simp [fixImpl, ctxImpl, compImpl]
  have hm : (stdAdv g A).main pk =
      msgOutput <$> simulateQ translate (simulateQ (fixImpl g) (A.main pk)) := rfl
  rw [forgeRun, hm, simulateQ_map, WriterT.run_map, run_translate, hc, forgeRunC, Functor.map_map]

/-! ## The game from the seeds -/

/-- A monad morphism acts on `verifyMsg` through the hash family. -/
theorem map_verifyMsg (F : m →ᵐ n) (H : Hashes m) (pk M' sig : Bytes) :
    F (verifyMsg H pk M' sig) = verifyMsg (H.map F) pk M' sig := by
  unfold verifyMsg
  cases PublicKey.decode pk <;> cases Signature.decode sig <;> simp

/-- **`seedsRun` for a compression adversary.** `PK.root` is computed from the seeds `k` with
the signer's hash family `Hs`, the adversary runs with its compression queries answered by `cq`
against `signMsg Hs` under the key, and its output is checked with `verifyMsg Hv`, for a hash
family `Hv` of the verifier in the monad. -/
def seedsRunC (unif : QueryImpl unifSpec m) (cq : QueryImpl Security.Compression.compSpec m)
    (Hv Hs : Hashes m) (A : Security.Compression.Adversary) (k : Seeds) : m Run := do
  let root ← xmssRoot Hs k 2 0
  let sk := keyOf k root
  let z ← forgeRunC unif cq (fun M => (·.map Signature.encode) <$> signMsg Hs sk M)
    sk.publicKey.encode A
  let valid ← verifyMsg Hv sk.publicKey.encode z.1.1 z.1.2
  return ⟨root, z.1.1, z.1.2, z.2, valid && !z.2.wasQueried z.1.1⟩

/-- A monad morphism acts on `seedsRunC` through the handlers and the two hash families. -/
theorem map_seedsRunC (F : m →ᵐ n) (unif : QueryImpl unifSpec m)
    (cq : QueryImpl Security.Compression.compSpec m) (Hv Hs : Hashes m)
    (A : Security.Compression.Adversary) (k : Seeds) :
    F (seedsRunC unif cq Hv Hs A k) =
      seedsRunC ⟨fun t => F (unif t)⟩ ⟨fun x => F (cq x)⟩ (Hv.map F) (Hs.map F) A k := by
  simp only [seedsRunC, MonadHom.mmap_bind, map_xmssRoot, map_forgeRunC, MonadHom.mmap_pure,
    MonadHom.mmap_map, map_signMsg, map_verifyMsg]

/-- **`seedsRun` of the adversary of T6-B for the table `g`** is `seedsRunC` with the compression
queries answered by `g` and the verifier's hash family that of `g`. -/
theorem seedsRun_stdAdv (unif : QueryImpl unifSpec m) (g : Table) (Hs : Hashes m)
    (A : Security.Compression.Adversary) (k : Seeds) :
    seedsRun unif (hashesAt g) Hs (stdAdv g A) k =
      seedsRunC unif ⟨fun x => pure (g x)⟩ (lifted (hashesAt g)) Hs A k := by
  have hv : ∀ pk M sig : Bytes, verifyMsg (lifted (hashesAt g) : Hashes m) pk M sig =
      pure (verifyMsg (hashesAt g) pk M sig).run := fun pk M sig => by
    rw [lifted, ← map_verifyMsg, MonadHom.pure_apply]
  simp only [seedsRun, seedsRunC, forgeRun_stdAdv, hv, pure_bind]

end Run

/-! ## The oracles of the proof -/

/-- The hash family whose evaluations are honest hash queries of `xSpec`. -/
def hashesX : Hashes (OracleComp xSpec) := ⟨fun p => honQ p⟩

/-- **Under the table `g`, the honest hash queries are the hash family of `g`.** -/
theorem map_hashesX (g : Table) : hashesX.map (simulateQ' (evalAt g)) = lifted (hashesAt g) := by
  rw [← map_compression_tableImpl]
  simp only [Hashes.map, hashesX]
  refine congrArg Hashes.mk (funext fun p => ?_)
  simp [evalAt, honQ, rhoR]

/-- The answers of the oracles of the proof under the table `g`: an honest hash is the value of
the hash family of `g`, and a compression is the entry of `g`. -/
def answerX (g : Table) : QueryImpl (Oracle.hashSpec + Security.Compression.compSpec) Id :=
  ⟨fun t => match t with
    | .inl p => (hashesAt g).query p
    | .inr x => g x⟩

/-- The handler `evalAt g` passes uniform sampling on and answers every other query by
`answerX g`. -/
theorem evalAt_eq (g : Table) : evalAt g = unifFwdAnswerImpl (answerX g) := by
  ext t : 1
  rcases t with n | p | x
  · simp [evalAt, rhoR, tableImpl, unifFwdAnswerImpl]
  · have h := congrArg (fun H : Hashes ProbComp => H.query p) (map_compression_tableImpl g)
    simp only [Hashes.map, lifted] at h
    simp only [evalAt, rhoR, QueryImpl.apply_compose, unifFwdAnswerImpl, answerX]
    exact h.trans (by simp; rfl)
  · simp [evalAt, rhoR, tableImpl, unifFwdAnswerImpl, answerX]

/-- The handler `evalAt g` leaves uniform sampling. -/
theorem simulateQ_evalAt_liftM (g : Table) {α : Type} (oa : ProbComp α) :
    simulateQ (evalAt g) (liftM oa : OracleComp xSpec α) = oa := by
  rw [evalAt_eq]
  exact simulateQ_unifFwdAnswerImpl_liftM _ oa

/-- **The average of an event of a program over the oracles of the proof** is its probability
under `implR`, from the empty table. -/
theorem avg_evalAt {α : Type} (oa : OracleComp xSpec α) (P : α → Prop) :
    avg (fun g => Pr{let x ← simulateQ (evalAt g) oa}[P x]) =
      Pr{let x ← (simulateQ implR oa).run' ∅}[P x] := by
  rw [← prEvent_table_bind]
  exact ((evalAt_average oa).prEvent_eq P).symm

/-- Uniform sampling with the oracles of the proof. -/
def unifX : QueryImpl unifSpec (OracleComp xSpec) := ⟨fun n => liftM (xSpec.query (.inl n))⟩

/-- A compression query with the oracles of the proof. -/
def compX : QueryImpl Security.Compression.compSpec (OracleComp xSpec) :=
  ⟨fun x => liftM (xSpec.query (.inr (.inr x)))⟩

theorem evalAt_unifX (g : Table) :
    (⟨fun t => simulateQ' (evalAt g) (unifX t)⟩ : QueryImpl unifSpec ProbComp) =
      QueryImpl.id' unifSpec := by
  ext t : 1
  simp [unifX, evalAt_eq, unifFwdAnswerImpl]

theorem evalAt_compX (g : Table) :
    (⟨fun x => simulateQ' (evalAt g) (compX x)⟩ :
      QueryImpl Security.Compression.compSpec ProbComp) = ⟨fun x => pure (g x)⟩ := by
  ext x : 1
  simp [compX, evalAt_eq, unifFwdAnswerImpl, answerX]
  rfl

/-! ## The verifier's hash family -/

section Compose

variable {m n : Type → Type} [Monad m] [Monad n]

/-- A monad morphism acts on the composed primitives through the compression queries. -/
theorem compression_map (F : m →ᵐ n) (Cm : HasQuery Security.Compression.compSpec m)
    (Cn : HasQuery Security.Compression.compSpec n) (h : ∀ x, F (Cm.query x) = Cn.query x) :
    (@Hashes.compression m _ Cm).map F = @Hashes.compression n _ Cn := by
  have hS : ∀ (nn : ℕ) (key person msg : Array UInt8),
      F (Security.Compression.hashWith (@Security.Compression.compressS m Cm) nn key person msg) =
        Security.Compression.hashWith (@Security.Compression.compressS n Cn) nn key person msg :=
    fun nn key person msg => by
      rw [hashWith_map]
      exact congrArg (fun C => Security.Compression.hashWith C nn key person msg)
        (funext fun x => h (.blake2s x))
  have hB : ∀ (nn : ℕ) (key person msg : Array UInt8),
      F (Security.Compression.hashWith (@Security.Compression.compressB m Cm) nn key person msg) =
        Security.Compression.hashWith (@Security.Compression.compressB n Cn) nn key person msg :=
    fun nn key person msg => by
      rw [hashWith_map]
      exact congrArg (fun C => Security.Compression.hashWith C nn key person msg)
        (funext fun x => h (.blake2b x))
  simp only [Hashes.map, Hashes.compression]
  refine congrArg Hashes.mk (funext fun point => ?_)
  cases point with
  | blake2s person input => simp only [MonadHom.mmap_bind, MonadHom.mmap_pure, hS]
  | blake2b person input => exact hB _ _ _ _
  | blake2bKey40 key person input => exact hB _ _ _ _
  | blake2bKey20 key person input => exact hB _ _ _ _

end Compose

/-- The hash family composed from compression queries of the program: the hashes of the final
verification, whose compressions are the adversary's cost. -/
def hashesC : Hashes (OracleComp xSpec) := @Hashes.compression _ _ ⟨fun x => compX x⟩

/-- **Under the table `g`, the composed hash family is the hash family of `g`.** -/
theorem map_hashesC (g : Table) : hashesC.map (simulateQ' (evalAt g)) = lifted (hashesAt g) := by
  refine (compression_map (simulateQ' (evalAt g)) ⟨fun x => compX x⟩ ⟨fun x => pure (g x)⟩
    fun x => congrArg (fun q : QueryImpl Security.Compression.compSpec ProbComp => q x)
      (evalAt_compX g)).trans ?_
  exact (compression_map (MonadHom.pure ProbComp) (tableQuery g) ⟨fun x => pure (g x)⟩
    fun _ => rfl).symm

/-! ## G0 with a compression oracle -/

/-- **G0 as a program with a compression oracle.** The public seed, SK.seed and SK.prf are
uniform; the signer hashes by honest hash queries, and the adversary and the final verification
query compressions. -/
def game0X (mode : Mode) (A : Security.Compression.Adversary) : OracleComp xSpec Bool := do
  let S ← liftM ($ᵗ Node : ProbComp Node)
  let skSeed ← liftM ($ᵗ Node : ProbComp Node)
  let skPrf ← liftM ($ᵗ Node : ProbComp Node)
  Run.win <$> seedsRunC unifX compX hashesC hashesX A { mode, S, skSeed, skPrf }

/-- Under the table `g`, `game0X` is G0 of T6-B at the hash family of `g`. -/
theorem simulateQ_evalAt_game0X (g : Table) (mode : Mode) (A : Security.Compression.Adversary) :
    simulateQ (evalAt g) (game0X mode A) = game0 (hashesAt g) mode (stdAdv g A) := by
  simp only [game0X, game0, simulateQ_bind, simulateQ_evalAt_liftM, simulateQ_map]
  refine bind_congr fun S => bind_congr fun skSeed => bind_congr fun skPrf => ?_
  rw [← simulateQ'_apply, map_seedsRunC, map_hashesX, map_hashesC, evalAt_unifX, evalAt_compX,
    ← seedsRun_stdAdv, seedsGame_eq_map]

/-- **The average of G0 over the tables** is the probability that `game0X` returns `true` with a
lazily sampled compression function. -/
theorem avg_game0 (mode : Mode) (A : Security.Compression.Adversary) :
    avg (fun g => prTrue (game0 (hashesAt g) mode (stdAdv g A))) =
      prTrue ((simulateQ implR (game0X mode A)).run' ∅) := by
  rw [prTrue, ← avg_evalAt]
  exact avg_congr fun g => by rw [prTrue, simulateQ_evalAt_game0X]

/-- **The hop for `K` as a statement about two experiments with a compression oracle.** If the
compression advantage is at most the probability that `game0X` returns `true` with a lazily
sampled compression function, plus `ε`, then the hop `Hops.key` holds with the bound `ε`. -/
theorem hop_key_of_lazy {mode : Mode} {A : Security.Compression.Adversary} {ε : ℝ≥0∞}
    (h : Security.Compression.advantage mode A ≤
      prTrue ((simulateQ implR (game0X mode A)).run' ∅) + ε) :
    avg (fun g => prTrue ((prfK (hashesAt g)).prfRealExperiment
        (redK (hashesAt g) mode (stdAdv g A)))) ≤
      avg (fun g => prTrue (PRFScheme.prfIdealExperiment
        (redK (hashesAt g) mode (stdAdv g A)))) + ε := by
  have e1 : avg (fun g => prTrue ((prfK (hashesAt g)).prfRealExperiment
      (redK (hashesAt g) mode (stdAdv g A)))) = Security.Compression.advantage mode A := by
    rw [advantage_eq_avg]
    exact avg_congr fun g => by rw [prTrue, prfRealExperiment_redK]; rfl
  have e2 : avg (fun g => prTrue (PRFScheme.prfIdealExperiment
      (redK (hashesAt g) mode (stdAdv g A)))) =
      prTrue ((simulateQ implR (game0X mode A)).run' ∅) := by
    rw [← avg_game0]
    exact avg_congr fun g => by
      rw [prTrue, prTrue, prfIdealExperiment_redK,
        (game0F_evalDistEq _ mode _).prEvent_eq (· = true)]
  rw [e1, e2]
  exact h

end BonsaiProof.Compression
