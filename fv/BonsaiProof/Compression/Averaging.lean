import BonsaiProof.Compression.CompressionEnd
import BonsaiProof.StandardModel.TableExperiment
import VCVio.OracleComp.QueryTracking.RandomOracle.DependentTable

/-!
# The compression experiment as an average over compression tables

The lazily sampled compression functions of `BonsaiSpec/Security/Compression.lean` are a uniform
table sampled first, and under a fixed table the compression experiment is the experiment of
`BonsaiSpec/Security/Games.lean` against a fixed hash family.

- `Table`: a compression table, an answer for every compression query; `$ᵗ Table` is uniform.
- `hashesAt g`: the hash family composed from the table `g`.
- `fixAdv g A`: the adversary `A` with its compression queries answered by `g`.
- `Natural.simulateQ_compression_table`: a specification function with the composed primitives,
  under the table `g`, is the function with `hashesAt g`.
- `experiment_at`: under the table `g`, the compression experiment of `A` is the experiment of
  `fixAdv g A` with every hash query answered by `hashesAt g`.
- `advantage_eq_average`: the compression advantage is the probability that `fixAdv g A` wins
  against `hashesAt g`, for a uniform table `g`.
- `evalAt g`, `evalAt_average`: the same for every program over the oracles `xSpec` of the
  proof: its run under `implR` from the empty table is its run under a uniform table.
- `avg f`: the average of `f` over a uniform compression table; `prTrue`.
- `stdAdv g A`: the adversary of T6 for the table `g`; `advantage_eq_avg`: the compression
  advantage is the average standard-model advantage.
-/

open OracleSpec OracleComp ENNReal

namespace BonsaiProof.Compression

open BonsaiSpec BonsaiSpec.Scheme BonsaiSpec.Concrete.Blake2 BonsaiSpec.Security
  BonsaiSpec.Security.Compression BonsaiProof.Scheme BonsaiProof.StandardModel

/-! ## Tables -/

/-- A compression table: an answer for every compression query. -/
abbrev Table := (x : Security.Compression.Query) → x.Out

/-- An input of a compression function as its four fields. -/
def inputEquiv (W : Type) [Word W] :
    Input W ≃ Vector W 8 × Vector W 16 × Fin (2 ^ (2 * Word.w W)) × Bool where
  toFun x := (x.h, x.m, x.t, x.f)
  invFun y := ⟨y.1, y.2.1, y.2.2.1, y.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : Fintype (Input UInt32) := Fintype.ofEquiv _ (inputEquiv UInt32).symm

instance : Fintype (Input UInt64) := Fintype.ofEquiv _ (inputEquiv UInt64).symm

/-- A compression query as an input of BLAKE2s or of BLAKE2b. -/
def queryEquiv : Security.Compression.Query ≃ Input UInt32 ⊕ Input UInt64 where
  toFun
    | .blake2s x => .inl x
    | .blake2b x => .inr x
  invFun
    | .inl x => .blake2s x
    | .inr x => .blake2b x
  left_inv x := by cases x <;> rfl
  right_inv x := by cases x <;> rfl

instance : Fintype Security.Compression.Query := Fintype.ofEquiv _ queryEquiv.symm

instance : (x : Security.Compression.Query) → Fintype x.Out
  | .blake2s _ => inferInstanceAs (Fintype (Vector UInt32 8))
  | .blake2b _ => inferInstanceAs (Fintype (Vector UInt64 8))

instance : (x : Security.Compression.Query) → Nonempty x.Out
  | .blake2s _ => inferInstanceAs (Nonempty (Vector UInt32 8))
  | .blake2b _ => inferInstanceAs (Nonempty (Vector UInt64 8))

/-- Uniform sampling of a compression table. -/
noncomputable instance : SampleableType Table := SampleableType.piOfFintype _

/-! ## The hash family of a table -/

/-- The compression oracles answered by the table `g`, in `Id`. -/
@[reducible] def tableQuery (g : Table) : HasQuery compSpec Id := ⟨fun x => pure (g x)⟩

/-- **The hash family of a table**: the four primitives composed from the table `g`. -/
def hashesAt (g : Table) : Hashes Id := @Hashes.compression Id _ (tableQuery g)

/-- The handler of the compression experiment under the table `g`: uniform sampling is passed
on, and a compression query is answered by `g`. -/
def tableImpl (g : Table) : QueryImpl Security.Compression.gameSpec ProbComp :=
  unifFwdAnswerImpl (QueryImpl.ofFn g)

section Maps

variable {m n : Type → Type} [Monad m] [Monad n] [LawfulMonad m] [LawfulMonad n] {W : Type}
  [Word W]

omit [LawfulMonad m] [LawfulMonad n] in
/-- A monad morphism acts on the compression loop through the compression function. -/
theorem compressBlocksWith_map (F : m →ᵐ n) (C : Input W → m (Vector W 8)) (h : Vector W 8)
    (t tLast : ℕ) (d : List (Vector W 16)) :
    F (compressBlocksWith C h t tLast d) = compressBlocksWith (fun x => F (C x)) h t tLast d := by
  induction d generalizing h t with
  | nil => simp [compressBlocksWith]
  | cons di d ih =>
    cases d with
    | nil => simp [compressBlocksWith]
    | cons e es =>
      rw [compressBlocksWith.eq_3 _ _ _ _ _ _ (by simp),
        compressBlocksWith.eq_3 _ _ _ _ _ _ (by simp)]
      simp [ih]

omit [LawfulMonad m] [LawfulMonad n] in
/-- A monad morphism acts on `hashWith` through the compression function. -/
theorem hashWith_map (F : m →ᵐ n) (C : Input W → m (Vector W 8)) (nn : ℕ)
    (key person msg : Array UInt8) :
    F (hashWith C nn key person msg) = hashWith (fun x => F (C x)) nn key person msg := by
  simp [hashWith, BLAKE2With, compressBlocksWith_map]

end Maps

/-- A compression of BLAKE2s under the table. -/
theorem simulateQ_tableImpl_compressS (g : Table) (x : Input UInt32) :
    simulateQ (tableImpl g) (compressS x : OracleComp Security.Compression.gameSpec _) =
      pure (g (.blake2s x)) := by
  simp [compressS, tableImpl, unifFwdAnswerImpl, HasQuery.query]
  rfl

/-- A compression of BLAKE2b under the table. -/
theorem simulateQ_tableImpl_compressB (g : Table) (x : Input UInt64) :
    simulateQ (tableImpl g) (compressB x : OracleComp Security.Compression.gameSpec _) =
      pure (g (.blake2b x)) := by
  simp [compressB, tableImpl, unifFwdAnswerImpl, HasQuery.query]
  rfl

/-- The handler of a table leaves uniform sampling. -/
theorem simulateQ_tableImpl_liftM (g : Table) {α : Type} (oa : ProbComp α) :
    simulateQ (tableImpl g) (liftM oa : OracleComp Security.Compression.gameSpec α) = oa :=
  simulateQ_unifFwdAnswerImpl_liftM _ oa

/-- **Under the table `g`, the composed primitives are the hash family of `g`.** -/
theorem map_compression_tableImpl (g : Table) :
    (Hashes.compression : Hashes (OracleComp Security.Compression.gameSpec)).map
      (simulateQ' (tableImpl g)) = lifted (hashesAt g) := by
  have hs : ∀ (nn : ℕ) (key person msg : Array UInt8),
      simulateQ (tableImpl g) (hashWith (m := OracleComp Security.Compression.gameSpec)
        compressS nn key person msg) =
        pure (hashWith (m := Id) (fun x => pure (g (.blake2s x))) nn key person msg).run :=
    fun nn key person msg => by
      rw [← simulateQ'_apply, hashWith_map]
      simp only [simulateQ_tableImpl_compressS]
      rw [← MonadHom.pure_apply, hashWith_map]
      rfl
  have hb : ∀ (nn : ℕ) (key person msg : Array UInt8),
      simulateQ (tableImpl g) (hashWith (m := OracleComp Security.Compression.gameSpec)
        compressB nn key person msg) =
        pure (hashWith (m := Id) (fun x => pure (g (.blake2b x))) nn key person msg).run :=
    fun nn key person msg => by
      rw [← simulateQ'_apply, hashWith_map]
      simp only [simulateQ_tableImpl_compressB]
      rw [← MonadHom.pure_apply, hashWith_map]
      rfl
  simp only [Hashes.map, lifted, hashesAt, Hashes.compression]
  refine congrArg Hashes.mk (funext fun point => ?_)
  cases point with
  | blake2s person input =>
    simp only [simulateQ_bind, simulateQ_pure, hs]
    rfl
  | blake2b person input => exact hb 64 #[] person.toArray input
  | blake2bKey40 key person input => exact hb 64 key.toArray person.toArray input
  | blake2bKey20 key person input => exact hb 64 key.toArray person.toArray input

/-- **Naturality for compression tables.** A specification function with the composed
primitives, with the compression oracles answered by the table `g`, returns the value of the
deterministic specification with the hash family of `g`. -/
theorem _root_.BonsaiProof.Scheme.Natural.simulateQ_compression_table {α : Type}
    {fn : (m : Type → Type) → [Monad m] → Hashes m → m α} (hfn : Natural fn) (g : Table) :
    simulateQ (tableImpl g) (fn (OracleComp Security.Compression.gameSpec) Hashes.compression) =
      pure (fn Id (hashesAt g)).run := by
  rw [← simulateQ'_apply, hfn.map_eq, map_compression_tableImpl, lifted, ← hfn.map_eq]
  rfl

/-! ## The adversary under a table -/

/-- The handler that answers the compression queries of an adversary by the table `g` and passes
uniform sampling and the signing queries on. -/
def fixImpl (g : Table) : QueryImpl advSpecC (OracleComp advSpecH) :=
  ⟨fun t => match t with
    | .inl (.inl n) => liftM (advSpecH.query (.inl (.inl n)))
    | .inl (.inr x) => pure (g x)
    | .inr M => liftM (advSpecH.query (.inr M))⟩

/-- **The adversary under the table `g`**: its compression queries are answered by `g`. It makes
no hash query. -/
def fixAdv (g : Table) (A : Security.Compression.Adversary) : Games.Adversary :=
  ⟨fun pk => simulateQ (fixImpl g) (A.main pk)⟩

/-- **The experiment under a table.** With the compression oracles answered by the table `g`,
the compression experiment of `A` is the experiment of `BonsaiSpec/Security/Games.lean` of the
adversary `fixAdv g A`, with every hash query answered by the hash family of `g`. -/
theorem experiment_at (g : Table) (mode : Mode) (A : Security.Compression.Adversary) :
    simulateQ (tableImpl g) (Security.Compression.experiment mode A) =
      simulateQ (unifFwdAnswerImpl (Statements.tableOf (hashesAt g)))
        (Games.experiment mode (fixAdv g A)) := by
  have hkL : ∀ K S, simulateQ (tableImpl g) (keyGen Hashes.compression ⟨K⟩ S mode) =
      pure (keyGen (hashesAt g) ⟨K⟩ S mode).run :=
    fun K S => (natural_keyGen ⟨K⟩ S mode).simulateQ_compression_table g
  have hkR : ∀ K S, simulateQ (unifFwdAnswerImpl (Statements.tableOf (hashesAt g)))
      (keyGen Hashes.oracle ⟨K⟩ S mode) = pure (keyGen (hashesAt g) ⟨K⟩ S mode).run :=
    fun K S => (natural_keyGen ⟨K⟩ S mode).simulateQ_oracle_table _
  have hvL : ∀ pk ctx M sig, simulateQ (tableImpl g) (verify Hashes.compression pk ctx M sig) =
      pure (verify (hashesAt g) pk ctx M sig).run :=
    fun pk ctx M sig => (natural_verify pk ctx M sig).simulateQ_compression_table g
  have hvR : ∀ pk ctx M sig, simulateQ (unifFwdAnswerImpl (Statements.tableOf (hashesAt g)))
      (verify Hashes.oracle pk ctx M sig) = pure (verify (hashesAt g) pk ctx M sig).run :=
    fun pk ctx M sig => (natural_verify pk ctx M sig).simulateQ_oracle_table _
  have hsL : ∀ sk (q : Bytes × Bytes),
      simulateQ (tableImpl g) (Security.Compression.signingOracle sk q) =
        pure (((sign (hashesAt g) sk q.1 q.2).run).map Signature.encode) := fun sk q => by
    have h : Security.Compression.signingOracle sk q =
        (·.map Signature.encode) <$> sign Hashes.compression sk q.1 q.2 := by
      simp [Security.Compression.signingOracle]
    rw [h]
    exact ((natural_sign sk q.1 q.2).map _).simulateQ_compression_table g
  have hsR : ∀ sk (q : Bytes × Bytes),
      simulateQ (unifFwdAnswerImpl (Statements.tableOf (hashesAt g)))
        (Games.signingOracle sk q) =
        pure (((sign (hashesAt g) sk q.1 q.2).run).map Signature.encode) := fun sk q => by
    have h : Games.signingOracle sk q =
        (·.map Signature.encode) <$> sign Hashes.oracle sk q.1 q.2 := by
      simp [Games.signingOracle]
    rw [h]
    exact ((natural_sign sk q.1 q.2).map _).simulateQ_oracle_table _
  have ha : ∀ (sk : SecretKey) (pk : Bytes),
      simulateQ (tableImpl g)
        (runWithLoggedOracle (Security.Compression.signingOracle sk) (A.main pk)) =
      simulateQ (unifFwdAnswerImpl (Statements.tableOf (hashesAt g)))
        (runWithLoggedOracle (Games.signingOracle sk) ((fixAdv g A).main pk)) := fun sk pk => by
    rw [runWithLoggedOracle_def, runWithLoggedOracle_def, fixAdv, ← QueryImpl.simulateQ_compose,
      QueryImpl.simulateQ_writerTMapBase_run, QueryImpl.simulateQ_writerTMapBase_run]
    congr 2
    ext t : 1
    apply WriterT.ext
    rcases t with (n | x) | q
    · simp [fixImpl, tableImpl, unifFwdAnswerImpl]
    · simp [fixImpl, tableImpl, unifFwdAnswerImpl]
      rfl
    · simp [fixImpl, hsL, hsR]
  simp only [Security.Compression.experiment, Games.experiment, simulateQ_bind,
    simulateQ_tableImpl_liftM, simulateQ_unifFwdAnswerImpl_liftM, simulateQ_pure, hkL, hkR, hvL,
    hvR, ha, pure_bind]

/-! ## The average -/

/-- **The compression advantage is an average over tables.** It is the probability that the
adversary `fixAdv g A` wins the experiment of `BonsaiSpec/Security/Games.lean` with every hash
query answered by the hash family of `g`, for a uniform compression table `g`. -/
theorem advantage_eq_average (mode : Mode) (A : Security.Compression.Adversary) :
    Security.Compression.advantage mode A = Pr{let win ← (do
      let g ← $ᵗ Table
      simulateQ (unifFwdAnswerImpl (Statements.tableOf (hashesAt g)))
        (Games.experiment mode (fixAdv g A)) : ProbComp Bool)}[win = true] := by
  unfold Security.Compression.advantage
  refine EvalDistEq.prEvent_eq ?_ _
  let : MeasurableSpace Bool := ⊤
  refine (EvalDistEq.of_evalDist_eq
    (evalDist_simulateQ_romImpl_run'_eq_completeTable (spec := compSpec)
      (Security.Compression.experiment mode A) ∅)).trans ?_
  refine EvalDistEq.bind_right _ fun g => ?_
  rw [completeTable_empty, ← experiment_at]
  exact EvalDistEq.rfl

/-- The handler of the oracles of the proof under the table `g`: an honest hash is composed from
the table, and a compression is answered by it. -/
def evalAt (g : Table) : QueryImpl xSpec ProbComp := tableImpl g ∘ₛ rhoR

/-- **A program over the oracles of the proof, averaged over tables.** Its run under `implR`
from the empty table has the output distribution of its run under a uniform table. -/
theorem evalAt_average {α : Type} (oa : OracleComp xSpec α) :
    (simulateQ implR oa).run' ∅ =ᵈ (do
      let g ← $ᵗ Table
      simulateQ (evalAt g) oa : ProbComp α) := by
  let : MeasurableSpace α := ⊤
  rw [← simulateQ_romImpl_rhoR]
  refine (EvalDistEq.of_evalDist_eq
    (evalDist_simulateQ_romImpl_run'_eq_completeTable (spec := compSpec)
      (simulateQ rhoR oa) ∅)).trans ?_
  refine EvalDistEq.bind_right _ fun g => ?_
  rw [completeTable_empty, evalAt, QueryImpl.simulateQ_compose]
  exact EvalDistEq.rfl

/-! ## Averages over tables -/

/-- The average of `f` over a uniform compression table. -/
noncomputable def avg (f : Table → ℝ≥0∞) : ℝ≥0∞ :=
  ∑' g, Pr{let z ← ($ᵗ Table : ProbComp Table)}[z = g] * f g

theorem avg_mono {f h : Table → ℝ≥0∞} (hfh : ∀ g, f g ≤ h g) : avg f ≤ avg h :=
  tsum_le_tsum fun g => mul_le_mul_right (hfh g) _

theorem avg_congr {f h : Table → ℝ≥0∞} (hfh : ∀ g, f g = h g) : avg f = avg h :=
  congrArg avg (funext hfh)

theorem avg_add (f h : Table → ℝ≥0∞) : avg (fun g => f g + h g) = avg f + avg h := by
  simp only [avg, mul_add]
  exact tsum_add

/-- An event after a uniform table is the average of the event. -/
theorem prEvent_table_bind {α : Type} (X : Table → ProbComp α) (P : α → Prop) :
    Pr{let x ← ($ᵗ Table : ProbComp Table) >>= X}[P x] = avg fun g => Pr{let x ← X g}[P x] :=
  prEvent_bind_eq_tsum _ _ _

/-- The probability that a computation returns `true`. -/
noncomputable abbrev prTrue (X : ProbComp Bool) : ℝ≥0∞ := Pr{let b ← X}[b = true]

/-- The adversary of T6 for the table `g`: the adversary under `g`, against the scheme on
messages with their contexts. -/
def stdAdv (g : Table) (A : Security.Compression.Adversary) : StandardModel.Adversary :=
  TableExperiment.toStandard (fixAdv g A)

/-- The compression advantage is the average standard-model advantage. -/
theorem advantage_eq_avg (mode : Mode) (A : Security.Compression.Adversary) :
    Security.Compression.advantage mode A =
      avg fun g => StandardModel.advantage (hashesAt g) mode (stdAdv g A) := by
  rw [advantage_eq_average, prEvent_table_bind]
  exact avg_congr fun g => (TableExperiment.advantage_eq_advantageAt _ mode _).symm

end BonsaiProof.Compression
