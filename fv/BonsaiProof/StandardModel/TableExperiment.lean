import BonsaiProof.StandardModel.Bridge
import BonsaiProof.StandardModel.ContextExperiment
import BonsaiSpec.Security.Statements

/-!
# T6-B: the standard-model experiment is the oracle experiment under a table

The experiment of `BonsaiSpec/Security/Games.lean` with every hash query answered by a table is
the standard-model experiment of `BonsaiProof/StandardModel/Experiment.lean` for the translated
adversary.

Source: `fv/sphincs-roadmap.typ` (D1, T6-B).

**The adversaries.** An adversary `A` of `BonsaiSpec/Security/Games.lean` is a program over
uniform sampling, the hash oracles and the signing oracle on pairs of a context and a message.

- `toCtx A` is the same program, as an adversary with contexts of
  `BonsaiProof/StandardModel/ContextExperiment.lean`.
- `toStandard A` is `A` against the scheme on messages with their contexts
  (`CtxAdversary.toMsg`): a signing query with a context of at most 255 bytes becomes a signing
  query on its M', a signing query with a longer context is refused without a query, and the
  output is read on M'. The adversaries of the bound of T6-B are built from `toStandard A`.

**The experiments agree.** `ctxExperiment_eq_simulateQ`: the standard-model experiment with
contexts for the hash family of a table `f` is the experiment of `BonsaiSpec/Security/Games.lean`
with uniform sampling passed on and every hash query answered by `f`. With `ctxExperiment_eq`,
`experiment_eq_simulateQ` is the same for the experiment on messages with their contexts and
`toStandard A`. Every hash family is the hash family of a table (`ofTable_tableOf`), so this
covers every `H : Hashes Id` (`experiment_eq_simulateQ_tableOf`).
`advantage_eq_prEvent_simulateQ` is the same for the advantage.

**Signing queries.** If `A` makes at most `qs` signing queries with a context of at most 255
bytes (`Games.Adversary.QueryBound`), then `toStandard A` makes at most `qs` signing queries
(`isQueryBoundP_toStandard`).

This file imports the oracle declaration, through `BonsaiSpec/Security/Games.lean`, because it
states a fact about `Games.experiment`. It uses no random oracle: every hash query is answered by
a fixed table.
-/

open OracleSpec OracleComp

namespace BonsaiProof.StandardModel.TableExperiment

open BonsaiSpec.Scheme BonsaiSpec.Security BonsaiSpec.Security.Oracle BonsaiSpec.Security.Games
  BonsaiProof.Scheme

/-- Every hash family is the hash family of its table. -/
theorem ofTable_tableOf (H : Hashes Id) : Hashes.ofTable (Statements.tableOf H) = H := rfl

/-- The hash family of a table evaluates a point to the entry of the table. -/
theorem query_ofTable (f : QueryImpl hashSpec Id) (point : Point) :
    (Hashes.ofTable f).query point = f point := by
  cases point <;> rfl

/-- The adversary of `BonsaiSpec/Security/Games.lean` as an adversary with contexts of the
standard-model experiment: the same program. -/
def toCtx (A : Games.Adversary) : CtxAdversary := ⟨A.main⟩

/-- **The adversary of `BonsaiSpec/Security/Games.lean` against the scheme on messages with
their contexts.** Its signing queries are translated: a pair `(ctx, M)` with a context of at most
255 bytes becomes a signing query on its M', and a pair with a longer context is answered with
`.error .contextTooLong` without a query. Its output `(ctx, M, sig)` becomes `(M', sig)`. -/
def toStandard (A : Games.Adversary) : StandardModel.Adversary := (toCtx A).toMsg

/-- **The standard-model experiment with contexts is the experiment of
`BonsaiSpec/Security/Games.lean` with every hash query answered by the table.** Uniform sampling
is passed on. -/
theorem ctxExperiment_eq_simulateQ (f : QueryImpl hashSpec Id) (mode : Mode)
    (A : Games.Adversary) :
    ctxExperiment (Hashes.ofTable f) mode (toCtx A) =
      simulateQ (unifFwdAnswerImpl f) (Games.experiment mode A) := by
  have hk : ∀ K S, simulateQ (unifFwdAnswerImpl f) (keyGen Hashes.oracle ⟨K⟩ S mode) =
      pure (keyGen (Hashes.ofTable f) ⟨K⟩ S mode).run :=
    fun K S => (natural_keyGen ⟨K⟩ S mode).simulateQ_oracle_table f
  have hv : ∀ pk ctx M sig,
      simulateQ (unifFwdAnswerImpl f) (verify Hashes.oracle pk ctx M sig) =
        pure (verify (Hashes.ofTable f) pk ctx M sig).run :=
    fun pk ctx M sig => (natural_verify pk ctx M sig).simulateQ_oracle_table f
  have hs : ∀ sk (q : Bytes × Bytes), simulateQ (unifFwdAnswerImpl f) (signingOracle sk q) =
      pure (((sign (Hashes.ofTable f) sk q.1 q.2).run).map Signature.encode) := fun sk q => by
    have h : signingOracle sk q = (·.map Signature.encode) <$> sign Hashes.oracle sk q.1 q.2 := by
      simp [signingOracle]
    rw [h]
    exact (natural_signingOracle sk q.1 q.2).simulateQ_oracle_table f
  have ha : ∀ sk : SecretKey,
      simulateQ (unifFwdAnswerImpl f)
        (runWithLoggedOracle (signingOracle sk) (A.main sk.publicKey.encode)) =
      (simulateQ (ctxImpl (QueryImpl.id' unifSpec) (Hashes.ofTable f) fun q =>
        pure (((sign (Hashes.ofTable f) sk q.1 q.2).run).map Signature.encode))
        (A.main sk.publicKey.encode)).run := fun sk => by
    rw [runWithLoggedOracle_def, QueryImpl.simulateQ_writerTMapBase_run]
    congr 2
    ext t : 1
    apply WriterT.ext
    rcases t with (n | point) | q
    · simp [ctxImpl, unifFwdAnswerImpl]
    · simp [ctxImpl, hashImpl, unifFwdAnswerImpl, query_ofTable]
      rfl
    · simp [ctxImpl, hs]
  simp only [Games.experiment, ctxExperiment, toCtx, simulateQ_bind,
    simulateQ_unifFwdAnswerImpl_liftM, hk, hv, ha, pure_bind, simulateQ_pure]

/-- **The standard-model experiment on messages with their contexts, for the translated
adversary, is the experiment of `BonsaiSpec/Security/Games.lean` with every hash query answered
by the table.** -/
theorem experiment_eq_simulateQ (f : QueryImpl hashSpec Id) (mode : Mode)
    (A : Games.Adversary) :
    StandardModel.experiment (Hashes.ofTable f) mode (toStandard A) =
      simulateQ (unifFwdAnswerImpl f) (Games.experiment mode A) := by
  rw [toStandard, ← ctxExperiment_eq, ctxExperiment_eq_simulateQ]

/-- The standard-model experiment for a hash family `H` and the translated adversary is the
experiment of `BonsaiSpec/Security/Games.lean` with every hash query answered by `H`. -/
theorem experiment_eq_simulateQ_tableOf (H : Hashes Id) (mode : Mode) (A : Games.Adversary) :
    StandardModel.experiment H mode (toStandard A) =
      simulateQ (unifFwdAnswerImpl (Statements.tableOf H)) (Games.experiment mode A) := by
  rw [← experiment_eq_simulateQ, ofTable_tableOf]

/-- The standard-model advantage of the translated adversary against the hash family of a table
is the probability that the adversary wins the experiment of `BonsaiSpec/Security/Games.lean`
with every hash query answered by the table. -/
theorem advantage_eq_prEvent_simulateQ (f : QueryImpl hashSpec Id) (mode : Mode)
    (A : Games.Adversary) :
    StandardModel.advantage (Hashes.ofTable f) mode (toStandard A) =
      Pr{let win ← simulateQ (unifFwdAnswerImpl f) (Games.experiment mode A)}[win = true] := by
  rw [StandardModel.advantage, experiment_eq_simulateQ]

/-- **The standard-model advantage of the translated adversary is the advantage against the hash
family** of `BonsaiSpec/Security/Statements.lean`. -/
theorem advantage_eq_advantageAt (H : Hashes Id) (mode : Mode) (A : Games.Adversary) :
    StandardModel.advantage H mode (toStandard A) = Statements.advantageAt H mode A := by
  have h := advantage_eq_prEvent_simulateQ (Statements.tableOf H) mode A
  rwa [ofTable_tableOf] at h

/-- **The translated adversary makes at most `q_s` signing queries** for an adversary of the
experiment of `BonsaiSpec/Security/Games.lean` with at most `q_s` signing queries with a context
of at most 255 bytes. The signing queries that the signer refuses are not counted on either
side: the translated adversary answers them itself. -/
theorem isQueryBoundP_toStandard {q qs : ℕ} (A : Games.Adversary) (hA : A.QueryBound q qs)
    (pk : Bytes) : IsQueryBoundP ((toStandard A).main pk) IsSignQ qs :=
  isQueryBoundP_toMsg (toCtx A) qs pk <|
    IsQueryBoundP.of_imp (fun t ht => by
      rcases t with t | ⟨ctx, M⟩
      · exact absurd ht id
      · exact decide_eq_true ht) (hA.sign pk)

end BonsaiProof.StandardModel.TableExperiment
