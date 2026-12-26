import BonsaiSpec.Security.CompressionScheme
import BonsaiProof.Compression.TwinBudget

/-!
# Standard Bonsai as a byte-level scheme

The experiment of `BonsaiSpec/Security/CompressionScheme.lean` at the scheme `standard` is the
experiment of `BonsaiSpec/Security/Compression.lean`, with the same cost model. So the
statements of the two files agree.

- `runWithLoggedOracle_verify`: verification run with the logged signing oracle is
  verification, with an empty log.
- `standard_experiment`, `standard_advantage`: the two experiments are equal.
- `standard_queryBound_iff`: the two cost models are equivalent.
- `standard_securityLevelC_iff`: **the two statements are equivalent**.
-/

open OracleSpec OracleComp ENNReal NNReal

namespace BonsaiProof.Compression

open BonsaiSpec BonsaiSpec.Scheme BonsaiSpec.Security BonsaiSpec.Security.Compression
  BonsaiProof.Scheme

/-- The lift into a logging monad as a monad morphism: the computation with an empty log. -/
def logLift (ω : Type) [EmptyCollection ω] [Append ω] [LawfulAppend ω]
    (m : Type → Type) [Monad m] [LawfulMonad m] : m →ᵐ WriterT ω m where
  toFun _ mx := monadLift mx
  toFun_pure' x := by
    apply WriterT.ext
    simp
  toFun_bind' x y := by
    apply WriterT.ext
    simp

/-- Verification with the logged signing oracle makes no signing query: it is verification
over the compression oracles, with an empty log. -/
theorem runWithLoggedOracle_verify (sk : SecretKey) (pk ctx M sig : Bytes) :
    runWithLoggedOracle (Security.Compression.signingOracle sk)
        (verify Hashes.compression pk ctx M sig : OracleComp advSpecC Bool) =
      (fun b => (b, [])) <$>
        (verify Hashes.compression pk ctx M sig : OracleComp Security.Compression.gameSpec Bool) := by
  let F := logLift (QueryLog Games.signSpec) (OracleComp Security.Compression.gameSpec)
  rw [runWithLoggedOracle_def, simulateQ_verify_compression]
  have h := (natural_verify pk ctx M sig).map_eq F Hashes.compression
  rw [compression_map F _ ⟨fun x => (Security.Compression.gameSpec.passthrough +
    (Security.Compression.signingOracle sk).withLogging) (.inl (.inr x))⟩ fun x => ?_] at h
  · rw [← h]
    rfl
  · rfl

theorem standard_experiment (mode : Mode) (A : Security.Compression.Adversary) :
    standard.experiment mode A = Security.Compression.experiment mode A := by
  simp only [ByteScheme.experiment, ByteScheme.checked, ByteScheme.signer, standard,
    Security.Compression.experiment, Security.Compression.signingOracle, bind_assoc]
  refine bind_congr fun K => bind_congr fun S => bind_congr fun sk => ?_
  rw [runWithLoggedOracle_def, runWithLoggedOracle_def, simulateQ_bind, WriterT.run_bind',
    bind_assoc]
  refine bind_congr fun z => ?_
  obtain ⟨⟨ctx, M, sig⟩, signed⟩ := z
  have hv := runWithLoggedOracle_verify sk sk.publicKey.encode ctx M sig
  simp only [runWithLoggedOracle_def, Security.Compression.signingOracle] at hv
  simp only [simulateQ_bind, simulateQ_pure, WriterT.run_bind', WriterT.run_pure', hv]
  simp [ByteScheme.win]

/-- The advantage against `standard` is the advantage of the compression experiment. -/
theorem standard_advantage (mode : Mode) (A : Security.Compression.Adversary) :
    standard.advantage mode A = Security.Compression.advantage mode A := by
  unfold ByteScheme.advantage Security.Compression.advantage
  rw [standard_experiment]

/-- The cost model of `standard` is `Adversary.QueryBound`. -/
theorem standard_queryBound_iff (A : Security.Compression.Adversary) (q qs : ℕ) :
    standard.QueryBound A q qs ↔ A.QueryBound q qs := by
  have h (pk : Bytes) : Prod.fst <$> standard.checked A pk = A.forgeAndVerify pk := by
    simp [ByteScheme.checked, Security.Compression.Adversary.forgeAndVerify, standard]
  have hc (pk : Bytes) : IsQueryBoundP (standard.checked A pk)
      (Security.Compression.isCompQuery · = true) q ↔ IsQueryBoundP (A.forgeAndVerify pk)
      (Security.Compression.isCompQuery · = true) q := by
    rw [← h, isQueryBoundP_map_iff]
  exact ⟨fun ⟨a, b, c⟩ => ⟨fun pk => (hc pk).1 (a pk), b, c⟩,
    fun ⟨a, b, c⟩ => ⟨fun pk => (hc pk).2 (a pk), b, c⟩⟩

/-- **The release statement of the compression model is the statement of `standard`**, at the
signing budget of the mode. -/
theorem standard_securityLevelC_iff (mode : Mode) (c c₀ : ℝ≥0) (η : ℕ → ℕ → ℝ≥0∞) :
    standard.SecurityLevelC mode (signingBudget mode) c c₀ η ↔
      Security.Compression.SecurityLevelC mode c c₀ η := by
  refine and_congr (forall_congr' fun A => forall_congr' fun q => forall_congr' fun qs =>
    imp_congr_right fun _ => ?_) Iff.rfl
  rw [standard_advantage]
  exact imp_congr_left (standard_queryBound_iff A q qs)

end BonsaiProof.Compression
