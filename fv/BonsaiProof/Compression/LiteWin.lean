import BonsaiProof.Compression.LiteRecord
import BonsaiProof.Compression.LiteHistory
import BonsaiProof.Compression.LiteBinary

/-!
# From an actual Lite win to the extraction cases

Sample the table, run the real program with the signature and cache retained,
then inspect the transcript at that table. Verification contributes to the
paid cost and does not add a signing query. Coverage remains an event of the
actual first-access history, including failed signing attempts.
-/

open OracleSpec OracleComp ENNReal

namespace BonsaiProof.Compression

open BonsaiSpec.Scheme BonsaiSpec.Security.Compression BonsaiSpec.Security.Lite
  BonsaiSpec.Lite SchemeGame Scheme.ProfileExtraction ProfileTables

theorem profile_verify_logged (p : Profile)
    (oracle : QueryImpl BonsaiSpec.Security.Games.signSpec (OracleComp gameSpec)) (pk ctx M sig : Bytes) :
    runWithLoggedOracle oracle (p.verify hashes pk ctx M sig : OracleComp Adv Bool) =
      (fun b => (b, [])) <$> (p.verify hashes pk ctx M sig : OracleComp gameSpec Bool) := by
  let F := simulateQ' (gameSpec.passthrough + oracle.withLogging)
  let G := logLift (QueryLog BonsaiSpec.Security.Games.signSpec) (OracleComp gameSpec)
  have he : Scheme.ProfileNatural.mapHash F (hashes (m := OracleComp Adv)) =
      Scheme.ProfileNatural.mapHash G (hashes (m := OracleComp gameSpec)) := by
    simp only [Scheme.ProfileNatural.mapHash, hashes]
    congr 1
    · funext person msg
      simp only [hashWith_map F, hashWith_map G]
      rfl
    · funext key person msg
      simp only [hashWith_map F, hashWith_map G]
      rfl
  have h := Scheme.ProfileNatural.verify F p (hashes (m := OracleComp Adv)) pk ctx M sig
  rw [he, ← Scheme.ProfileNatural.verify] at h
  rw [runWithLoggedOracle_def, ← simulateQ'_apply, h]
  rfl

namespace Lite

theorem heights : Heights profile := lite_separated.1

/-- A fresh message with a qualifying digest and a concrete FORS or layer
witness. This predicate no longer refers to the win bit or verifier. -/
def Extracted (g : Table) (t : Transcript scheme) (D : Digest512) : Prop :=
    profile.grindOK D = true ∧
    t.signed.wasQueried (t.ctx, t.msg) = false ∧
    t.sig.size = profile.signatureSize ∧
    ∃ msg, messageWithContext t.ctx t.msg = some msg ∧
      let k : profile.Key := t.key
      D = (profile.digest (atHash g) (profile.read t.sig 0) k.S k.public msg).run ∧
      CasesWith profile (atHash g) k t.sig D
        (fun r tree v => LeafEvent (atHash g) k t.sig r tree.signed v)

/-- The verification in the transcript uses the same deterministic hash
family as key generation. Its context and message are absent from the log. -/
theorem cases_of_win {g : Table} {mode : Mode} {A : BonsaiSpec.Security.Compression.Adversary}
    {z : Transcript scheme × Cache} (hz : z ∈ support (transcriptAt scheme g mode A))
    (hw : z.1.win = true) :
    ∃ D, Extracted g z.1 D := by
  obtain ⟨hk, -, hv⟩ := transcript_support scheme g mode A
    (fun sk => profile_verify_logged profile (scheme.signer sk)) hz
  obtain ⟨hw, hf⟩ := Bool.and_eq_true _ _ |>.mp hw
  have hfresh : z.1.signed.wasQueried (z.1.ctx, z.1.msg) = false := by simpa using hf
  change z.1.valid ∈ support (simulateQ (tableImpl g) (profile.verify hashes
    (Profile.Key.public (p := profile) z.1.key) z.1.ctx z.1.msg z.1.sig)) at hv
  rw [verify_at, support_pure, Set.mem_singleton_iff, hw] at hv
  change (z.1.key : profile.Key) ∈ support (simulateQ (tableImpl g) (do
    let K ← $ᵗ Vector UInt8 36
    let S ← $ᵗ Vector UInt8 18
    profile.keyGen hashes mode K S : OracleComp gameSpec profile.Key)) at hk
  unfold Extracted
  generalize hkdef : (z.1.key : profile.Key) = sk at hk hv ⊢
  erw [simulateQ_bind, mem_support_bind_iff] at hk
  obtain ⟨K, -, hk⟩ := hk
  erw [simulateQ_bind, mem_support_bind_iff] at hk
  obtain ⟨S, -, hk⟩ := hk
  erw [keyGen_at, support_pure, Set.mem_singleton_iff] at hk
  erw [hk] at hv ⊢
  have hs : z.1.sig.size = profile.signatureSize := by
    unfold Profile.verify at hv
    split at hv
    · cases hv
    · rename_i h
      exact (show _ ∧ _ from by simpa using h).2
  obtain ⟨msg, hm, hg, hc⟩ :=
    extract_keyGen profile (atHash g) heights mode K S _ _ _ hv.symm
  refine ⟨_, hg, hfresh, hs, msg, hm, rfl, Cases.refine profile (atHash g) _ hc _ ?_⟩
  intro r signed v hd hl
  exact extract_leaf _ _ _ _ signed v hd hl.2 hl.1

/-- Only the real signing log determines whether a FORS index was selected.
A missing index yields a hidden opening when the extracted FORS secrets are
genuine. Failures of the record conditions remain separate obligations. -/
def Remaining (g : Table) (mode : Mode) (z : Transcript scheme × Cache) : Prop :=
  ∃ D, Extracted g z.1 D ∧ (¬ Accounted g mode z.2 z.1 D ∨ ∃ i, Missing g z.1 D i)

/-- Keep the first-access record even as we replace a win by the extracted
cases. The real signing budget discharges the history length condition. -/
theorem uncovered_le_cases (g : Table) (mode : Mode) {q n : ℕ} {A : Adversary}
    (ha : scheme.QueryBound A q n) :
    Pr{let z ← atTable g scheme mode A}[z.1 = true ∧ ¬ Cover mode n z.2] ≤
      Pr{let z ← transcriptAt scheme g mode A}[Remaining g mode z] := by
  rw [project_transcript, prEvent_map]
  refine prEvent_mono_of_support _ _ _ fun z hz h => ?_
  obtain ⟨D, he⟩ := cases_of_win hz h.1
  exact ⟨D, he, or_iff_not_imp_left.mpr fun hown =>
    missing_of_uncovered he.1 (SearchBudget.transcript ha hz).selections (not_not.mp hown) h.2⟩

end Lite
end BonsaiProof.Compression
