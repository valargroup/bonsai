import BonsaiProof.Compression.OwnedTables

/-!
# Recording the alleged forgery

`ByteScheme.checked` discards the signature after verification. Keep it, the
signing log and the generated key in the proof. Projecting to the win bit and
the access record recovers the original joint distribution at each table.
-/

open OracleSpec OracleComp

namespace BonsaiProof.Compression.SchemeGame

open BonsaiSpec.Scheme BonsaiSpec.Security BonsaiSpec.Security.Compression BonsaiProof.ROM

structure Transcript (P : ByteScheme) where
  key : P.Key
  ctx : Bytes
  msg : Bytes
  sig : Bytes
  valid : Bool
  signed : QueryLog Games.signSpec

variable (P : ByteScheme)

def Transcript.win {P : ByteScheme} (t : Transcript P) : Bool :=
  t.valid && !t.signed.wasQueried (t.ctx, t.msg)

def inspectOutput (A : Adversary) (pk : Bytes) : OracleComp Adv (Bool × Bytes × Bytes × Bytes) := do
  let (ctx, M, sig) ← A.main pk
  let b ← P.verify pk ctx M sig
  return (b, ctx, M, sig)

def play (A : Adversary) (sk : P.Key) : OracleComp Spec (Transcript P) := do
  let ((b, ctx, M, sig), log) ←
    (simulateQ (record P sk) (inspectOutput P A (P.publicKey sk))).run
  return ⟨sk, ctx, M, sig, b, log⟩

def capture (mode : Mode) (A : Adversary) : OracleComp Spec (Transcript P) :=
  tagged true (P.keyGen mode) >>= play P A

theorem checked_eq_inspect (A : Adversary) (pk : Bytes) : P.checked A pk =
    (fun z => (z.1, z.2.1, z.2.2.1)) <$> inspectOutput P A pk := by
  simp [ByteScheme.checked, inspectOutput]

theorem capture_win (mode : Mode) (A : Adversary) :
    Transcript.win <$> capture P mode A = program P mode A := by
  simp [capture, play, program, checked_eq_inspect, ByteScheme.win, Transcript.win]

/-- With the key already fixed, keeping the transcript preserves the same
budget as the checked adversary in the byte-level experiment. -/
theorem play_budget {A : Adversary} {q qs : ℕ} (hA : P.QueryBound A q qs) (sk : P.Key) :
    IsQueryBoundP (play P A sk) (IsOtherQuery id) q := by
  have h := hA.comp (P.publicKey sk)
  rw [checked_eq_inspect, isQueryBoundP_map_iff] at h
  unfold play
  rw [bind_pure_comp, isQueryBoundP_map_iff]
  exact logged_budget (P := P) sk h

def transcriptAt (g : Table) (mode : Mode) (A : Adversary) : ProbComp (Transcript P × Cache) :=
  recordedAt g (capture P mode A)

theorem project_transcript (g : Table) (mode : Mode) (A : Adversary) :
    atTable g P mode A = (fun z => (z.1.win, z.2)) <$> transcriptAt P g mode A := by
  rw [atTable, recordedAt, ← capture_win, simulateQ_map, StateT.run_map, simulateQ_map]
  rfl

theorem erase_transcript (g : Table) (mode : Mode) (A : Adversary) :
    Prod.fst <$> transcriptAt P g mode A = (do
      let sk ← simulateQ (tableImpl g) (P.keyGen mode)
      let ((b, ctx, M, sig), log) ← simulateQ (tableImpl g)
        (runWithLoggedOracle (P.signer sk) (inspectOutput P A (P.publicKey sk)))
      return ⟨sk, ctx, M, sig, b, log⟩) := by
  rw [transcriptAt, recordedAt, ← simulateQ_map, trace_erase]
  simp only [capture, play, erase_bind, erase_tagged, erase_record, erase_pure, simulateQ_bind,
    simulateQ_pure]

/-- Separate the logged adversary from the verifier. Instantiating the
handler equation proves that verification adds no signing queries. -/
theorem inspect_run (sk : P.Key) (A : Adversary)
    (hv : ∀ pk ctx M sig,
      runWithLoggedOracle (P.signer sk) (P.verify pk ctx M sig : OracleComp Adv Bool) =
        (fun b => (b, [])) <$> (P.verify pk ctx M sig : OracleComp gameSpec Bool)) :
    runWithLoggedOracle (P.signer sk) (inspectOutput P A (P.publicKey sk)) = (do
      let ((ctx, M, sig), log) ← runWithLoggedOracle (P.signer sk) (A.main (P.publicKey sk))
      let b ← P.verify (P.publicKey sk) ctx M sig
      return ((b, ctx, M, sig), log)) := by
  simp only [runWithLoggedOracle_def] at hv ⊢
  rw [inspectOutput, simulateQ_bind, WriterT.run_bind']
  refine bind_congr fun z => ?_
  obtain ⟨⟨ctx, M, sig⟩, log⟩ := z
  simp only [simulateQ_bind, WriterT.run_bind', hv, simulateQ_pure, WriterT.run_pure']
  simp

/-- A transcript in the support uses a generated key, the adversary's actual
output and signing log, and the decision of the verifier at this table. -/
theorem transcript_support (g : Table) (mode : Mode) (A : Adversary)
    (hv : ∀ sk pk ctx M sig,
      runWithLoggedOracle (P.signer sk) (P.verify pk ctx M sig : OracleComp Adv Bool) =
        (fun b => (b, [])) <$> (P.verify pk ctx M sig : OracleComp gameSpec Bool))
    {z : Transcript P × Cache} (hz : z ∈ support (transcriptAt P g mode A)) :
    z.1.key ∈ support (simulateQ (tableImpl g) (P.keyGen mode)) ∧
    ((z.1.ctx, z.1.msg, z.1.sig), z.1.signed) ∈ support (simulateQ (tableImpl g)
      (runWithLoggedOracle (P.signer z.1.key) (A.main (P.publicKey z.1.key)))) ∧
    z.1.valid ∈ support (simulateQ (tableImpl g)
      (P.verify (P.publicKey z.1.key) z.1.ctx z.1.msg z.1.sig)) := by
  have ht : z.1 ∈ support (Prod.fst <$> transcriptAt P g mode A) := by
    rw [support_map]
    exact ⟨z, hz, rfl⟩
  rw [erase_transcript] at ht
  simp only [fun sk => inspect_run P sk A (hv sk), simulateQ_bind, simulateQ_pure, bind_assoc, pure_bind,
    support_bind, Set.mem_iUnion, exists_prop, support_pure, Set.mem_singleton_iff] at ht
  obtain ⟨sk, hk, ⟨⟨ctx, M, sig⟩, log⟩, ha, b, hb, e⟩ := ht
  rw [e]
  exact ⟨hk, ha, hb⟩

end BonsaiProof.Compression.SchemeGame
