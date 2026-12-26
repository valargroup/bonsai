import BonsaiProof.Compression.Resample
import BonsaiProof.Compression.ProfileVisits

/-!
# Isolating the paid lookups of a byte profile

After the table and key inputs are fixed, replace signing with the
deterministic byte algorithm. Only direct and verification queries are
then charged to the trace. The signing answers and the signing log in
the projected transcript agree exactly with those of the real execution.
-/

open OracleComp OracleSpec ENNReal

namespace BonsaiProof.Compression.ProfilePaid

open BonsaiSpec.Scheme BonsaiSpec.Security.Compression SchemeGame SchemeGame.FixedTrace
  ProfileTables Resample ProfileVisits

variable (p : Profile) (g : Table) (k : p.Key) (A : Adversary)

def signer : QueryImpl BonsaiSpec.Security.Games.signSpec (OracleComp gameSpec) :=
  ⟨fun t => pure (p.sign (atHash g) k t.1 t.2).run⟩

def playAt : OracleComp gameSpec (Transcript (ofProfile p)) := do
  let ((b, ctx, M, sig), log) ← runWithLoggedOracle (signer p g k)
    (inspectOutput (ofProfile p) A k.public)
  return ⟨k, ctx, M, sig, b, log⟩

theorem budget {q n : ℕ} (ha : (ofProfile p).QueryBound A q n) :
    IsQueryBoundP (playAt p g k A) paid q := by
  have h := ha.comp k.public
  rw [checked_eq_inspect, isQueryBoundP_map_iff] at h
  unfold playAt
  rw [bind_pure_comp, isQueryBoundP_map_iff, runWithLoggedOracle_def]
  refine h.simulateQ_run_writerT_of_step (fun t ht => ?_) (fun t ht => ?_)
  · rcases t with (n | x) | M
    · cases ht
    · simp [paid]
    · cases ht
  · rcases t with (n | x) | M
    · simp [paid]
    · exact absurd rfl ht
    · simp [signer]

theorem replace_signer {α : Type} (a : OracleComp Adv α) :
    simulateQ (tableImpl g) (runWithLoggedOracle (signer p g k) a) =
    simulateQ (tableImpl g) (runWithLoggedOracle ((ofProfile p).signer k) a) := by
  rw [runWithLoggedOracle_def, runWithLoggedOracle_def, QueryImpl.simulateQ_writerTMapBase_run,
    QueryImpl.simulateQ_writerTMapBase_run]
  congr 2
  ext t : 1
  apply WriterT.ext
  rcases t with t | ⟨ctx, m⟩
  · rfl
  · simp [signer, ByteScheme.signer, ofProfile, sign_at]

theorem play_eq :
    playAt p g k A = (do
      let ((ctx, M, sig), log) ← runWithLoggedOracle (signer p g k) (A.main k.public)
      let b ← p.verify hashes k.public ctx M sig
      return ⟨k, ctx, M, sig, b, log⟩) := by
  simp only [playAt, inspectOutput, runWithLoggedOracle_def]
  rw [simulateQ_bind, WriterT.run_bind', bind_assoc]
  refine bind_congr fun y => ?_
  obtain ⟨⟨ctx, M, sig⟩, log⟩ := y
  simp only [simulateQ_bind, WriterT.run_bind', simulateQ_pure, WriterT.run_pure']
  have hv := profile_verify_logged p (signer p g k) k.public ctx M sig
  rw [runWithLoggedOracle_def] at hv
  erw [hv]
  simp

theorem verified {z : Transcript (ofProfile p) × Cache}
    (hz : z ∈ support (atOwner g false (playAt p g k A) ROM.OwnedCache.empty)) :
    z.1.key = k ∧ Saw g z.2 (p.verify hashes k.public z.1.ctx z.1.msg z.1.sig) := by
  rw [play_eq, seq] at hz
  obtain ⟨⟨⟨⟨ctx, M, sig⟩, log⟩, u⟩, hu, hz⟩ := hz
  simp only at hz
  rw [seq] at hz
  obtain ⟨⟨b,v⟩, hv, hz⟩ := hz
  simp only [atOwner, ROM.tagged, FixedTrace.run, simulateQ_pure, StateT.run_pure, support_pure,
    Set.mem_singleton_iff] at hz
  subst z
  exact ⟨rfl, u, (b,v), (preserves g (empty g) hu).1, hv, le_rfl⟩

def generated (mode : Mode) (K : p.Secret) (S : p.Value) :=
  (p.keyGen (atHash g) mode K S).run

theorem marginal (mode : Mode) :
    Prod.fst <$> transcriptAt (ofProfile p) g mode A = (do
      let K ← $ᵗ p.Secret
      let S ← $ᵗ p.Value
      let sk := generated p g mode K S
      Prod.fst <$> atOwner g false (playAt p g sk A) ROM.OwnedCache.empty) := by
  rw [erase_transcript]
  change (do
    let sk ← simulateQ (tableImpl g) (do
      let K ← $ᵗ p.Secret
      let S ← $ᵗ p.Value
      p.keyGen hashes mode K S)
    let ((b, ctx, M, sig), log) ← simulateQ (tableImpl g)
      (runWithLoggedOracle ((ofProfile p).signer sk) (inspectOutput (ofProfile p) A sk.public))
    pure (⟨sk, ctx, M, sig, b, log⟩ : Transcript (ofProfile p))) = _
  simp only [simulateQ_bind, simulateQ_tableImpl_liftM, keyGen_at, bind_assoc, pure_bind]
  refine bind_congr fun K => bind_congr fun S => ?_
  rw [atOwner, FixedTrace.run, ← simulateQ_map, trace_erase, ROM.erase_tagged]
  simp only [playAt, simulateQ_bind, simulateQ_pure, replace_signer, generated]


theorem avg_coin {α : Type} (μ : ProbComp α) (f : Table → α → ℝ≥0∞) {r : ℝ≥0∞}
    (h : ∀ x, (avg fun g => f g x) ≤ r) :
    (avg fun g => ∑' x, Pr{let z ← μ}[z = x] * f g x) ≤ r := by
  unfold avg at *
  simp only [← ENNReal.tsum_mul_left]
  rw [tsum_comm]
  refine le_trans ?_ (le_of_eq (show (∑' x, Pr{let z ← μ}[z = x] * r) = r by
    rw [ENNReal.tsum_mul_right, tsum_prEvent_eq_one, one_mul]))
  refine tsum_le_tsum fun x => le_trans ?_ (mul_le_mul_right (h x) _)
  rw [← ENNReal.tsum_mul_left]
  exact le_of_eq (tsum_congr fun _ => mul_left_comm _ _ _)

def Same (h : Table) (l : p.Key) :=
  k.public = l.public ∧ ∀ ctx m,
    (p.sign (atHash g) k ctx m).run = (p.sign (atHash h) l ctx m).run

/-- The trace's output includes the secret key. Use equality of keys here,
since the applications concern a changed public input and the same secrets. -/
theorem play_same {h : Table} {l : p.Key}
    (hk : k = l) (hs : Same p g k h l) :
    playAt p g k A = playAt p h l A := by
  subst l
  have e : signer p g k = signer p h k := by
    ext ⟨ctx, M⟩ : 1
    exact congrArg pure (hs.2 ctx M)
  unfold playAt
  rw [e]

/-- Per-cell obligations suffice for a bound in the original profile game.
The bad event can depend on the entire table and the generated key. -/
theorem public_le (mode : Mode) {q n : ℕ} (ha : (ofProfile p).QueryBound A q n)
    (E : Table → Transcript (ofProfile p) → Prop)
    (bad : Cell → Table → p.Key → Prop) (ε : ℝ≥0∞)
    (htrace : ∀ g (r : Transcript (ofProfile p)) (s : Cache),
      let k : p.Key := r.key
      Saw g s (p.verify hashes k.public r.ctx r.msg r.sig) → E g r →
      ∃ x, s.cache x ≠ none ∧ bad x g k)
    (hchange : ∀ K S x g, let k := generated p g mode K S
      bad x g k → ∀ u, let h := Function.update g x u
        k = generated p h mode K S ∧ Same p g k h (generated p h mode K S))
    (hcell : ∀ K S x g, Pr{let u ← ($ᵗ x.Out : ProbComp _)}[
      let h := Function.update g x u
      bad x h (generated p h mode K S)] ≤ ε) :
    (avg fun g => Pr{let z ← transcriptAt (ofProfile p) g mode A}[E g z.1]) ≤ q * ε := by
  have he (g : Table) : Pr{let z ← transcriptAt (ofProfile p) g mode A}[E g z.1] =
      Pr{let z ← Prod.fst <$> transcriptAt (ofProfile p) g mode A}[E g z] := by rw [prEvent_map]
  simp_rw [he, marginal, prEvent_bind_eq_tsum, prEvent_map]
  refine avg_coin _ _ fun K => avg_coin _ _ fun S => ?_
  let key := fun g => generated p g mode K S
  refine le_trans ?_ (paid_le (fun x g => bad x g (key g)) ε (fun g => playAt p g (key g) A)
    (fun g => budget p g _ A ha) ?_ (hcell K S))
  · refine avg_mono fun g => prEvent_mono_of_support _ _ _ fun z hz he => ?_
    obtain ⟨hk, hv⟩ := verified p g (key g) A hz
    have hr := htrace g z.1 z.2
    dsimp only at hr
    rw [hk] at hr
    exact hr hv he
  · intro x g hb u
    exact play_same p g _ A (hchange K S x g hb u).1 (hchange K S x g hb u).2

end BonsaiProof.Compression.ProfilePaid
