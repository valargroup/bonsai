import BonsaiProof.Compression.ItsrSplit
import BonsaiProof.Compression.SibTwin
import BonsaiProof.Compression.Averaging
import BonsaiProof.StandardModel.GamesBound

/-!
# The covered digest of `game3` in the compression model, custody keys

The bound of `Events.covered`: the average over the tables of the
probability of the covered digest in `game3` is at most

  `2^-160 · g3CountW mode A (ind dFinal) + 3 q · 2^-165 + (3 N² + N) / 2^512`, `N = kN q qs`,

for a custody key and an adversary with at most `q` compressions and `qs ≤ 2^28` signing
queries.

- `covT_of_covered`: under a table, a covered digest of `game3` is a covered forgery of the
  twin `itsrTwin` (the digest of the forgery is in the trace of the verification, the digests of
  the log are recomputed, and the log and the candidates agree, `signInv_game3`).
- `prEvent_covered_le_twin`, `avg_covered_le_twin`: the transfer to the lazily sampled
  compression function.
- `etaI`, `etaI_eq`: the bad term.
- `hop_covered_custody`: **the bound.**
- `hop_covered_of`: the chain from the three events of the twin, for any key mode.
- `CovEvR`, `hop_covered_regular`: the same for a regular key from a bound of the prepared
  randomizers (`hreg`) and of the covered forgery of the twin by the three events with the
  coverage at live positions (`hsplit`, not proven here).
-/

open OracleSpec OracleComp ENNReal

namespace BonsaiProof.Compression

open BonsaiSpec BonsaiSpec.Scheme BonsaiSpec.Concrete.Blake2 BonsaiSpec.Security
  BonsaiSpec.Security.Compression BonsaiSpec.Security.Notions BonsaiProof.Scheme
  BonsaiProof.StandardModel BonsaiProof.StandardModel.Itsr BonsaiProof.ROM
  BonsaiProof.Numerics.ForsCoverage BonsaiProof.ROM.Coverage

section Table

variable (g : Table) (mode : Mode) (A : Security.Compression.Adversary)

/-- The second stage of the twin under a table, from the run with the public seed and the
tables. -/
noncomputable def stage3x (x : Node × (Address → Node) × (Address → Vector UInt8 64) ×
    (((Bytes × Bytes) × QueryLog signSpec) × prfSpec.QueryCache)) : Stage2Out :=
  (root3 g mode x.1 x.2.1 x.2.2.1, x.2.2.2,
    ((verifyMsg (hashesAt g).logging (PublicKey.encode ⟨x.1, root3 g mode x.1 x.2.1 x.2.2.1⟩)
      x.2.2.2.1.1.1 x.2.2.2.1.1.2).run #[]).run)

/-- **Under a table, the first two parts of the twin are a function of the run of the
adversary.** -/
theorem sibTwin_evalAt_eq :
    (fun w : G3First × (Stage2Out × RecL) => (w.1, w.2.1)) <$>
        simulateQ (evalAt g) (sibTwin mode A) =
      (fun x => (((x.1, x.2.1, x.2.2.1) : G3First), stage3x g mode x)) <$> x3 g mode A := by
  have hd : (fun w : G3First × (Stage2Out × RecL) => (w.1, w.2.1)) <$>
      simulateQ (evalAt g) (sibTwin mode A) = (do
        let S ← ($ᵗ Node : ProbComp Node)
        let sec ← ($ᵗ (Address → Node) : ProbComp _)
        let sib ← ($ᵗ (Address → Vector UInt8 64) : ProbComp _)
        (fun y : Stage2Out => (((S, sec, sib) : G3First), y)) <$>
          simulateQ (evalAt g) (g3Stage mode A sec sib S)) := by
    unfold sibTwin g3First g3Second
    simp only [simulateQ_bind, simulateQ_map, simulateQ_evalAt_liftM,
      simulateQ_evalAt_probe, map_bind, bind_assoc, pure_bind, Functor.map_map]
    refine bind_congr fun S => bind_congr fun sec => bind_congr fun sib => ?_
    conv_rhs => rw [← fst_recd (g3Stage mode A sec sib S), simulateQ_map, Functor.map_map]
  rw [hd]
  unfold x3 stage3x
  simp only [simulateQ_evalAt_g3Stage, map_eq_bind_pure_comp, Function.comp_def, bind_assoc,
    pure_bind]

/-- **Under a table, a covered digest of `game3` is a covered forgery of the twin.** -/
theorem covT_of_covered {x : Node × (Address → Node) × (Address → Vector UInt8 64) ×
      (((Bytes × Bytes) × QueryLog signSpec) × prfSpec.QueryCache)}
    (hx : x ∈ support (x3 g mode A))
    (h : CoveredEv (hashesAt g) mode (out3x g mode x)) :
    CovT (x.1, x.2.1, x.2.2.1) (stage3x g mode x)
      (signedDigests (hashesAt g) ⟨x.1, root3 g mode x.1 x.2.1 x.2.2.1⟩
        (signedL (stage3x g mode x))) := by
  set H := hashesAt g
  set pk : PublicKey := ⟨x.1, root3 g mode x.1 x.2.1 x.2.2.1⟩ with hpk
  obtain ⟨hwin, σ, hσ, -, hcov⟩ := h
  have ho : out3x g mode x ∈ support (game3 H mode (stdAdv g A)) := by
    rw [game3_eq_x3, support_map]
    exact ⟨x, hx, rfl⟩
  have hsi := signInv_game3 H mode (stdAdv g A) _ ho
  have hnq : x.2.2.2.1.2.wasQueried x.2.2.2.1.1.1 = false := by
    change ((verifyMsg H (PublicKey.encode pk) x.2.2.2.1.1.1 x.2.2.2.1.1.2).run &&
      !x.2.2.2.1.2.wasQueried x.2.2.2.1.1.1) = true at hwin
    simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at hwin
    exact hwin.2
  have htr : (stage3x g mode x).2.2.2 = trace (verifySignature H.logging pk x.2.2.2.1.1.1 σ) := by
    change ((verifyMsg H.logging (PublicKey.encode pk) x.2.2.2.1.1.1 x.2.2.2.1.1.2).run #[]).run.2 = _
    unfold verifyMsg trace
    rw [SpecLemmas.PublicKey.decode_encode]
    rw [show Signature.decode x.2.2.2.1.1.2 = some σ from hσ]
  have hcor : ∀ q ∈ trace (verifySignature H.logging pk x.2.2.2.1.1.1 σ), Correct H q :=
    trace_correct (g := fun _ _ H => verifySignature H pk x.2.2.2.1.1.1 σ)
      ⟨fun F H => map_verifySignature F H pk x.2.2.2.1.1.1 σ⟩ H
  have hruns := ForgedTrace.runs_verifySignature H pk x.2.2.2.1.1.1 σ
  obtain ⟨q₁, hq₁, hp₁⟩ := hruns.evaluated (Or.inl rfl)
  obtain ⟨q₂, hq₂, hp₂⟩ := hruns.evaluated (Or.inr (Or.inl rfl))
  have hc₁ := hcor q₁ hq₁
  have hc₂ := hcor q₂ hq₂
  obtain ⟨pt₁, out₁⟩ := q₁
  obtain ⟨pt₂, out₂⟩ := q₂
  dsimp only at hp₁ hp₂
  subst hp₁ hp₂
  refine ⟨hnq, hsi, σ, hσ, out₁, out₂, ?_, ?_, ?_⟩
  · rw [htr]
    exact hq₁
  · rw [htr]
    have e : out₁ = (H.I σ.R pk x.2.2.2.1.1.1).run := hc₁
    rw [← e] at hq₂
    exact hq₂
  · have e₁ : out₁ = (H.I σ.R pk x.2.2.2.1.1.1).run := hc₁
    have e₂ : out₂ = (H.D σ.R pk.S (H.I σ.R pk x.2.2.2.1.1.1).run).run := hc₂
    rw [e₂]
    exact hcov

/-- **The covered digest of `game3` under a table is at most the covered forgery of the
twin.** -/
theorem prEvent_covered_le_twin :
    Pr{let o ← game3 (hashesAt g) mode (stdAdv g A)}[CoveredEv (hashesAt g) mode o] ≤
      Pr{let w ← simulateQ (evalAt g) (itsrTwin mode A)}[CovT w.1.1 w.1.2.1 w.2] := by
  have hT : simulateQ (evalAt g) (itsrTwin mode A) =
      (fun w : G3First × (Stage2Out × RecL) =>
        (w, signedDigests (hashesAt g) ⟨w.1.1, w.2.1.1⟩ (signedL w.2.1))) <$>
        simulateQ (evalAt g) (sibTwin mode A) := by
    rw [itsrTwin, simulateQ_bind, map_eq_bind_pure_comp]
    refine bind_congr fun w => ?_
    rw [simulateQ_map, simulateQ_evalAt_digsX, map_pure]
    rfl
  have hE : Pr{let w ← simulateQ (evalAt g) (itsrTwin mode A)}[CovT w.1.1 w.1.2.1 w.2] =
      Pr{let v ← (fun w : G3First × (Stage2Out × RecL) => (w.1, w.2.1)) <$>
        simulateQ (evalAt g) (sibTwin mode A)}[CovT v.1 v.2
          (signedDigests (hashesAt g) ⟨v.1.1, v.2.1⟩ (signedL v.2))] := by
    rw [hT, prEvent_map, prEvent_map]
  rw [hE, sibTwin_evalAt_eq, prEvent_map, game3_eq_x3, prEvent_map]
  exact prEvent_mono_of_support _ _ _ fun x hx h => covT_of_covered g mode A hx h

end Table

/-- **The covered digest of `game3`, averaged over the tables, is at most the covered forgery of
the twin** with a lazily sampled compression function. -/
theorem avg_covered_le_twin (mode : Mode) (A : Security.Compression.Adversary) :
    avg (fun g => Pr{let o ← game3 (hashesAt g) mode (stdAdv g A)}[
        CoveredEv (hashesAt g) mode o]) ≤
      Pr{let z ← runO (itsrTwin mode A) OwnedCache.empty}[CovT z.1.1.1 z.1.1.2.1 z.1.2] := by
  refine (avg_mono fun g => prEvent_covered_le_twin g mode A).trans (le_of_eq ?_)
  rw [avg_evalAt, run'_implR_eq, prEvent_map]

/-- The bad term of the 512-bit chaining values, as `prEvent_bad512_le` gives it. -/
noncomputable def etaI (N : ℕ) : ℝ≥0∞ :=
  (N * N : ℕ) * (1 / 2 ^ 512) + ((1 : ℕ) * (1 / 2 ^ 512) * N +
    ((N * N : ℕ) * (1 / 2 ^ 512) + (N * N : ℕ) * (1 / 2 ^ 512)))

theorem etaI_eq (N : ℕ) : etaI N = ((3 * (N * N) + N : ℕ) : ℝ≥0∞) / 2 ^ 512 := by
  unfold etaI
  push_cast
  simp only [div_eq_mul_inv]
  ring

/-- **The covered digest from the three events of the twin.** For any key mode: if the covered
forgery of the twin is at most the three events, the prepared randomizers are at most
`wI · g3CountW mode A (ind dFinal)`, and the coverage event is at most `c`, then the covered
digest is at most `wI · g3CountW mode A (ind dFinal) + c + etaI (kN q qs)`. -/
theorem hop_covered_of {mode : Mode} {A : Security.Compression.Adversary} {q qs : ℕ}
    (hA : A.QueryBound q qs) {CE : OCache → Prop} {wI c : ℝ≥0∞}
    (hsplit : Pr{let z ← runO (itsrTwin mode A) OwnedCache.empty}[CovT z.1.1.1 z.1.1.2.1 z.1.2] ≤
      Pr{let z ← runO (sibTwin mode A) OwnedCache.empty}[
        (GuessT mode z.1 z.2 ∧ ¬ Bad512 z.2) ∨ Bad512 z.2 ∨ CE z.2])
    (hguess : Pr{let z ← runO (sibTwin mode A) OwnedCache.empty}[
        GuessT mode z.1 z.2 ∧ ¬ Bad512 z.2] ≤
      wI * g3CountW mode A (fun x => if dFinal x = true then 1 else 0))
    (hce : Pr{let z ← runO (sibTwin mode A) OwnedCache.empty}[CE z.2] ≤ c) :
    avg (fun g => Pr{let o ← game3 (hashesAt g) mode (stdAdv g A)}[
        CoveredEv (hashesAt g) mode o]) ≤
      wI * g3CountW mode A (fun x => if dFinal x = true then 1 else 0) + c + etaI (kN q qs) := by
  refine (avg_covered_le_twin mode A).trans (hsplit.trans ?_)
  refine (prEvent_or_le _ _ _).trans ?_
  refine (add_le_add hguess (prEvent_or_le _ _ _)).trans ?_
  have hb := prEvent_bad512_sibTwin_le mode hA
  calc _ ≤ wI * g3CountW mode A (fun x => if dFinal x = true then 1 else 0) +
        (etaI (kN q qs) + c) := add_le_add le_rfl (add_le_add hb hce)
    _ = _ := by ring

/-- **The covered digest of `game3` in the compression model, custody keys.** For an adversary
with at most `q` compressions and `qs ≤ 2^28` signing queries:

  `avg Pr[CoveredEv] ≤ 2^-160 · g3CountW mode A (ind dFinal) + 3 q · 2^-165 + (3 N² + N)/2^512`

with `N = kN q qs`. -/
theorem hop_covered_custody {mode : Mode} (hm : mode = .custody)
    {A : Security.Compression.Adversary} {q qs : ℕ} (hA : A.QueryBound q qs) (hqs : qs ≤ 2 ^ 28) :
    avg (fun g => Pr{let o ← game3 (hashesAt g) mode (stdAdv g A)}[
        CoveredEv (hashesAt g) mode o]) ≤
      1 / 2 ^ 160 * g3CountW mode A (fun x => if dFinal x = true then 1 else 0) +
        q * (3 / 2 ^ 165) +
        ((3 * (kN q qs * kN q qs) + kN q qs : ℕ) : ℝ≥0∞) / 2 ^ 512 := by
  rw [← etaI_eq]
  exact hop_covered_of hA (prEvent_covT_le hm hA hqs) (prEvent_guess_custody_le_g3CountW hm A)
    (prEvent_dCover_custody_le _ (isQueryBoundP_sibTwin mode hA) le_rfl)

/-- **The coverage event of a regular key** of `prEvent_dCover_regular_le`: at most `2^21`
honest finals of D at live positions, and the tag of a final of D of the adversary is covered
by their tags. -/
def CovEvR (s : OCache) : Prop :=
  (keptTags hon dFinal dTag keepLive s).length ≤ 2 ^ 21 ∧
    ∃ a ∈ otherTags hon dFinal dTag s, Covered (keptTags hon dFinal dTag keepLive s) a

/-- **The covered digest of `game3` in the compression model, regular keys, from the two
regular steps.** `hreg` is the bound of the prepared randomizers of a regular key (weight 2 on
the finals of D, `prEvent_guess_regular_le_g3CountW`), and `hsplit` the split of the covered
forgery of the twin with the coverage event at live positions (`CovEvR`). Then

  `avg Pr[CoveredEv] ≤ 2 · 2^-160 · g3CountW mode A (ind dFinal) + 5 q · 2^-165 +
    (3 N² + N)/2^512`, `N = kN q qs`. -/
theorem hop_covered_regular {mode : Mode} {A : Security.Compression.Adversary} {q qs : ℕ}
    (hA : A.QueryBound q qs)
    (hreg : Pr{let z ← runO (sibTwin mode A) OwnedCache.empty}[
        GuessT mode z.1 z.2 ∧ ¬ Bad512 z.2] ≤
      2 * (1 / 2 ^ 160) * g3CountW mode A (fun x => if dFinal x = true then 1 else 0))
    (hsplit : Pr{let z ← runO (itsrTwin mode A) OwnedCache.empty}[
        CovT z.1.1.1 z.1.1.2.1 z.1.2] ≤
      Pr{let z ← runO (sibTwin mode A) OwnedCache.empty}[
        (GuessT mode z.1 z.2 ∧ ¬ Bad512 z.2) ∨ Bad512 z.2 ∨ CovEvR z.2]) :
    avg (fun g => Pr{let o ← game3 (hashesAt g) mode (stdAdv g A)}[
        CoveredEv (hashesAt g) mode o]) ≤
      2 * (1 / 2 ^ 160) * g3CountW mode A (fun x => if dFinal x = true then 1 else 0) +
        q * (5 / 2 ^ 165) +
        ((3 * (kN q qs * kN q qs) + kN q qs : ℕ) : ℝ≥0∞) / 2 ^ 512 := by
  rw [← etaI_eq]
  exact hop_covered_of hA hsplit hreg
    (prEvent_dCover_regular_le _ (isQueryBoundP_sibTwin mode hA) le_rfl)

end BonsaiProof.Compression
