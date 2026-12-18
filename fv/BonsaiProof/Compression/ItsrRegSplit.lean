import BonsaiProof.Compression.ItsrRegAcc
import BonsaiProof.Compression.ItsrRegHonD
import BonsaiProof.Compression.ItsrRegTwin

/-!
# The win split of the covered digest, regular keys

The split of `BonsaiProof/Compression/ItsrSplit.lean` for a key that accepts only live
positions. On a run of the twin, a covered forgery (`CovT`) is a prepared randomizer (`GuessT`),
a collision of the 512-bit chaining values (`Bad512`), or the coverage event at live positions
of `prEvent_dCover_regular_le` (`CovEvR`):

- the honest finals of D are finals of cached candidates (`honD_bodyS_mode`), and at most `qs`
  of them have a live position (`costB_bodyS`);
- the recomputed digests of the signing log are accepted (`acc_itsrTwin`): the digest of a
  signing query whose final of D an honest hash sampled is at a live position, so its tag is in
  the history at live positions.

- `FactsTR`, `factsTR_sibTwin`: what a run of the twin gives, regular keys.
- `split_core_reg`: **the split.**
- `prEvent_covT_le_regular`: **the bound of the covered forgery of the twin** by the three
  events of `sibTwin` (`hsplit` of `hop_covered_regular`).
- `kN_succ_le_of_le`, `hop_covered_regular_of_le`: **the covered digest of `game3`, regular
  keys**, without hypotheses on the twin, for `5 q ≤ 2 · 2^160`, which `c · q / 2^160 ≤ 1` gives
  for every `c ≥ 5/2`.
-/

open OracleSpec OracleComp ENNReal

namespace BonsaiProof.Compression

open BonsaiSpec BonsaiSpec.Scheme BonsaiSpec.Concrete.Blake2 BonsaiSpec.Security
  BonsaiSpec.Security.Compression BonsaiSpec.Security.Notions BonsaiProof.Scheme
  BonsaiProof.StandardModel BonsaiProof.StandardModel.Itsr BonsaiProof.ROM
  BonsaiProof.Numerics.ForsCoverage BonsaiProof.ROM.Coverage

/-! ## What a run of the twin gives -/

/-- A state whose finals of D are compressions of the adversary has no kept final. -/
theorem keptCount_of_logOutside {s : OCache} (h : LogOutside dFinal s) : keptCount s = 0 := by
  have hh : histTags hon dFinal dTag s = [] := by
    refine List.filterMap_eq_nil_iff.mpr fun e he => ?_
    cases hd : dFinal e.2
    · simp
    · simp [hon, h e he hd]
  simp [keptCount, keptTags, hh]

/-- **What a run of the twin gives** for a regular key, at its final state, for its candidates
`st` under the key `pk`: the invariant of the prepared randomizers, the honest finals of D are
finals of candidates, at most `qs` of them at live positions, and the trace of the verification
is in the table. -/
structure FactsTR (mode : Mode) (pk : PublicKey) (st : prfSpec.QueryCache)
    (tr : Array Scheme.Query) (s : OCache) (qs : ℕ) : Prop where
  inv : InvRand mode pk st s
  honD : HonD pk st s
  kept : keptCount s ≤ qs
  trace : ∀ q ∈ tr, HoldsID s q

/-- **The facts of a run of the twin**, for a regular key and an adversary within its budget. -/
theorem factsTR_sibTwin {mode : Mode} (hm : mode = .regular)
    {A : Security.Compression.Adversary} {q qs : ℕ} (hA : A.QueryBound q qs)
    {z : (G3First × (Stage2Out × RecL)) × OCache}
    (hz : z ∈ support (runO (sibTwin mode A) OwnedCache.empty)) :
    FactsTR mode ⟨z.1.1.1, z.1.2.1.1⟩ z.1.2.1.2.1.2 z.1.2.1.2.2.2 z.2 qs := by
  -- the trace, from the run of the second stage
  have htr : ∀ q ∈ z.1.2.1.2.2.2, HoldsID z.2 q := by
    have hz' := hz
    unfold sibTwin at hz'
    rw [runO_bind, mem_support_bind_iff] at hz'
    obtain ⟨y₁, -, hz'⟩ := hz'
    rw [runO_map, support_map] at hz'
    obtain ⟨w, hw, rfl⟩ := hz'
    have hw' : (w.1.1, w.2) ∈ support (runO (g3Stage mode A y₁.1.2.1 y₁.1.2.2 y₁.1.1) y₁.2) := by
      rw [← runO_recd, support_map]
      exact ⟨w, hw, rfl⟩
    exact holdsID_stage2 _ _ mode A _ _ hw'
  obtain ⟨y₁, hy₁, y₂, hy₂, y₃, hy₃, e1, e2, e3⟩ := mem_support_sibTwin hz
  rw [e3] at htr ⊢
  rw [e2] at htr ⊢
  rw [e1]
  have hc₁ : Clean y₁.2 := clean_g3First hy₁
  have hc₂ : Clean y₂.2 := clean_of_noDirect (direct_root3X mode _ _ _) hc₁ hy₂
  have hl₁ := logOutside_g3First hy₁
  have hl₂ : LogOutside dFinal y₂.2 :=
    logOutside_of_mem_support_run (safeO_rhoO (safe_root3X_dFinal mode _ _ _)) hl₁ hy₂
  refine ⟨?_, ?_, ?_, htr⟩
  · exact (((potR_bodyS mode A _ _ _ hm (N := 0) (by norm_num) y₂.1) ∅ y₂.2
      (invReg_of_clean mode _ hc₂)).1 y₃ hy₃).rand
  · exact honD_bodyS_mode mode A _ _ _ y₂.1 hA ∅ y₂.2 (honD_of_logOutside hl₂) y₃ hy₃
  · have h₃ := (costB_bodyS hm A _ _ _ y₂.1 hA ∅ y₂.2
      (invRand_of_clean mode ⟨y₁.1.1, y₂.1⟩ hc₂).logged y₃ hy₃).2
    rw [keptCount_of_logOutside hl₂, zero_add] at h₃
    exact h₃

/-! ## The split -/

/-- **The split, regular keys.** On the facts of a run, a covered forgery with the digests of the
log read from the table, which are accepted, is a prepared randomizer, a collision of the 512-bit
chaining values or the coverage event at live positions. -/
theorem split_core_reg {mode : Mode} (hm : mode = .regular) {a : G3First} {y : Stage2Out}
    {s : OCache} {qs : ℕ} (hqs : qs ≤ 2 ^ 21)
    (hF : FactsTR mode ⟨a.1, y.1⟩ y.2.1.2 y.2.2.2 s qs)
    (hacc : ∀ d ∈ readDigs ⟨a.1, y.1⟩ s.cache (signedL y), accD mode d = true)
    (hcov : CovT a y (readDigs ⟨a.1, y.1⟩ s.cache (signedL y))) :
    (Guess mode ⟨a.1, y.1⟩ y.2.1.2 s ∧ ¬ Bad512 s) ∨ Bad512 s ∨ CovEvR s := by
  by_cases hb : Bad512 s
  · exact .inr (.inl hb)
  by_cases hg : Guess mode ⟨a.1, y.1⟩ y.2.1.2 s
  · exact .inl ⟨hg, hb⟩
  refine .inr (.inr ?_)
  have hinj : TableInj (bTab s.cache) := not_not.mp fun h => hb (.inl h)
  have hiv : ∀ x, bTab s.cache x ≠ some ivI := fun x h => hb (.inr (.inl ⟨x, h⟩))
  obtain ⟨hnq, ⟨hsi1, hsi2⟩, σ, -, I, D, hI, hD, hcovd⟩ := hcov
  have hIv := (hF.trace _ hI).1 _ _ _ _ rfl
  obtain ⟨u, hu, rfl⟩ := (hF.trace _ hD).2 _ _ _ _ rfl
  obtain ⟨o, ho⟩ := hF.inv.covered (.blake2b (dQ σ.R a.1 I)) (by
    rw [show s.cache (.blake2b (dQ σ.R a.1 I)) = some u from hu]; rfl)
  cases o with
  | true =>
    exfalso
    obtain ⟨M', k, v, I', hst, hx, hI'⟩ := hF.honD _ ho (dFinal_dQ _ _ _)
    injection hx with hx
    obtain ⟨hR, -, rfl⟩ := dQ_inj hx
    rw [← hR] at hI'
    have hM := iVal_inj _ hinj hiv hIv hI'
    subst hM
    have hmem := hsi1 _ _ _ hst
    rw [QueryLog.wasQueried_eq_decide_mem_map_fst] at hnq
    simp only [decide_eq_false_iff_not] at hnq
    exact hnq hmem
  | false =>
    refine ⟨hF.kept.trans hqs, dTag (.blake2b (dQ σ.R a.1 I)) u,
      mem_otherTags ho rfl (dFinal_dQ _ _ _) hu, fun t => ?_⟩
    obtain ⟨d', hd', h1, h2⟩ := hcovd t
    refine ⟨d', ?_, h1, h2⟩
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hd'
    obtain ⟨e, he, hed⟩ := List.mem_filterMap.mp hd
    obtain ⟨σe, hσe, hdv⟩ := Option.bind_eq_some_iff.mp hed
    obtain ⟨e0, he0, rfl⟩ := List.mem_map.mp he
    obtain ⟨k, v, hst, hR⟩ := hsi2 e0 he0 σe hσe
    obtain ⟨Ie, hIe, hD'⟩ := Option.bind_eq_some_iff.mp hdv
    obtain ⟨ue, hue, rfl⟩ := Option.map_eq_some_iff.mp hD'
    have hda := hacc _ hd
    obtain ⟨oe, hoe⟩ := hF.inv.covered (.blake2b (dQ σe.R a.1 Ie)) (by
      rw [show s.cache (.blake2b (dQ σe.R a.1 Ie)) = some ue from hue]; rfl)
    cases oe with
    | false =>
      exfalso
      rw [hR] at hIe hue hoe
      exact hg ⟨e0.1, k, v, Ie, ue, hst, hIe, hoe, hue, hda⟩
    | true =>
      refine List.mem_filter.mpr ⟨mem_histTags hoe rfl (dFinal_dQ _ _ _) hue, ?_⟩
      rw [keepLive_digestSig_eq hm]
      exact hda

/-- **The covered forgery of the twin** is at most the sum of the three events of `sibTwin`,
with the coverage event at live positions, for a regular key and an adversary within its budget
with at most `2^21` signing queries. -/
theorem prEvent_covT_le_regular {mode : Mode} (hm : mode = .regular)
    {A : Security.Compression.Adversary} {q qs : ℕ} (hA : A.QueryBound q qs)
    (hqs : qs ≤ 2 ^ 21) :
    Pr{let z ← runO (itsrTwin mode A) OwnedCache.empty}[CovT z.1.1.1 z.1.1.2.1 z.1.2] ≤
      Pr{let z ← runO (sibTwin mode A) OwnedCache.empty}[
        (GuessT mode z.1 z.2 ∧ ¬ Bad512 z.2) ∨ Bad512 z.2 ∨ CovEvR z.2] := by
  classical
  rw [itsrTwin, runO_bind, prEvent_bind_eq_tsum, prEvent_eq_tsum_ite]
  refine tsum_le_tsum fun z => ?_
  by_cases hz : z ∈ support (runO (sibTwin mode A) OwnedCache.empty)
  · split
    · exact mul_le_of_le_one_right' (prEvent_le_one _)
    · rename_i hF
      refine le_of_eq ?_
      rw [mul_eq_zero]
      refine .inr (prEvent_eq_zero_of_forall_mem_support _ _ fun out hout hE => hF ?_)
      have hout' : out ∈ support (runO (itsrTwin mode A) OwnedCache.empty) := by
        rw [itsrTwin, runO_bind, mem_support_bind_iff]
        exact ⟨z, hz, hout⟩
      have hacc := acc_itsrTwin mode A hout'
      have hf := factsTR_sibTwin hm hA hz
      rw [runO_map, support_map] at hout
      obtain ⟨w, hw, rfl⟩ := hout
      have hsi := hE.2.1
      have hd : ∀ e ∈ signedL z.1.2.1, ∀ σ, e.2.bind Signature.decode = some σ →
          ∃ D, digVal ⟨z.1.1.1, z.1.2.1.1⟩ z.2.cache σ.R e.1 = some D := fun e he σ hσ => by
        obtain ⟨e0, he0, rfl⟩ := List.mem_map.mp he
        obtain ⟨k, v, hst, hR⟩ := hsi.2 e0 he0 σ hσ
        rw [hR]
        exact hf.inv.cand _ _ _ hst
      rw [runO_digsX _ _ _ hd, support_pure, Set.mem_singleton_iff] at hw
      subst hw
      exact split_core_reg hm hqs hf hacc hE
  · simp [prEvent_eq_zero_of_not_mem_support _ hz]

/-! ## The covered digest, regular keys -/

/-- The budget of the log for an adversary within `(2/5) · 2^160` compressions and the signing budget
of a regular key: `kN q qs + 1 ≤ 2^159`. -/
theorem kN_succ_le_of_le {q qs : ℕ} (hq : 5 * q ≤ 2 * 2 ^ 160) (hqs : qs ≤ 2 ^ 21) :
    kN q qs + 1 ≤ 2 ^ 159 := by
  have h : qs * 2 ^ 96 ≤ 2 ^ 21 * 2 ^ 96 := Nat.mul_le_mul_right _ hqs
  rw [kN]
  omega

/-- **The covered digest of `game3` in the compression model, regular keys.** For an adversary
with at most `5 q ≤ 2 · 2^160` compressions and `qs ≤ 2^21` signing queries:

  `avg Pr[CoveredEv] ≤ 2 · 2^-160 · g3CountW mode A (ind dFinal) + 5 q · 2^-165 +
    (3 N² + N)/2^512`

with `N = kN q qs`. -/
theorem hop_covered_regular_of_le {mode : Mode} (hm : mode = .regular)
    {A : Security.Compression.Adversary} {q qs : ℕ} (hA : A.QueryBound q qs)
    (hq : 5 * q ≤ 2 * 2 ^ 160) (hqs : qs ≤ 2 ^ 21) :
    avg (fun g => Pr{let o ← game3 (hashesAt g) mode (stdAdv g A)}[
        CoveredEv (hashesAt g) mode o]) ≤
      2 * (1 / 2 ^ 160) * g3CountW mode A (fun x => if dFinal x = true then 1 else 0) +
        q * (5 / 2 ^ 165) +
        ((3 * (kN q qs * kN q qs) + kN q qs : ℕ) : ℝ≥0∞) / 2 ^ 512 :=
  hop_covered_regular hA
    (prEvent_guess_regular_le_g3CountW hm A (kN_succ_le_of_le hq hqs)
      (fun _ hz => length_bLog_sibTwin_le mode hA hz))
    (prEvent_covT_le_regular hm hA hqs)

end BonsaiProof.Compression
