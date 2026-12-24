import BonsaiProof.ROM.SharedBudget
import BonsaiProof.ROM.CoverageRegularBound

/-!
# Shared budget, regular keys: the target hits and the accepted randomizers

For a regular key, the target hits of `BonsaiProof/ROM/SharedBudget.lean` and the event that the
signer accepts a randomizer that the adversary prepared (`Coverage.BadAt`,
`BonsaiProof/ROM/CoverageRegularGuess.lean`) are bounded together by
`q / (2^160 - (q + 2^32))`, the bound that `Coverage.prEvent_badAt_le` gives for the second
event alone.

**Headline** (`prEvent_targetWin_or_badAt_le`). For an adversary of cost at most `q` with
`q + 2^32 < 2^160`, in the run of the direct finish of a regular key: the probability that the
adversary's output shows a collision of F, H or T, a digit-hash collision or the preimage of a
derived sibling, or that the run ends in a state that is not dirty with a signed message whose
accepted digest point has a non-honest owner, is at most `q / (2^160 - (q + 2^32))`.

**The two potentials charge different queries.** The potential of the accepted randomizers
(`Coverage.guessPot`) grows, in expectation, only at a fresh answer at a point of the digest D: a
fresh answer at another point adds no live pair (`Coverage.guessPot_record_le`). The potential of
the target hits charges the fresh answers at the points that are not message-dependent
(`Shared.JointHit`). So the two events are bounded by expectations of counts of disjoint sets of
queries of the adversary:

- `Coverage.expected_guessCount_le` (`BonsaiProof/ROM/CoverageRegularGuess.lean`):
  `guessPot + w/2^9 · (q − #D)` has non-increasing expectation over the adversary's stage, where
  `#D` is the number of digest points with a non-honest owner (`Coverage.otherDigests`).
- `Coverage.prEvent_badAt_le_tsum`: hence the probability of the event is at most the expectation of
  `w/2^9 · #D` at the end of the stage, and at the end of the run
  (`prEvent_suffix_badAt_le_tsum`; `badAt_stage_of_final` moves the event from the end of the
  run to the end of the stage).
- `Credit.prEvent_le` with `credit_freshHit` gives the expectation of `2^-160` times the
  number of charged samples for the target hits.

The two counts are together at most the number of hash queries with non-honest owners, and
`w/2^9 = 1 / (2^160 - (q + 2^32)) ≥ 2^-160`.
-/

open OracleSpec OracleComp ENNReal

namespace BonsaiProof.ROM

open BonsaiSpec.Scheme BonsaiSpec.Security.Oracle BonsaiSpec.Security.Games BonsaiProof.Scheme
  BonsaiProof.StandardModel BonsaiProof.ROM.Coverage

namespace Coverage

attribute [local irreducible] allPositions

variable {sk : SecretKey} {signed : List Bytes} {s : OwnedCache Owner hashSpec} {w : ℝ≥0∞}

/-! ## The adversary's stage -/

/-- **A prepared randomizer is accepted, with the count of the digest queries.** From a state
without message-dependent points and with no entry of the adversary, for an adversary with at
most `q` hash queries and `m + (q + 2^32) = 2^160`: the probability that the stage ends in a
state that is not dirty, with a signed message whose accepted digest point has a non-honest
owner, is at most the expectation of `1 / m` times the number of digest points that the adversary
sampled. -/
theorem prEvent_badAt_le_tsum (hmode : sk.mode = .regular) {α : Type}
    (oa : OracleComp (gameSpec + signSpec) α) {q m : ℕ}
    (hn : IsQueryBoundP oa (isHashQuery · = true) q) (hm0 : m ≠ 0)
    (hN : m + (q + 2 ^ 32) = 2 ^ 160)
    (h : RegInv sk [] s) (hq : otherCount Owner.honest s = 0) (hp : pairs sk (· ∉ []) s = 0) :
    Pr{let z ← advRun sk oa s}[¬ Dirty sk z.2 ∧ ∃ M ∈ msgsOf z.1.2, BadAt sk z.2 M] ≤
      ∑' z, Pr{let u ← advRun sk oa s}[u = z] *
        (1 / (m : ℝ≥0∞) * (otherDigests z.2 : ℕ)) := by
  classical
  have h29 : (2 : ℝ≥0∞) ^ 9 ≠ 0 := pow_ne_zero _ two_ne_zero
  have h29T : (2 : ℝ≥0∞) ^ 9 ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofNat_ne_top
  have hwq := BonsaiProof.Numerics.FinishConstants.weight_le h29 h29T hm0 hN
  rw [Nat.cast_pow, Nat.cast_ofNat] at hwq
  have hw' : (2 : ℝ≥0∞) ^ 9 / m * (1 / 2 ^ 9) = 1 / (m : ℝ≥0∞) := by
    rw [mul_comm, BonsaiProof.Numerics.FinishConstants.weight_cancel h29 h29T m]
  have hd0 : otherDigests s = 0 :=
    Nat.le_zero.mp ((otherDigests_le_otherCount _).trans hq.le)
  have hexp := expected_guessCount_le (w := 2 ^ 9 / m) (q := q) (b := q) hmode
    (ENNReal.div_ne_top h29T (Nat.cast_ne_zero.mpr hm0)) hwq oa hn h (by rw [hq, zero_add])
    (by rw [hd0, zero_add])
  have h0 : guessPot sk (2 ^ 9 / m) [] s = 0 := by
    have hb : ¬ ∃ M ∈ ([] : List Bytes), BadAt sk s M := by simp
    unfold guessPot
    rw [hp, ite_eq_right hb]
    simp
  unfold guessCount at hexp
  rw [h0, zero_add, hd0, Nat.sub_zero, hw'] at hexp
  simp only [mul_add] at hexp
  rw [tsum_add] at hexp
  -- the budget that is left, and the budget that is used
  have hfin : ∑' z, Pr{let u ← advRun sk oa s}[u = z] *
      (1 / (m : ℝ≥0∞) * ((q - otherDigests z.2 : ℕ) : ℝ≥0∞)) ≠ ⊤ :=
    ne_top_of_le_ne_top
      (ENNReal.mul_ne_top (by simp [Nat.cast_ne_zero.mpr hm0]) (ENNReal.natCast_ne_top q))
      (le_add_self.trans hexp)
  have hfull : 1 / (m : ℝ≥0∞) * (q : ℕ) ≤
      ∑' z, Pr{let u ← advRun sk oa s}[u = z] *
        (1 / (m : ℝ≥0∞) * ((q - otherDigests z.2 : ℕ) : ℝ≥0∞)) +
      ∑' z, Pr{let u ← advRun sk oa s}[u = z] *
        (1 / (m : ℝ≥0∞) * (otherDigests z.2 : ℕ)) := by
    rw [← tsum_add]
    refine le_trans (le_of_eq ?_) (tsum_le_tsum fun z => (?_ : Pr{let u ← advRun sk oa s}[u = z] *
      (1 / (m : ℝ≥0∞) * (q : ℕ)) ≤ _))
    · rw [ENNReal.tsum_mul_right, tsum_prEvent_eq_one, one_mul]
    · rw [← mul_add, ← mul_add, ← Nat.cast_add]
      exact mul_le_mul_right (mul_le_mul_right (Nat.cast_le.mpr (by omega)) _) _
  have hcost : ∀ z : (α × QueryLog signSpec) × OwnedCache Owner hashSpec,
      (¬ Dirty sk z.2 ∧ ∃ M ∈ msgsOf z.1.2, BadAt sk z.2 M) →
        1 ≤ guessPot sk (2 ^ 9 / m) ([] ++ msgsOf z.1.2) z.2 := by
    intro z hz
    rw [List.nil_append]
    unfold guessPot
    rw [ite_eq_right hz.1, ite_eq_left hz.2]
    exact le_self_add
  refine (prEvent_le_tsum_prEvent_mul_cost _ _ _ hcost).trans ?_
  refine ENNReal.le_of_add_le_add_right hfin ?_
  rw [add_comm (∑' z, Pr{let u ← advRun sk oa s}[u = z] *
    (1 / (m : ℝ≥0∞) * (otherDigests z.2 : ℕ)))]
  exact hexp.trans hfull

end Coverage

/-! ## The run -/

section Run

open Coverage

attribute [local irreducible] allPositions

variable {A : Adversary} {q qs : ℕ}
  {y : (Vector UInt8 40 × Node × SecretKey) × OwnedCache Owner hashSpec}

/-- **The event at the end of the run is the event at the end of the adversary's stage.** If a
state extends a state of the adversary's stage, is not dirty and has a signed message whose
accepted digest point has a non-honest owner, then so does the state of the stage. -/
theorem badAt_stage_of_final {sk : SecretKey} {signed : List Bytes}
    {s s' : OwnedCache Owner hashSpec} (hinv : RegInv sk signed s) (hs' : Sound s')
    (hlog : s.log <:+ s'.log) (hle : s.cache ≤ s'.cache)
    (hE : ¬ Dirty sk s' ∧ ∃ M ∈ signed, BadAt sk s' M) :
    ¬ Dirty sk s ∧ ∃ M ∈ signed, BadAt sk s M := by
  obtain ⟨hclean, M, hM, hbad⟩ := hE
  obtain ⟨r, hr⟩ := hinv.settled M hM
  exact ⟨fun hd => hclean (hd.mono hlog hle), M, hM, hbad.of_le hr hinv.sound hs' hlog hle⟩

/-- **The accepted randomizers on the rest of the run, with the count of the digest queries.**
From a state at the end of the phase before the adversary of a regular key: the probability that
the run ends in a state that is not dirty, with a signed message whose accepted digest point has
a non-honest owner, is at most the expectation of `1 / m` times the number of digest points with
a non-honest owner in the final state. -/
theorem prEvent_suffix_badAt_le_tsum (hA : A.QueryBound q qs) {m : ℕ} (hm0 : m ≠ 0)
    (hN : m + (q + 2 ^ 32) = 2 ^ 160) (hy : y ∈ support (directPrefix .regular)) :
    Pr{let z ← directSuffix A y}[
        ¬ Dirty z.1.sk z.2 ∧ ∃ M ∈ z.1.signedList.map Prod.fst, BadAt z.1.sk z.2 M] ≤
      ∑' z, Pr{let u ← directSuffix A y}[u = z] *
        (1 / (m : ℝ≥0∞) * (otherDigests z.2 : ℕ)) := by
  obtain ⟨hmode, -, hinv, hcount, hpairs⟩ := regInv_prefix hy
  have hsplit : directSuffix A y =
      advRun y.1.2.2 (A.main y.1.2.2.publicKey.encode) y.2 >>= fun a =>
        (simulateQ (ownedRomImpl Owner hashSpec) (do
          let valid ← tagged .verify
            (verify Hashes.oracle y.1.2.2.publicKey.encode a.1.1.1 a.1.1.2.1 a.1.1.2.2)
          return ({ K := y.1.1, S := y.1.2.1, sk := y.1.2.2, ctx := a.1.1.1, M := a.1.1.2.1,
                    sig := a.1.1.2.2, signed := a.1.2, valid } : Transcript))).run a.2 := by
    unfold directSuffix instrumentedSuffix advRun
    simp [simulateQ_bind, StateT.run_bind]
  rw [hsplit]
  -- the event of the final state is the event at the end of the adversary's stage
  refine (prEvent_bind_le_prefix _ _ _ (fun a => ¬ Dirty y.1.2.2 a.2 ∧
    ∃ M ∈ msgsOf a.1.2, BadAt y.1.2.2 a.2 M) fun a ha b hb hE => ?_).trans ?_
  · have hinva := regInv_advRun hmode _ hinv a ha
    rw [List.nil_append] at hinva
    have hsb : Sound b.2 := sound_of_mem_support_run _ hinva.sound hb
    obtain ⟨hlog, hle⟩ := le_of_mem_support_run _ hb
    have hb' := mem_support_of_mem_support_simulateQ_run _ _ _ hb
    simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hb'
    obtain ⟨_, -, hb'⟩ := hb'
    rw [hb'] at hE
    exact badAt_stage_of_final hinva hsb hlog hle hE
  -- the count of the digest queries grows over the final verification
  refine (prEvent_badAt_le_tsum hmode (A.main y.1.2.2.publicKey.encode)
    (isQueryBoundP_main hA _) hm0 hN hinv hcount hpairs).trans ?_
  exact tsum_prEvent_le_bind _ _ _ _ fun a _ b hb => mul_le_mul_right (Nat.cast_le.mpr
    (otherDigests_mono (le_of_mem_support_run _ hb).1)) _

/-- **One budget for the targets and the digest queries.** In the rest of a run of the direct
finish for an adversary of cost at most `q`: the fresh samples of non-honest owners at points
that are not message-dependent, and the digest points with a non-honest owner, are together at
most `q`. -/
theorem count_regular_le (hA : A.QueryBound q qs) {mode : Mode}
    (hy : y ∈ support (directPrefix mode))
    {z : Transcript × OwnedCache Owner hashSpec} (hz : z ∈ support (directSuffix A y)) :
    freshClassCount Owner.honest (fun t => !isMsgPoint t) y.2 z.2 +
      otherDigests z.2 ≤ q := by
  have hq : otherCount Owner.honest z.2 ≤ q := by
    have h := otherCount_le_of_mem_support_run Owner.honest
      (isQueryBoundP_instrumentedSuffix hA (fun _ => pure ()) y.1) y.2 hz
    rwa [(directPrefix_facts hy).count, zero_add] at h
  refine (add_le_add (freshClassCount_le Owner.honest _ y.2 z.2) le_rfl).trans
    ((countP_add_countP_le z.2.log _ _ (fun e => !Owner.honest e.1) (fun e _ h => ?_)
      (fun e _ h => ?_) fun e _ h h' => ?_).trans hq)
  · simp only [Bool.and_eq_true] at h
    exact h.1
  · simp only [Bool.and_eq_true] at h
    exact h.1
  · simp only [Bool.and_eq_true, Bool.not_eq_true'] at h h'
    rw [isMsgPoint_of_isRole h'.2 rfl] at h
    exact absurd h.2 (by simp)

/-- **The target hits and the accepted randomizers of a regular key, on one budget.** For an
adversary of cost at most `q` with `q + 2^32 < 2^160`, in the run of the direct finish of a
regular key: the probability that the adversary's output shows a collision of F, H or T, a
digit-hash collision or the preimage of a derived sibling, or that the run ends in a state that
is not dirty with a signed message whose accepted digest point has a non-honest owner, is at
most `q / (2^160 - (q + 2^32))`. A query to the digest D is charged for the live pair that it may
add, and every query at a point that is not message-dependent for the target of its point. -/
theorem prEvent_targetWin_or_badAt_le (hA : A.QueryBound q qs) (hlt : q + 2 ^ 32 < 2 ^ 160) :
    Pr{let z ← directRun .regular A}[
        (CollisionWin z ∨ ResidualWin .digitCollision z ∨ ResidualWin .siblingPreimage z) ∨
          (¬ Dirty z.1.sk z.2 ∧ ∃ M ∈ z.1.signedList.map Prod.fst, BadAt z.1.sk z.2 M)] ≤
      guessBound q := by
  refine prEvent_directRun_le_of_suffix fun y hy => ?_
  have hp := directPrefix_facts hy
  have hm0 : 2 ^ 160 - (q + 2 ^ 32) ≠ 0 := Nat.sub_ne_zero_of_lt hlt
  have hN : 2 ^ 160 - (q + 2 ^ 32) + (q + 2 ^ 32) = 2 ^ 160 := Nat.sub_add_cancel hlt.le
  -- the target hits
  have hF := (credit_freshHit (honest := Owner.honest)
    (cls := fun t => !isMsgPoint t) (ε := 1 / 2 ^ 160)
    (hit := Shared.JointHit y.1.2.2 y.2) (Shared.prEvent_jointHit_le _ _)
    (fun t u h => by simp [h.1]) y.2).prEvent_le
      (instrumentedSuffix A (fun _ => pure ()) y.1) y.2 (not_freshBad_self hp.logged)
  -- the accepted randomizers
  have hG := prEvent_suffix_badAt_le_tsum hA hm0 hN hy
  have hle : (1 : ℝ≥0∞) / 2 ^ 160 ≤ 1 / ((2 ^ 160 - (q + 2 ^ 32) : ℕ) : ℝ≥0∞) := by
    refine ENNReal.div_le_div_left ?_ 1
    have h : ((2 ^ 160 - (q + 2 ^ 32) : ℕ) : ℝ≥0∞) ≤ ((2 ^ 160 : ℕ) : ℝ≥0∞) :=
      Nat.cast_le.mpr (Nat.sub_le _ _)
    rwa [Nat.cast_pow, Nat.cast_ofNat] at h
  calc _ ≤ Pr{let z ← directSuffix A y}[
          FreshBad Owner.honest y.2 (Shared.JointHit y.1.2.2 y.2) z.2 ∨
            (¬ Dirty z.1.sk z.2 ∧ ∃ M ∈ z.1.signedList.map Prod.fst, BadAt z.1.sk z.2 M)] :=
        prEvent_mono_of_support _ _ _ fun z hz hE =>
          hE.imp (fun h => .inr (Shared.freshHit_of_targetWin hy hz h)) id
    _ ≤ _ := (prEvent_or_le _ _ _).trans (add_le_add hF hG)
    _ = ∑' z, Pr{let u ← directSuffix A y}[u = z] *
          (1 / 2 ^ 160 * (freshClassCount Owner.honest (fun t => !isMsgPoint t) y.2
              z.2 : ℕ) +
            1 / ((2 ^ 160 - (q + 2 ^ 32) : ℕ) : ℝ≥0∞) * (otherDigests z.2 : ℕ)) := by
        rw [← tsum_add]
        exact tsum_congr fun z => (mul_add _ _ _).symm
    _ ≤ guessBound q := tsum_prEvent_mul_le_of_forall_mem_support _ fun z hz => by
        refine (add_le_add (mul_le_mul_left hle _) le_rfl).trans ?_
        rw [← mul_add, ← Nat.cast_add, guessBound, one_div, mul_comm, ← div_eq_mul_inv]
        exact ENNReal.div_le_div_right (Nat.cast_le.mpr (count_regular_le hA hy hz)) _

end Run

end BonsaiProof.ROM
