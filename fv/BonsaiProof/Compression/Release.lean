import BonsaiProof.Compression.ExhaustBound
import BonsaiProof.Compression.ItsrRegSplit
import BonsaiProof.Compression.OpenCount
import BonsaiProof.Compression.AdvantageZero
import BonsaiProof.Compression.HopSeedPrf
import BonsaiProof.Compression.DigitCollWin
import BonsaiProof.Compression.EventTargets
import BonsaiProof.Compression.ChainColl
import BonsaiProof.Compression.OneFinalEvents
import BonsaiProof.Compression.OpenBad
import BonsaiProof.Compression.WalkCount
import BonsaiProof.Numerics.IcmEvents

/-!
# The compression model: the released bounds

The assembly of the proof in the compression model. It bounds the events of `game3`, the last
game of T6, one by one (`advantage_le_of_events` of
`BonsaiProof/Compression/EventAssembly.lean`), each at the hash family of a uniform compression
table and against a lazily sampled compression function, by `2^-160` times the expected number of
compression queries of a class. This file adds the bounds up.

**The accounting.** Write `t = q / 2^160`. A query can supply a target value and guess
a hidden input. Their combined weight is at most two. For each hidden family, testing
whether there are more than `j` queries of its shape needs only the first `j` answers of
that shape. The two transfers together cost at most `q (q − 1) / 2^320 ≤ t²`.
The WOTS comparison also pays `t · exhAvg ≤ t / 8192`.

The dyadic upper bounds on the exact NUM2 fractions contribute `3t/32` for custody
or `5t/32` for regular. The two other remainders cost at most `t/1024` each.
For either release, `c t ≤ 1` implies `t ≤ 2/5`, enough for the regular log bound
and for charging `t² ≤ 2t/5`. The case `q = 0` uses `advantage_eq_zero`.

- `udShape_iff`, `secShape_iff`, `fShape_iff`: the classes of F by the address of the block.
- `wEv`, `weightsEv_le`: **the weights at one query**, at most 2, and at most 1 for the hidden
  classes.
- `g3CountW_le_mul`: a weighted count of `game3` is at most the largest weight times `q`.
- `pErr`, `iErr`, `tErr`, `kErr`: the terms of the 512-bit chaining values of the hops. The
  summands of second order of G, `gErr`, are defined in `DigitCollWin.lean`.
- `etaIcm`, `eta_le`: the terms of lower order.
- `etaIcm_le`, `gErr_le_47`: the lower-order terms and the G and K contributions.
- `cost_range`, `cost_range_nat`: the common range where `c t ≤ 1`.
- `eventBounds`, `events_of`: **every event of `game3` in the compression model**, with its
  bound.
- `advantage_le_eventSum`: **the sum**, from a bound of the covered digest.
- `advantage_le_custody`, `advantage_le_regular`: the two key modes.
- `custodyBoundIcm`, `regularBoundIcm`: **the release statements `CustodyBoundC` at `c = 5/2`
  and `RegularBoundC` at `c = 41/16`, with `c₀ = 0` and the lower-order term 0.**
-/

open OracleSpec OracleComp ENNReal NNReal

namespace BonsaiProof.Compression

open BonsaiSpec BonsaiSpec.Scheme BonsaiSpec.Concrete.Blake2 BonsaiSpec.Security
  BonsaiSpec.Security.Compression BonsaiSpec.Security.Notions BonsaiProof.Scheme
  BonsaiProof.StandardModel BonsaiProof.StandardModel.Collection BonsaiProof.Generic.Wots
  BonsaiProof.ROM PRFScheme BonsaiProof.Numerics.IcmEvents

/-! ## The weights of the classes -/

/-- The indicator of a class, as a weight. -/
local macro:max "𝟙" cls:term:max : term => `(fun x => if $cls x = true then 1 else 0)

section Weights

theorem gFinal_blake2b (y : Input UInt64) : gFinal (.blake2b y) = false := rfl

theorem gFinal_of_counter_ne {y : Input UInt32} (h : y.t ≠ counter 66) :
    gFinal (.blake2s y) = false := by
  rw [gFinal, gFin, ite_eq_right fun hp => h hp.2.1]
  rfl

theorem udShape_iff {K : Address → Prop} {y : Input UInt32} {A : Address} {X : Node}
    (hf : y.f = true) (ht : y.t = counter 106) (hm : y.m = fBlock A X) :
    udShape K (.blake2s y) = true ↔ K A := by
  rw [udShape]
  simp only [hf, ht, Bool.true_and, decide_true, decide_eq_true_eq]
  constructor
  · rintro ⟨A', X', h⟩
    rw [(fBlock_inj (hm.symm.trans h)).1]
    exact A'.2
  · exact fun h => ⟨⟨A, h⟩, X, hm⟩

theorem secShape_iff {y : Input UInt32} {A : Address} {X : Node}
    (hf : y.f = true) (ht : y.t = counter 106) (hm : y.m = fBlock A X) :
    secShape (.blake2s y) = true ↔ IsSecretAddr A := by
  rw [secShape]
  simp only [hf, ht, Bool.true_and, decide_true, decide_eq_true_eq]
  constructor
  · rintro ⟨A', X', h⟩
    rw [(fBlock_inj (hm.symm.trans h)).1]
    exact A'.2
  · exact fun h => ⟨⟨A, h⟩, X, hm⟩

theorem fShape_iff {y : Input UInt32} {A : Address} {X : Node}
    (hf : y.f = true) (ht : y.t = counter 106) (hm : y.m = fBlock A X) :
    fShape (.blake2s y) = true ↔ A.type = .fors := by
  rw [fShape]
  simp only [hf, ht, Bool.true_and, decide_true, decide_eq_true_eq]
  constructor
  · rintro ⟨A', X', hA', h⟩
    rw [(fBlock_inj (hm.symm.trans h)).1]
    exact hA'
  · exact fun h => ⟨A, X, h, hm⟩

/-- The two classes of T and the class of the finals of D have three different counters. -/
theorem tShape_dFinal_disjoint (y : Input UInt64) :
    (dFinal (.blake2b y) = true → tShape 18 (.blake2b y) = false ∧
      tShape 53 (.blake2b y) = false) ∧
    (tShape 18 (.blake2b y) = true → tShape 53 (.blake2b y) = false) := by
  have h1 : (counter 104 : Fin (2 ^ (2 * Word.w UInt64))) ≠ counter (tlT 18) := fun e =>
    absurd (counter_inj_small (by norm_num) (by norm_num [tlT]) e) (by norm_num [tlT])
  have h2 : (counter 104 : Fin (2 ^ (2 * Word.w UInt64))) ≠ counter (tlT 53) := fun e =>
    absurd (counter_inj_small (by norm_num) (by norm_num [tlT]) e) (by norm_num [tlT])
  have h3 : (counter (tlT 18) : Fin (2 ^ (2 * Word.w UInt64))) ≠ counter (tlT 53) := fun e =>
    absurd (counter_inj_small (by norm_num [tlT]) (by norm_num [tlT]) e) (by norm_num [tlT])
  simp only [dFinal, tShape, Bool.and_eq_true, decide_eq_true_eq, Bool.and_eq_false_iff,
    decide_eq_false_iff_not]
  refine ⟨fun h => ⟨.inr ?_, .inr ?_⟩, fun h => .inr ?_⟩
  · rw [h.1.2]; exact h1
  · rw [h.1.2]; exact h2
  · rw [h.2]; exact h3

/-- The weight of a query in the event route: one for each target class, with the weight `wD` on
the finals of D, and one more for each class of hidden inputs, F at a chain address and F at a
FORS leaf. -/
noncomputable def wEv (mode : Mode) (wD : ℕ) (x : Security.Compression.Query) : ℕ :=
  (if secShape x = true then 1 else 0) + (if keyShape x = true then 1 else 0) +
    wD * (if dFinal x = true then 1 else 0) + 2 * (if fShape x = true then 1 else 0) +
    (if hShape x = true then 1 else 0) + (if sibShape mode x = true then 1 else 0) +
    (if tShape 18 x = true then 1 else 0) + (if tShape 53 x = true then 1 else 0) +
    2 * (if udShape chainK x = true then 1 else 0) + (if gFinal x = true then 1 else 0)

/-- **The weights at one query.** For a weight of at most 2 on the finals of D, the classes of
one query have at most the weight 2 together, and the two classes of hidden inputs at most the
weight 1. The classes of F are told apart by the type of the address, those of BLAKE2s by the
counter (106 for F, 126 for H and the siblings, 66 for G); of BLAKE2b, a final of D is no key
block of SK.prf (`keyShape_of_dFinal`) and no final of T, and the two classes of T have
different counters. -/
theorem weightsEv_le (mode : Mode) {wD : ℕ} (hwD : wD ≤ 2) (x : Security.Compression.Query) :
    wEv mode wD x ≤ 2 ∧
      (if udShape chainK x = true then 1 else 0) + (if fShape x = true then 1 else 0) ≤ 1 := by
  cases x with
  | blake2b y =>
    obtain ⟨hd, ht⟩ := tShape_dFinal_disjoint y
    have hk : ∀ K : Address → Prop, udShape K (.blake2b y) = false := fun K => udShape_blake2b y
    simp only [wEv, hk, secShape_blake2b, fShape_blake2b, hShape_blake2b, sibShape_blake2b,
      gFinal_blake2b]
    by_cases h1 : dFinal (.blake2b y) = true
    · simp only [h1, (hd h1).1, (hd h1).2, keyShape_of_dFinal h1, ↓reduceIte, Bool.false_eq_true]
      omega
    · by_cases h2 : tShape 18 (.blake2b y) = true
      · simp only [h1, h2, ht h2, ↓reduceIte, Bool.false_eq_true]
        split_ifs <;> omega
      · simp only [h1, h2, ↓reduceIte, Bool.false_eq_true]
        split_ifs <;> omega
  | blake2s y =>
    have hk : keyShape (.blake2s y) = false := rfl
    have hd : dFinal (.blake2s y) = false := rfl
    have ht : ∀ n, tShape n (.blake2s y) = false := fun _ => rfl
    simp only [wEv, hk, hd, ht]
    by_cases h : y.f = true ∧ y.t = counter 106
    · obtain ⟨hf, hc⟩ := h
      have hH : hShape (.blake2s y) = false :=
        hShape_of_counter_ne (by rw [hc]; exact counter_106_ne_126)
      have hS : sibShape mode (.blake2s y) = false :=
        sibShape_of_counter_ne (by rw [hc]; exact counter_106_ne_126)
      have hG : gFinal (.blake2s y) = false :=
        gFinal_of_counter_ne (by rw [hc]; exact fun e => counter_66_ne e.symm)
      simp only [hH, hS, hG]
      by_cases hm : ∃ (A : Address) (X : Node), y.m = fBlock A X
      · obtain ⟨A, X, hm⟩ := hm
        simp only [udShape_iff hf hc hm, secShape_iff hf hc hm, fShape_iff hf hc hm, chainK,
          IsSecretAddr, Bool.false_eq_true, ↓reduceIte, mul_zero, add_zero]
        cases A.type <;> simp only [reduceCtorEq, or_self, or_true, true_or, ↓reduceIte] <;>
          omega
      · have hn : ∀ K : Address → Prop, udShape K (.blake2s y) = false := fun K => by
          rw [udShape]
          simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
          exact .inr fun ⟨A, X, h⟩ => hm ⟨A.1, X, h⟩
        have hs : secShape (.blake2s y) = false := by
          rw [secShape]
          simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
          exact .inr fun ⟨A, X, h⟩ => hm ⟨A.1, X, h⟩
        have hF : fShape (.blake2s y) = false := by
          rw [fShape]
          simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
          exact .inr fun ⟨A, X, _, h⟩ => hm ⟨A, X, h⟩
        simp [hn, hs, hF]
    · have hn : ∀ K : Address → Prop, udShape K (.blake2s y) = false := fun K => by
        by_cases hf : y.f = true
        · exact udShape_of_counter_ne fun hc => h ⟨hf, hc⟩
        · exact udShape_of_not_final (Bool.eq_false_iff.mpr hf)
      have hs : secShape (.blake2s y) = false := by
        by_cases hf : y.f = true
        · exact secShape_of_counter_ne fun hc => h ⟨hf, hc⟩
        · exact secShape_of_not_final (Bool.eq_false_iff.mpr hf)
      have hF : fShape (.blake2s y) = false := by
        by_cases hf : y.f = true
        · exact fShape_of_counter_ne fun hc => h ⟨hf, hc⟩
        · exact fShape_of_not_final (Bool.eq_false_iff.mpr hf)
      simp only [hn, hs, hF, Bool.false_eq_true, ↓reduceIte, mul_zero, add_zero, zero_add]
      by_cases hg : y.t = counter 66
      · have hH : hShape (.blake2s y) = false :=
          hShape_of_counter_ne (by rw [hg]; exact counter_66_ne_126)
        have hS : sibShape mode (.blake2s y) = false :=
          sibShape_of_counter_ne (by rw [hg]; exact counter_66_ne_126)
        simp only [hH, hS, Bool.false_eq_true, ↓reduceIte, zero_add]
        split_ifs <;> omega
      · simp only [gFinal_of_counter_ne hg, Bool.false_eq_true, ↓reduceIte, add_zero]
        split_ifs <;> omega

end Weights

/-! ## The counts -/

section Counts

variable (mode : Mode) (A : Security.Compression.Adversary) {q qs : ℕ}

/-- A weighted count of `game3` is at most the largest weight times the cost of the
adversary. -/
theorem g3CountW_le_mul (hA : A.QueryBound q qs) {wt : Security.Compression.Query → ℕ} {W : ℕ}
    (hW : ∀ x, wt x ≤ W) : g3CountW mode A wt ≤ (W : ℝ≥0∞) * q := by
  refine tsum_prEvent_mul_le_of_forall_mem_support _ fun z hz => ?_
  rw [← Nat.cast_mul, Nat.cast_le]
  exact (wtSum_le hW z.2).trans (Nat.mul_le_mul_left W (length_out3_le mode A hA hz))

end Counts

/-! ## The terms of lower order -/

/-- The term of the 512-bit chaining values of the hop for SK.prf. -/
noncomputable def pErr (q qs : ℕ) : ℝ≥0∞ :=
  1 / 2 ^ 160 * (kN q qs * (2 * (1 / 2 ^ 512) * kN q qs)) +
    1 / 2 ^ 512 * (kN q qs * (kN q qs + kN q qs + 2) : ℕ)

/-- The term of the 512-bit chaining values of the first digest stage I. -/
noncomputable def iErr (q qs : ℕ) : ℝ≥0∞ :=
  ((3 * (kN q qs * kN q qs) + kN q qs : ℕ) : ℝ≥0∞) / 2 ^ 512

/-- The term of the 512-bit chaining values of T, for T over 18 and over 53 nodes each. -/
noncomputable def tErr (q qs : ℕ) : ℝ≥0∞ :=
  (nT q qs * nT q qs : ℕ) * (1 / 2 ^ 512) +
    ((1 : ℕ) * (1 / 2 ^ 512) * nT q qs + (nT q qs * nT q qs : ℕ) * (1 / 2 ^ 512))

/-- The part of the bound of the hop for `K` that does not grow with `q` alone. -/
noncomputable def kErr (q qs : ℕ) : ℝ≥0∞ :=
  (33 + 2 ^ 64 + qs * 2 ^ 96 : ℕ) * (1 / 2 ^ 320) +
    1 / 2 ^ 512 * ((33 + kN q qs) * (33 + kN q qs + (33 + kN q qs) + 1) : ℕ)

/-- **The terms of lower order**: `2^-171` for the exhausted counter searches and the key `K`,
and the 512-bit chaining values of BLAKE2b, of which a game of the proof has at most
`q + qs · 2^96 + 2^98`. -/
noncomputable def etaIcm (q qs : ℕ) : ℝ≥0∞ :=
  1 / 2 ^ 171 + ((q + qs * 2 ^ 96 + 2 ^ 98) ^ 2 : ℕ) / 2 ^ 507

section Numbers

/-- The bound of the hop for `K`: the term `q / 2^320`, which is of second order, and the
rest. -/
theorem keyErr_eq (q qs : ℕ) :
    keyErr (33 + kN q qs) (33 + kN q qs) =
      (q : ℝ≥0∞) * (1 / 2 ^ 160) * (1 / 2 ^ 160) + kErr q qs := by
  have e : 33 + kN q qs = q + (33 + 2 ^ 64 + qs * 2 ^ 96) := by
    unfold kN
    omega
  have e2 : (1 : ℝ≥0∞) / 2 ^ 320 = 1 / 2 ^ 160 * (1 / 2 ^ 160) := inv_two_pow_add 160 160
  rw [keyErr, kErr]
  nth_rewrite 1 [e]
  rw [Nat.cast_add, e2]
  ring

/-- **The size of the summands of second order of G and of `K`**: below `2^-47 · t` for
`q ≤ 2^160`. The largest part is the second preimage of a chaining value of the first stage,
`q_G · 2^16 · q / 2^256`. -/
theorem gErr_le_47 {q : ℕ} (hq : q ≤ 2 ^ 160) :
    gErr q + (q : ℝ≥0∞) * (1 / 2 ^ 160) * (1 / 2 ^ 160) ≤
      1 / 2 ^ 47 * ((q : ℝ≥0∞) * (1 / 2 ^ 160)) := by
  let N := Generic.TargetCounts.qG Generic.TargetCounts.bonsai
  let t := (q : ℝ≥0∞) * (1 / 2 ^ 160)
  have ht : t ≤ 1 :=
    (natCast_mul_inv_le (m := 0) (by rw [pow_zero, mul_one]; exact hq)).trans_eq (by norm_num)
  have hcoeff : ((2 ^ 32 + N * 2 ^ 16 + N + 1 : ℕ) : ℝ≥0∞) * (1 / 2 ^ 96) ≤ 1 / 2 ^ 47 :=
    natCast_mul_inv_le (by unfold N; rw [Generic.TargetCounts.bonsai_qG]; norm_num)
  have he : (1 : ℝ≥0∞) / 2 ^ 256 = 1 / 2 ^ 96 * (1 / 2 ^ 160) := inv_two_pow_add 96 160
  calc
    gErr q + (q : ℝ≥0∞) * (1 / 2 ^ 160) * (1 / 2 ^ 160)
        = (((2 ^ 32 + N : ℕ) : ℝ≥0∞) * t + ((N * 2 ^ 16 : ℕ) : ℝ≥0∞)) *
            (1 / 2 ^ 96) * t + t * (1 / 2 ^ 160) := by
          rw [gErr, he, Nat.cast_add]
          unfold N t
          ring
    _ ≤ (((2 ^ 32 + N : ℕ) : ℝ≥0∞) * 1 + ((N * 2 ^ 16 : ℕ) : ℝ≥0∞)) *
            (1 / 2 ^ 96) * t + t * (1 / 2 ^ 96) := by
          have hi : (1 : ℝ≥0∞) / 2 ^ 160 ≤ 1 / 2 ^ 96 := inv_two_pow_le (by decide)
          gcongr
    _ = ((2 ^ 32 + N * 2 ^ 16 + N + 1 : ℕ) : ℝ≥0∞) * (1 / 2 ^ 96) * t := by
          simp only [Nat.cast_add, Nat.cast_one]
          ring
    _ ≤ _ := mul_le_mul_left hcoeff t

set_option exponentiation.threshold 600 in
/-- **The terms of lower order are at most `t / 2^10`** for an adversary with `1 ≤ q ≤ 2^160`
and at most `2^28` signing queries: `2^-171 ≤ 2^-11 · t`, and the 512-bit chaining values are
below `2^-96 · t`. -/
theorem etaIcm_le {q qs : ℕ} (hq1 : 1 ≤ q) (hq : q ≤ 2 ^ 160) (hqs : qs ≤ 2 ^ 28) :
    etaIcm q qs ≤ 1 / 2 ^ 10 * ((q : ℝ≥0∞) * (1 / 2 ^ 160)) := by
  have hN : (q + qs * 2 ^ 96 + 2 ^ 98) ^ 2 ≤ q * 2 ^ 251 :=
    calc (q + qs * 2 ^ 96 + 2 ^ 98) ^ 2 ≤ (q + 2 ^ 125) ^ 2 :=
          Nat.pow_le_pow_left (by omega) 2
      _ = q * q + 2 ^ 126 * q + 2 ^ 250 := by ring
      _ ≤ q * 2 ^ 160 + 2 ^ 126 * q + q * 2 ^ 250 :=
          Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left q hq) le_rfl)
            (Nat.le_mul_of_pos_left _ hq1)
      _ ≤ q * 2 ^ 251 := by omega
  have e : (1 : ℝ≥0∞) / 2 ^ 171 = 1 / 2 ^ 11 * (1 / 2 ^ 160) := inv_two_pow_add 11 160
  have h1 : (1 : ℝ≥0∞) / 2 ^ 171 ≤ (q : ℝ≥0∞) * (1 / 2 ^ 171) :=
    le_mul_of_one_le_left zero_le (by exact_mod_cast hq1)
  have h2 : (((q + qs * 2 ^ 96 + 2 ^ 98) ^ 2 : ℕ) : ℝ≥0∞) / 2 ^ 507 ≤
      (q : ℝ≥0∞) * (1 / 2 ^ 171) := by
    have e2 : (1 : ℝ≥0∞) / 2 ^ 507 = 1 / 2 ^ 336 * (1 / 2 ^ 171) := inv_two_pow_add 336 171
    have h3 : ((2 ^ 251 : ℕ) : ℝ≥0∞) * (1 / 2 ^ 336) ≤ 1 :=
      (natCast_mul_inv_le (m := 0) (by norm_num)).trans_eq (by norm_num)
    calc (((q + qs * 2 ^ 96 + 2 ^ 98) ^ 2 : ℕ) : ℝ≥0∞) / 2 ^ 507
        ≤ ((q * 2 ^ 251 : ℕ) : ℝ≥0∞) * (1 / 2 ^ 507) := by
          rw [← mul_one_div]
          exact mul_le_mul_left (Nat.cast_le.2 hN) _
      _ = (q : ℝ≥0∞) * (1 / 2 ^ 171) * (((2 ^ 251 : ℕ) : ℝ≥0∞) * (1 / 2 ^ 336)) := by
          rw [e2]
          push_cast
          ring
      _ ≤ (q : ℝ≥0∞) * (1 / 2 ^ 171) * 1 := by gcongr
      _ = (q : ℝ≥0∞) * (1 / 2 ^ 171) := mul_one _
  have e10 : (1 : ℝ≥0∞) / 2 ^ 10 = 2 ^ 1 * (1 / 2 ^ (1 + 10)) := (two_pow_mul_inv 1 10).symm
  calc etaIcm q qs ≤ (q : ℝ≥0∞) * (1 / 2 ^ 171) + (q : ℝ≥0∞) * (1 / 2 ^ 171) :=
        add_le_add h1 h2
    _ = 1 / 2 ^ 10 * ((q : ℝ≥0∞) * (1 / 2 ^ 160)) := by
        rw [e10, e]
        ring

/-- The common nontrivial range of the two profiles. -/
theorem cost_range {c : ℝ≥0} (hc : 5 / 2 ≤ c) {q : ℕ}
    (ht : (c : ℝ≥0∞) * ((q : ℝ≥0∞) * (1 / 2 ^ 160)) ≤ 1) :
    (q : ℝ≥0∞) * (1 / 2 ^ 160) ≤ ((2 / 5 : ℝ≥0) : ℝ≥0∞) := by
  have h : (1 : ℝ≥0) ≤ 2 / 5 * c := by
    exact le_trans (by norm_num : (1 : ℝ≥0) ≤ 2 / 5 * (5 / 2)) (mul_le_mul_right hc _)
  have h' : (1 : ℝ≥0∞) ≤ ((2 / 5 : ℝ≥0) : ℝ≥0∞) * c := by exact_mod_cast h
  refine (le_mul_of_one_le_left zero_le h').trans ?_
  rw [mul_assoc]
  exact mul_le_of_le_one_right' ht

theorem cost_range_nat {q : ℕ}
    (h : (q : ℝ≥0∞) * (1 / 2 ^ 160) ≤ ((2 / 5 : ℝ≥0) : ℝ≥0∞)) :
    5 * q ≤ 2 * 2 ^ 160 := by
  rw [ENNReal.coe_div (by norm_num), mul_one_div, ENNReal.le_div_iff_mul_le
    (.inl (by norm_num)) (.inl (by simp)), mul_comm, ← mul_div_assoc,
    ENNReal.div_le_iff (by positivity) (by simp)] at h
  exact_mod_cast h

/-- **The terms of lower order are at most `etaIcm`**, for at most `2^28` signing queries. -/
theorem eta_le {q qs : ℕ} (hqs : qs ≤ 2 ^ 28) {E : ℝ≥0∞} (hE : E ≤ 1 / 2 ^ 173) :
    kErr q qs + pErr q qs + iErr q qs + (tErr q qs + tErr q qs) +
      (E + E + 1 / 2 ^ 173) ≤ etaIcm q qs := by
  set N : ℕ := q + qs * 2 ^ 96 + 2 ^ 98 with hN
  have hk : kN q qs ≤ N := by
    unfold kN
    omega
  have hm : 33 + kN q qs ≤ N := by
    unfold kN
    omega
  have hn : nT q qs ≤ N := nT_le.trans (by omega)
  have h1 : 1 ≤ N := by omega
  have hu : (1 : ℝ≥0∞) / 2 ^ 160 ≤ 1 := (inv_two_pow_le (Nat.zero_le 160)).trans_eq (by norm_num)
  -- The constants.
  have c1 : ((33 + 2 ^ 64 + qs * 2 ^ 96 : ℕ) : ℝ≥0∞) * (1 / 2 ^ 320) ≤ 1 / 2 ^ 173 :=
    natCast_mul_inv_le (by omega)
  have c4 : (1 : ℝ≥0∞) / 2 ^ 173 + (E + E + 1 / 2 ^ 173) ≤ 1 / 2 ^ 171 := by
    calc (1 : ℝ≥0∞) / 2 ^ 173 + (E + E + 1 / 2 ^ 173)
        ≤ 1 / 2 ^ 173 + (1 / 2 ^ 173 + 1 / 2 ^ 173 + 1 / 2 ^ 173) := by gcongr
      _ = 2 ^ 2 * (1 / 2 ^ (2 + 171)) := by ring
      _ = 1 / 2 ^ 171 := two_pow_mul_inv 2 171
  -- The terms of the 512-bit chaining values.
  have n1 : (33 + kN q qs) * (33 + kN q qs + (33 + kN q qs) + 1) ≤ 3 * N ^ 2 :=
    (Nat.mul_le_mul hm (show 33 + kN q qs + (33 + kN q qs) + 1 ≤ N + N + N by omega)).trans_eq
      (by ring)
  have n2 : 2 * (kN q qs * kN q qs) ≤ 2 * N ^ 2 :=
    (Nat.mul_le_mul_left 2 (Nat.mul_le_mul hk hk)).trans_eq (by ring)
  have n3 : kN q qs * (kN q qs + kN q qs + 2) ≤ 4 * N ^ 2 :=
    (Nat.mul_le_mul hk (show kN q qs + kN q qs + 2 ≤ N + N + N + N by omega)).trans_eq (by ring)
  have n4 : 3 * (kN q qs * kN q qs) + kN q qs ≤ 4 * N ^ 2 := by
    have h2 := Nat.mul_le_mul hk hk
    have h3 := hk.trans (Nat.le_mul_self N)
    rw [sq]
    omega
  have n5 : nT q qs * nT q qs + nT q qs + nT q qs * nT q qs ≤ 3 * N ^ 2 := by
    have h2 := Nat.mul_le_mul hn hn
    have h3 := hn.trans (Nat.le_mul_self N)
    rw [sq]
    omega
  have hp : pErr q qs ≤ ((2 * N ^ 2 + 4 * N ^ 2 : ℕ) : ℝ≥0∞) * (1 / 2 ^ 512) := by
    calc pErr q qs
        ≤ 1 * (kN q qs * (2 * (1 / 2 ^ 512) * kN q qs)) +
          1 / 2 ^ 512 * (kN q qs * (kN q qs + kN q qs + 2) : ℕ) := by
          rw [pErr]
          gcongr
      _ = ((2 * (kN q qs * kN q qs) : ℕ) : ℝ≥0∞) * (1 / 2 ^ 512) +
          ((kN q qs * (kN q qs + kN q qs + 2) : ℕ) : ℝ≥0∞) * (1 / 2 ^ 512) := by
          push_cast
          ring
      _ ≤ ((2 * N ^ 2 : ℕ) : ℝ≥0∞) * (1 / 2 ^ 512) + ((4 * N ^ 2 : ℕ) : ℝ≥0∞) * (1 / 2 ^ 512) :=
          add_le_add (mul_le_mul_left (Nat.cast_le.2 n2) _) (mul_le_mul_left (Nat.cast_le.2 n3) _)
      _ = _ := by
          push_cast
          ring
  have hi : iErr q qs ≤ ((4 * N ^ 2 : ℕ) : ℝ≥0∞) * (1 / 2 ^ 512) := by
    rw [iErr, ← mul_one_div]
    exact mul_le_mul_left (Nat.cast_le.2 n4) _
  have hT : tErr q qs ≤ ((3 * N ^ 2 : ℕ) : ℝ≥0∞) * (1 / 2 ^ 512) := by
    have e : tErr q qs = ((nT q qs * nT q qs + nT q qs + nT q qs * nT q qs : ℕ) : ℝ≥0∞) *
        (1 / 2 ^ 512) := by
      rw [tErr]
      push_cast
      ring
    rw [e]
    exact mul_le_mul_left (Nat.cast_le.2 n5) _
  have hK : kErr q qs ≤ 1 / 2 ^ 173 + ((3 * N ^ 2 : ℕ) : ℝ≥0∞) * (1 / 2 ^ 512) := by
    rw [kErr, mul_comm (1 / 2 ^ 512)]
    exact add_le_add c1 (mul_le_mul_left (Nat.cast_le.2 n1) _)
  have e32 : ((N ^ 2 : ℕ) : ℝ≥0∞) / 2 ^ 507 =
      (2 : ℝ≥0∞) ^ 5 * (1 / 2 ^ (5 + 507)) * (N ^ 2 : ℕ) := by
    rw [two_pow_mul_inv, mul_comm, mul_one_div]
  calc kErr q qs + pErr q qs + iErr q qs + (tErr q qs + tErr q qs) +
        (E + E + 1 / 2 ^ 173)
      ≤ (1 / 2 ^ 173 + ((3 * N ^ 2 : ℕ) : ℝ≥0∞) * (1 / 2 ^ 512)) +
          ((2 * N ^ 2 + 4 * N ^ 2 : ℕ) : ℝ≥0∞) * (1 / 2 ^ 512) +
          ((4 * N ^ 2 : ℕ) : ℝ≥0∞) * (1 / 2 ^ 512) +
          (((3 * N ^ 2 : ℕ) : ℝ≥0∞) * (1 / 2 ^ 512) + ((3 * N ^ 2 : ℕ) : ℝ≥0∞) * (1 / 2 ^ 512)) +
          (E + E + 1 / 2 ^ 173) := by gcongr
    _ = (1 / 2 ^ 173 + (E + E + 1 / 2 ^ 173)) + 19 * (1 / 2 ^ 512) * (N ^ 2 : ℕ) := by
        push_cast
        ring
    _ ≤ 1 / 2 ^ 171 + 2 ^ 5 * (1 / 2 ^ (5 + 507)) * (N ^ 2 : ℕ) := by
        gcongr
        norm_num
    _ = etaIcm q qs := by rw [etaIcm, ← e32]

end Numbers

/-! ## The sum -/

section Sum

variable (mode : Mode) {A : Security.Compression.Adversary} {q qs : ℕ}

/-- **The bounds of the fields of `Events`**, for an adversary of cost `q` with `qs` signing
queries, with the bound `Cov` of the covered digest. -/
noncomputable def eventBounds (A : Security.Compression.Adversary) (q qs : ℕ) (Cov : ℝ≥0∞) :
    EventBounds where
  key := keyErr (33 + kN q qs) (33 + kN q qs)
  seedPrf := 1 / 2 ^ 160 * classCount secShape (game2P mode A) + prfErr mode A (kN q qs) (kN q qs)
  covered := Cov
  tree := 1 / 2 ^ 160 * g3CountW mode A 𝟙hShape
  sibling := 1 / 2 ^ 160 * g3CountW mode A 𝟙(sibShape mode)
  roots := 1 / 2 ^ 160 * g3CountW mode A 𝟙(tShape 18) + tErr q qs
  otsKey := 1 / 2 ^ 160 * g3CountW mode A 𝟙(tShape 53) + tErr q qs
  leaf := 1 / 2 ^ 160 * g3CountW mode A 𝟙fShape
  chain := 1 / 2 ^ 160 * g3CountW mode A 𝟙(udShape chainK)
  digit := 1 / 2 ^ 160 * g3CountW mode A 𝟙gFinal + gErr q
  hiddenChain := walkErr mode A
  unrevealed := openErr mode A
  exhausted := 1 / 2 ^ 173

/-- **Every field of `Events`** with the bounds `eventBounds`, from a bound of the covered
digest. -/
theorem events_of (hA : A.QueryBound q qs) {Cov : ℝ≥0∞} (hcov : avgEv mode A CoveredEv ≤ Cov) :
    Events mode A (eventBounds mode A q qs Cov) where
  key := hop_key_closed hA
  seedPrf := hop_seed_prf hA mode
  covered := hcov
  tree := avg_treeColl_le mode A hA
  sibling := avg_sibling_le mode A hA
  roots := avg_rootsColl_le mode A hA
  otsKey := avg_otsKeyColl_le mode A hA
  leaf := avg_leafColl_le mode A hA
  chain := avg_chainColl_le mode A hA
  digit := avg_digitColl_le mode A hA
  hiddenChain := avg_hiddenChain_le mode A
  unrevealed := avg_unrevealed_le mode A
  exhausted := avg_anyExhausted_le mode A

/-- `1/512 = 1/2^10 + 1/2^10`. -/
theorem coe_inv_512 : ((1 / 512 : ℝ≥0) : ℝ≥0∞) = 1 / 2 ^ 10 + 1 / 2 ^ 10 := by
  have e : ((1 / 512 : ℝ≥0) : ℝ≥0∞) = 1 / 2 ^ 9 := by
    rw [ENNReal.coe_div (by norm_num)]
    norm_num
  rw [e, ← two_mul, ← two_pow_mul_inv 1 9, pow_one]

/-- `1/8192 = 1/2^13`. -/
theorem coe_inv_8192 : ((1 / 8192 : ℝ≥0) : ℝ≥0∞) = 1 / 2 ^ 13 := by
  rw [ENNReal.coe_div (by norm_num)]
  norm_num

/-- Sum the event bounds, charging the two prefix sums once. -/
theorem advantage_le_eventSum (hA : A.QueryBound q qs) (hqs : qs ≤ 2 ^ 28) (hq1 : 1 ≤ q)
    {c sc : ℝ≥0} (hc : 5 / 2 ≤ c)
    (hcs : 2 + 2 / 5 + 1 / 8192 + (sc + 1 / 512) ≤ c)
    (ht : (c : ℝ≥0∞) * ((q : ℝ≥0∞) * (1 / 2 ^ 160)) ≤ 1) {wD : ℕ} (hwD : wD ≤ 2)
    {Rc : ℝ≥0∞} (hRc : Rc ≤ sc * ((q : ℝ≥0∞) * (1 / 2 ^ 160)))
    (hcov : avgEv mode A CoveredEv ≤
      wD * (1 / 2 ^ 160 * g3CountW mode A 𝟙dFinal) + Rc + iErr q qs) :
    Security.Compression.advantage mode A ≤ c * ((q : ℝ≥0∞) * (1 / 2 ^ 160)) := by
  have ht' := cost_range hc ht
  have hq : q ≤ 2 ^ 160 := by have := cost_range_nat ht'; omega
  set t : ℝ≥0∞ := (q : ℝ≥0∞) * (1 / 2 ^ 160) with ht_def
  refine (advantage_le_of_events (events_of mode hA hcov)).trans ?_
  -- The counts of the classes in `game3`, times `2^-160`.
  set Gs := 1 / 2 ^ 160 * g3CountW mode A 𝟙secShape
  set Gk := 1 / 2 ^ 160 * g3CountW mode A 𝟙keyShape
  set Gd := 1 / 2 ^ 160 * g3CountW mode A 𝟙dFinal
  set Gf := 1 / 2 ^ 160 * g3CountW mode A 𝟙fShape
  set Gh := 1 / 2 ^ 160 * g3CountW mode A 𝟙hShape
  set Gb := 1 / 2 ^ 160 * g3CountW mode A 𝟙(sibShape mode)
  set Gr := 1 / 2 ^ 160 * g3CountW mode A 𝟙(tShape 18)
  set Go := 1 / 2 ^ 160 * g3CountW mode A 𝟙(tShape 53)
  set Gc := 1 / 2 ^ 160 * g3CountW mode A 𝟙(udShape chainK)
  set Gg := 1 / 2 ^ 160 * g3CountW mode A 𝟙gFinal
  have hS : 1 / 2 ^ 160 * classCount secShape (game2P mode A) ≤ Gs :=
    mul_le_mul_right (classCount_game2P_le mode A secShape) _
  have hP : prfErr mode A (kN q qs) (kN q qs) ≤ Gk + pErr q qs :=
    (prfErr_le_closed hA).trans
      (add_le_add (mul_le_mul_right (classCount_game2P_le mode A keyShape) _) le_rfl)
  -- The sum as targets, hidden inputs and rest.
  have hsplit : (eventBounds mode A q qs
        (wD * Gd + Rc + iErr q qs)).total ≤
      (Gs + Gk + wD * Gd + Gf + Gh + Gb + Gr + Go + Gc + Gg) + (walkErr mode A + openErr mode A) +
        (Rc + (gErr q + t * (1 / 2 ^ 160)) +
          (kErr q qs + pErr q qs + iErr q qs + (tErr q qs + tErr q qs) +
            (0 + 0 + 1 / 2 ^ 173))) := by
    calc (eventBounds mode A q qs (wD * Gd + Rc + iErr q qs)).total
        = (t * (1 / 2 ^ 160) + kErr q qs) +
            (1 / 2 ^ 160 * classCount secShape (game2P mode A) +
              prfErr mode A (kN q qs) (kN q qs)) +
            ((wD * Gd + Rc + iErr q qs) + Gh + Gb + (Gr + tErr q qs) + (Go + tErr q qs) + Gf +
              Gc + (Gg + gErr q) + walkErr mode A + openErr mode A + 1 / 2 ^ 173) := by
          rw [EventBounds.total, ht_def, ← keyErr_eq]
          rfl
      _ ≤ (t * (1 / 2 ^ 160) + kErr q qs) + (Gs + (Gk + pErr q qs)) +
            ((wD * Gd + Rc + iErr q qs) + Gh + Gb + (Gr + tErr q qs) + (Go + tErr q qs) + Gf +
              Gc + (Gg + gErr q) + walkErr mode A + openErr mode A + 1 / 2 ^ 173) := by gcongr
      _ = _ := by ring
  refine hsplit.trans (Numerics.IcmEvents.total_le hcs ht' (a := Gc + Gf) ?_ ?_ ?_)
  · -- `T + a ≤ 2 t`: the weight 2 at one query.
    have hw := g3CountW_le_mul mode A hA (W := 2) fun x => (weightsEv_le mode hwD x).1
    have e : g3CountW mode A (wEv mode wD) =
        g3CountW mode A 𝟙secShape + g3CountW mode A 𝟙keyShape + wD * g3CountW mode A 𝟙dFinal +
          2 * g3CountW mode A 𝟙fShape + g3CountW mode A 𝟙hShape +
          g3CountW mode A 𝟙(sibShape mode) + g3CountW mode A 𝟙(tShape 18) +
          g3CountW mode A 𝟙(tShape 53) + 2 * g3CountW mode A 𝟙(udShape chainK) +
          g3CountW mode A 𝟙gFinal := by
      unfold wEv
      simp only [g3CountW_add, g3CountW_mul, Nat.cast_ofNat]
    rw [e] at hw
    calc Gs + Gk + wD * Gd + Gf + Gh + Gb + Gr + Go + Gc + Gg + (Gc + Gf)
        = 1 / 2 ^ 160 * (g3CountW mode A 𝟙secShape + g3CountW mode A 𝟙keyShape +
            wD * g3CountW mode A 𝟙dFinal + 2 * g3CountW mode A 𝟙fShape +
            g3CountW mode A 𝟙hShape + g3CountW mode A 𝟙(sibShape mode) +
            g3CountW mode A 𝟙(tShape 18) + g3CountW mode A 𝟙(tShape 53) +
            2 * g3CountW mode A 𝟙(udShape chainK) + g3CountW mode A 𝟙gFinal) := by ring
      _ ≤ 1 / 2 ^ 160 * (((2 : ℕ) : ℝ≥0∞) * q) := mul_le_mul_right hw _
      _ = 2 * t := by
          rw [ht_def]
          push_cast
          ring
  · -- Both reverse hops stop just before the next query of their class.
    let d : ℝ≥0∞ := 1 / 2 ^ 160 * (1 / 2 ^ 160 * ((∑ j ∈ Finset.range q, j : ℕ) : ℝ≥0∞))
    have he : exhAvg mode ≤ ((1 / 8192 : ℝ≥0) : ℝ≥0∞) :=
      (exhAvg_le mode).trans ((inv_two_pow_le (by decide : 13 ≤ 173)).trans_eq coe_inv_8192.symm)
    refine (add_le_add (walkErr_le mode A hA) (openErr_le mode A hA)).trans ?_
    calc
      Gc + d + 1 / 2 ^ 160 * (q * exhAvg mode) + (Gf + d) =
          Gc + Gf + (d + d) + exhAvg mode * t := by rw [ht_def]; ring
      _ ≤ _ := add_le_add (add_le_add le_rfl (prefix_pair_le q _)) (mul_le_mul_left he _)
  · -- `R ≤ (sc + 1/512) t`: the covered digests and the two small terms.
    rw [ENNReal.coe_add, coe_inv_512, add_mul, add_mul, add_assoc]
    refine add_le_add hRc (add_le_add ((gErr_le_47 hq).trans
      (mul_le_mul_left (inv_two_pow_le (by decide : 10 ≤ 47)) _)) ?_)
    exact (eta_le hqs (E := 0) zero_le).trans (etaIcm_le hq1 hq hqs)

/-- Convert a coverage rate of `n / 2^165` into `n/32` units of the target rate. -/
theorem coverage_rate (n : ℕ) :
    (q : ℝ≥0∞) * (n / 2 ^ 165) =
      ((n / 32 : ℝ≥0) : ℝ≥0∞) * ((q : ℝ≥0∞) * (1 / 2 ^ 160)) := by
  rw [ENNReal.coe_div (by norm_num), ENNReal.coe_natCast, ← mul_one_div (n : ℝ≥0∞),
    inv_two_pow_add 5 160, ← mul_one_div (n : ℝ≥0∞),
    show ((32 : ℝ≥0) : ℝ≥0∞) = 2 ^ 5 by norm_num]
  ring

/-- The event sum for custody keys. -/
theorem advantage_le_custody {mode : Mode} (hm : mode = .custody) (hA : A.QueryBound q qs)
    (hqs : qs ≤ 2 ^ 28) :
    Security.Compression.advantage mode A ≤
      ((5 / 2 : ℝ≥0) : ℝ≥0∞) * ((q : ℝ≥0∞) * (1 / 2 ^ 160)) := by
  rcases Nat.eq_zero_or_pos q with rfl | hq1
  · rw [advantage_eq_zero mode A hA]
    exact zero_le
  by_cases ht : ((5 / 2 : ℝ≥0) : ℝ≥0∞) * ((q : ℝ≥0∞) * (1 / 2 ^ 160)) ≤ 1
  · refine advantage_le_eventSum mode hA hqs hq1 (sc := 3 / 32) (by norm_num)
      (by rw [← NNReal.coe_le_coe]; push_cast; norm_num) ht (wD := 1) (by norm_num)
      (Rc := q * (3 / 2 ^ 165)) ?_
      ((hop_covered_custody hm hA hqs).trans_eq ?_)
    · simpa using (coverage_rate (q := q) 3).le
    · unfold iErr
      push_cast
      ring
  · exact (prEvent_le_one _).trans (not_le.1 ht).le

/-- The event sum for regular keys. -/
theorem advantage_le_regular {mode : Mode} (hm : mode = .regular) (hA : A.QueryBound q qs)
    (hqs : qs ≤ 2 ^ 21) :
    Security.Compression.advantage mode A ≤
      ((41 / 16 : ℝ≥0) : ℝ≥0∞) * ((q : ℝ≥0∞) * (1 / 2 ^ 160)) := by
  rcases Nat.eq_zero_or_pos q with rfl | hq1
  · rw [advantage_eq_zero mode A hA]
    exact zero_le
  by_cases ht : ((41 / 16 : ℝ≥0) : ℝ≥0∞) * ((q : ℝ≥0∞) * (1 / 2 ^ 160)) ≤ 1
  · have hc : (5 / 2 : ℝ≥0) ≤ 41 / 16 := by rw [← NNReal.coe_le_coe]; push_cast; norm_num
    refine advantage_le_eventSum mode hA (hqs.trans (by norm_num)) hq1 (sc := 5 / 32) hc
      (by rw [← NNReal.coe_le_coe]; push_cast; norm_num) ht (wD := 2) (by norm_num)
      (Rc := q * (5 / 2 ^ 165)) ?_
      ((hop_covered_regular_of_le hm hA (cost_range_nat (cost_range hc ht)) hqs).trans_eq ?_)
    · simpa using (coverage_rate (q := q) 5).le
    · unfold iErr
      push_cast
      ring
  · exact (prEvent_le_one _).trans (not_le.1 ht).le

end Sum

/-! ## The release statements -/

/-- The linear term of the release statements, for a constant `c`. -/
theorem linear_eq (c : ℝ≥0) (q : ℕ) :
    (c : ℝ≥0∞) * q / 2 ^ 160 = c * ((q : ℝ≥0∞) * (1 / 2 ^ 160)) := by
  rw [mul_div_assoc, ← mul_one_div (q : ℝ≥0∞)]

/-- **Custody keys in the compression model.** The statement `CustodyBoundC` holds with
`c = 5/2`, `c₀ = 0` and no lower-order term: for every adversary of cost `q` with at most `2^28`
signing queries, the advantage is at most `5/2 · q / 2^160`.

The target and hidden-input weights add up to at most two per query. Transferring
both counts one tail at a time costs at most `(q / 2^160)²`. -/
theorem custodyBoundIcm : Security.Compression.CustodyBoundC (5 / 2) 0 fun _ _ => 0 := by
  refine ⟨fun A q qs hs hA => ?_, fun q qs _ _ => zero_le⟩
  beta_reduce
  rw [show Statements.securityBits = 160 from rfl, ENNReal.coe_zero, add_zero, add_zero,
    linear_eq]
  exact advantage_le_custody rfl hA hs

/-- **Regular keys in the compression model.** The statement `RegularBoundC` holds with
`c = 41/16`, `c₀ = 0` and no lower-order term: for every adversary of cost `q` with at most
`2^21` signing queries, the advantage is at most `41/16 · q / 2^160`.

The proof is that of `custodyBoundIcm`. The finals of D have the weight 2, for the randomizers
that the signer prepares, and the coverage costs `5/32`. -/
theorem regularBoundIcm : Security.Compression.RegularBoundC (41 / 16) 0 fun _ _ => 0 := by
  refine ⟨fun A q qs hs hA => ?_, fun q qs _ _ => zero_le⟩
  beta_reduce
  rw [show Statements.securityBits = 160 from rfl, ENNReal.coe_zero, add_zero, add_zero,
    linear_eq]
  exact advantage_le_regular rfl hA hs

end BonsaiProof.Compression
