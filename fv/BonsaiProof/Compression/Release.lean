import BonsaiProof.Compression.ExhaustBound
import BonsaiProof.Compression.ItsrRegSplit
import BonsaiProof.Compression.OpenCount
import BonsaiProof.Compression.AdvantageZero
import BonsaiProof.Compression.StcrCount
import BonsaiProof.Compression.TLog
import BonsaiProof.Numerics.IcmTotal

/-!
# The compression model through T6-B: the released bounds

The assembly of the proof in the compression model that goes through the game sequence of T6-B.
`BonsaiProof/Compression/IcmAssembly.lean` and `ItsrAssembly.lean` average the hops of T6-B over
a uniform compression table; the other files of this folder bound each hop with a lazily sampled
compression function, by `2^-160` times the expected number of compression queries of the class
of the hop. This file adds the bounds up.

**The accounting.** Write `t = q / 2^160`. A hop is charged to the class of its compression
queries: the final compressions of F at the addresses of one step of the chains, of F at a FORS
leaf, of H, of T over 18 or 53 nodes, of D, of G, and the key block of a role of SK.prf. One
query is in few classes, so the counts of the classes share the cost `q`:

| Class of the query | Hops that it serves | Weight |
| --- | --- | --- |
| F at a chain address, step `k < 6` | SM-UD of hybrid `k`, SM-TCR, SM-PRE twice | 4 |
| F at a chain address, another step | SM-TCR, SM-PRE twice | 3 |
| F at a FORS leaf | SM-TCR of the leaves, T-openPRE twice | 3 |
| F at a secret address | SK.seed | 1 |
| H | SM-TCR of the trees, and the derived siblings | 2 |
| D, final | the prepared randomizers | 1 (custody), 2 (regular) |
| T over 18 nodes, or over 53 nodes, final | SM-TCR of T over as many nodes | 1 |
| key block of SK.prf | SK.prf | 1 |
| G, final | S-TCR(Prop) | 1 |

The classes of F are told apart by the type of the address in the block, those of BLAKE2s by the
counter (106 for F, 126 for H, 66 for G), and those of BLAKE2b by the counter (104 for D, 510 and
1210 for T). The class of the key blocks of SK.prf does not fix the counter, so one of its
queries can also be a final of T; the proof adds its weight to the weight of a final of D or of
T, which is at most 3 together. `weights_le` has the three facts that the sum uses: the classes
of the six hops are disjoint, the classes that are counted in `game3` or in hybrid 0 weigh at
most 3 at one query, and all classes together at most 4.

The counts are taken in different games: the six hops of the chains each in the ideal end of
their own hybrid, SM-TCR and SM-PRE of the chains in the last hybrid, G in hybrid 0, and the
others in `game3`. A count moves from one game to the next at the cost of the hop between them
times `q`, which is of second order: `8 t X` in all, with `X ≤ t + 5 t X` the sum of the bounds
of the six hops. SM-PRE and T-openPRE cost twice their bounds `Y`, `Y'`, which bound themselves:
`Y ≤ t + t Y`. The hop for SK.seed costs `t` times the bound of SK.prf. The covered digests are
charged to the budget `q`, not to a class: `t / 8` for custody keys and `t / 4` for regular
keys. The summands of second order of the digit hash and of the key `K` are below `2^-30 · t`;
the proof bounds them by `t / 16`. So wherever `63/8 · t ≤ 1` the sum is at most

  `4 t + t² + 8 t X + 2 t Y + 2 t Y' + (1/4 + 1/16 + 1/16) t ≤ 63/8 · t`

(`Numerics.IcmTotal.sum_le`), and where `63/8 · t > 1` the bound `63/8 · t` holds of every
probability. The bound of the prepared randomizers of a regular key needs `q ≤ 2^158`; it is
used only where `63/8 · t ≤ 1`, which gives it.

**The terms of lower order.** The exhausted counter searches (at most `3 · 2^-173`), the part
of the hop for `K` that does not grow with `q`, and the 512-bit chaining values of BLAKE2b are
together at most `etaIcm q qs = 2^-171 + (q + 2^96 qs + 2^98)² / 2^507`. For `1 ≤ q ≤ 2^158` this
is at most `q / 2^164`, the last `t / 16` of the sum above. An adversary with `q = 0` has
advantage 0: its output is verified without a compression query, so it is rejected
(`advantage_eq_zero` of `AdvantageZero.lean`). So the released bound is `63/8 · q / 2^160` with
no other term.

- `wUd`, `w3`: the weights of a query for the six hops, and for the terms counted in `game3`.
- `udShape_iff`, `secShape_iff`, `fShape_iff`: the classes of F by the address of the block.
- `weights_le`: **the weights at one query.**
- `g3CountW_w3_add_le`, `udCountW_all_le`: the counts of `game3` and of hybrid 0 in the last
  hybrid, and the count of the last hybrid, at most `4 q`.
- `pErr`, `iErr`, `tErr`, `kErr`, `gErr`: the terms of the 512-bit chaining values of the hops,
  and the summands of second order of G.
- `etaIcm`, `eta_le`, `etaIcm_le`: the terms of lower order, at most `q / 2^164` for `1 ≤ q`.
- `icmBounds`, `hops_icm`: **every hop of T6-B in the compression model**, with its bound.
- `advantage_le_of_covered`: the sum, from a bound of the covered digest of `game3`.
- `advantage_le_custody`, `advantage_le_regular`: the two key modes.
- `custodyBoundIcm`, `regularBoundIcm`: **the release statements `CustodyBoundC` and
  `RegularBoundC` at `c = 63/8`, `c₀ = 0` and the lower-order term 0.**
- `securityLevelC_mono`: a release statement holds with every larger lower-order term that is at
  most `2^-160`.
-/

open OracleSpec OracleComp ENNReal NNReal

namespace BonsaiProof.Compression

open BonsaiSpec BonsaiSpec.Scheme BonsaiSpec.Concrete.Blake2 BonsaiSpec.Security
  BonsaiSpec.Security.Compression BonsaiSpec.Security.Notions BonsaiProof.Scheme
  BonsaiProof.StandardModel BonsaiProof.StandardModel.Collection BonsaiProof.Generic.Wots
  BonsaiProof.ROM PRFScheme

/-! ## The weights of the classes -/

/-- The indicator of a class, as a weight. -/
local macro:max "𝟙" cls:term:max : term => `(fun x => if $cls x = true then 1 else 0)

/-- The weight of a query for the six hops of the chains: one for the class of each hop. -/
noncomputable def wUd (x : Security.Compression.Query) : ℕ :=
  (if udShape (stepK 0) x = true then 1 else 0) + (if udShape (stepK 1) x = true then 1 else 0) +
    (if udShape (stepK 2) x = true then 1 else 0) + (if udShape (stepK 3) x = true then 1 else 0) +
    (if udShape (stepK 4) x = true then 1 else 0) + (if udShape (stepK 5) x = true then 1 else 0)

/-- The weight of a query for the terms that are counted in `game3`, with the weight `wD` on the
finals of D. -/
noncomputable def w3 (mode : Mode) (wD : ℕ) (x : Security.Compression.Query) : ℕ :=
  (if secShape x = true then 1 else 0) + (if keyShape x = true then 1 else 0) +
    wD * (if dFinal x = true then 1 else 0) + 3 * (if fShape x = true then 1 else 0) +
    (if hShape x = true then 1 else 0) + (if sibShape mode x = true then 1 else 0) +
    (if tShape 18 x = true then 1 else 0) + (if tShape 53 x = true then 1 else 0)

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

/-- A step of a chain is one of the steps 0 to 5 at most once. -/
theorem step_ind_le (c : UInt32) :
    (if c = Nat.toUInt32 0 then 1 else 0) + (if c = Nat.toUInt32 1 then 1 else 0) +
      (if c = Nat.toUInt32 2 then 1 else 0) + (if c = Nat.toUInt32 3 then 1 else 0) +
      (if c = Nat.toUInt32 4 then 1 else 0) + (if c = Nat.toUInt32 5 then 1 else 0) ≤ 1 := by
  by_cases h0 : c = Nat.toUInt32 0
  · subst h0; decide
  by_cases h1 : c = Nat.toUInt32 1
  · subst h1; decide
  by_cases h2 : c = Nat.toUInt32 2
  · subst h2; decide
  by_cases h3 : c = Nat.toUInt32 3
  · subst h3; decide
  by_cases h4 : c = Nat.toUInt32 4
  · subst h4; decide
  simp only [h0, h1, h2, h3, h4, ↓reduceIte]
  split_ifs <;> omega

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

/-- **The weights at one query.** The classes of the six hops are disjoint; the classes that are
counted in `game3` and in hybrid 0 have at most the weight 3 together at one query, for a weight
of at most 2 on the finals of D; and with the class of the chains, which has the weight 3
(SM-TCR, and SM-PRE twice) and holds the classes of the six hops, at most the weight 4. -/
theorem weights_le (mode : Mode) {wD : ℕ} (hwD : wD ≤ 2) (x : Security.Compression.Query) :
    wUd x ≤ 1 ∧ w3 mode wD x + (if gFinal x = true then 1 else 0) ≤ 3 ∧
      wUd x + (w3 mode wD x + (if gFinal x = true then 1 else 0)) +
        3 * (if udShape chainK x = true then 1 else 0) ≤ 4 := by
  cases x with
  | blake2b y =>
    obtain ⟨hd, ht⟩ := tShape_dFinal_disjoint y
    have hk : ∀ K : Address → Prop, udShape K (.blake2b y) = false := fun K => udShape_blake2b y
    simp only [wUd, w3, hk, secShape_blake2b, fShape_blake2b, hShape_blake2b, sibShape_blake2b,
      gFinal_blake2b]
    by_cases h1 : dFinal (.blake2b y) = true
    · simp only [h1, (hd h1).1, (hd h1).2, ↓reduceIte, Bool.false_eq_true]
      split_ifs <;> omega
    · by_cases h2 : tShape 18 (.blake2b y) = true
      · simp only [h1, h2, ht h2, ↓reduceIte, Bool.false_eq_true]
        split_ifs <;> omega
      · simp only [h1, h2, ↓reduceIte, Bool.false_eq_true]
        split_ifs <;> omega
  | blake2s y =>
    have hk : keyShape (.blake2s y) = false := rfl
    have hd : dFinal (.blake2s y) = false := rfl
    have ht : ∀ n, tShape n (.blake2s y) = false := fun _ => rfl
    simp only [wUd, w3, hk, hd, ht]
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
        simp only [udShape_iff hf hc hm, secShape_iff hf hc hm, fShape_iff hf hc hm, stepK,
          chainK, IsSecretAddr, Bool.false_eq_true, ↓reduceIte, mul_zero, add_zero]
        have h6 := step_ind_le A.c
        cases A.type <;> simp only [reduceCtorEq, false_and, true_and, or_self, or_true,
          true_or, ↓reduceIte] <;> omega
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

/-- The count of a class in `game3` is at most the cost of the adversary. -/
theorem g3CountW_ind_le (hA : A.QueryBound q qs) (cls : Security.Compression.Query → Bool) :
    g3CountW mode A 𝟙cls ≤ q := by
  refine (g3CountW_le_mul mode A hA (W := 1) fun x => ?_).trans_eq (by rw [Nat.cast_one, one_mul])
  split_ifs <;> omega

/-- The count of a class in the last hybrid is at most the cost of the adversary. -/
theorem udCount_last_le (hA : A.QueryBound q qs) (cls : Security.Compression.Query → Bool) :
    udCount mode A 5 cls ≤ q := by
  rw [← udCountW_ind]
  refine (udCountW_le mode A hA 5 (W := 1) fun x => ?_).trans_eq (by rw [Nat.cast_one, one_mul])
  split_ifs <;> omega

/-- The weighted count of `game3` by its classes. -/
theorem g3CountW_w3 (wD : ℕ) :
    g3CountW mode A (w3 mode wD) =
      g3CountW mode A 𝟙secShape + g3CountW mode A 𝟙keyShape + wD * g3CountW mode A 𝟙dFinal +
        3 * g3CountW mode A 𝟙fShape + g3CountW mode A 𝟙hShape +
        g3CountW mode A 𝟙(sibShape mode) + g3CountW mode A 𝟙(tShape 18) +
        g3CountW mode A 𝟙(tShape 53) := by
  unfold w3
  simp only [g3CountW_add, g3CountW_mul, Nat.cast_ofNat]

/-- The counts of the classes of the six hops in the last hybrid, as one weighted count. -/
theorem sum_udCount_eq :
    ∑ k ∈ Finset.range 6, udCount mode A 5 (udShape (stepK k)) = udCountW mode A 5 wUd := by
  unfold wUd
  simp only [udCountW_add, udCountW_ind, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]

/-- The counts of the classes of the six hops in the last hybrid are together at most the cost
of the adversary: the classes are disjoint. -/
theorem sum_udCount_step_le (hA : A.QueryBound q qs) :
    ∑ k ∈ Finset.range 6, udCount mode A 5 (udShape (stepK k)) ≤ q := by
  rw [sum_udCount_eq]
  exact (udCountW_le mode A hA 5 (W := 1) fun x => (weights_le mode (le_refl 2) x).1).trans_eq
    (by rw [Nat.cast_one, one_mul])

/-- **The counts of `game3` and of hybrid 0 in the last hybrid.** -/
theorem g3CountW_w3_add_le (hA : A.QueryBound q qs) {wD : ℕ} (hwD : wD ≤ 2) :
    g3CountW mode A (w3 mode wD) + udCountR mode A 𝟙gFinal ≤
      udCountW mode A 5 (fun x => w3 mode wD x + (if gFinal x = true then 1 else 0)) +
        (3 * q : ℕ) * (∑ k ∈ Finset.range 6, udErr mode A k + exhAvg mode) :=
  g3CountW_add_udCountR_le mode A hA fun x => (weights_le mode hwD x).2.1

/-- **The count of the last hybrid**: the classes of one query have at most the weight 4. -/
theorem udCountW_all_le (hA : A.QueryBound q qs) {wD : ℕ} (hwD : wD ≤ 2) :
    ∑ k ∈ Finset.range 6, udCount mode A 5 (udShape (stepK k)) +
        (udCountW mode A 5 (fun x => w3 mode wD x + (if gFinal x = true then 1 else 0)) +
          3 * udCount mode A 5 (udShape chainK)) ≤ 4 * q := by
  have h := udCountW_le mode A hA 5 (W := 4) fun x => (weights_le mode hwD x).2.2
  rw [udCountW_add, udCountW_add, udCountW_mul, udCountW_ind, ← sum_udCount_eq, add_assoc] at h
  exact_mod_cast h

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

/-- The summands of second order of the digit hash G: its 256-bit chaining values. -/
noncomputable def gErr (q : ℕ) : ℝ≥0∞ :=
  1 / 2 ^ 160 * (2 ^ 32 : ℕ) * (1 / 2 ^ 256 * q * q) +
    (Generic.TargetCounts.qG Generic.TargetCounts.bonsai * 2 ^ 32 : ℕ) * (1 / 2 ^ 256) * q +
    1 / 2 ^ 256 * q * (Generic.TargetCounts.qG Generic.TargetCounts.bonsai * (1 / 2 ^ 160) * q)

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

open Numerics.IcmTotal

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

/-- The summands of second order of the digit hash and of the key `K` are at most `t / 16`. -/
theorem gErr_le {q : ℕ} (hq : q ≤ 2 ^ 158) :
    gErr q + (q : ℝ≥0∞) * (1 / 2 ^ 160) * (1 / 2 ^ 160) ≤
      1 / 16 * ((q : ℝ≥0∞) * (1 / 2 ^ 160)) := by
  have hT : (q : ℝ≥0∞) * (1 / 2 ^ 160) ≤ 1 :=
    (natCast_mul_inv_le (m := 0) (by omega)).trans_eq (by norm_num)
  have e : (1 : ℝ≥0∞) / 2 ^ 256 = 1 / 2 ^ 96 * (1 / 2 ^ 160) := inv_two_pow_add 96 160
  have h1 : ((2 ^ 32 : ℕ) : ℝ≥0∞) * (1 / 2 ^ 96) ≤ 1 / 2 ^ 6 :=
    natCast_mul_inv_le (by norm_num)
  have h2 : ((Generic.TargetCounts.qG Generic.TargetCounts.bonsai * 2 ^ 32 : ℕ) : ℝ≥0∞) *
      (1 / 2 ^ 96) ≤ 1 / 2 ^ 6 :=
    natCast_mul_inv_le (by rw [Generic.TargetCounts.bonsai_qG]; norm_num)
  have h3 : ((Generic.TargetCounts.qG Generic.TargetCounts.bonsai : ℕ) : ℝ≥0∞) * (1 / 2 ^ 96) ≤
      1 / 2 ^ 6 :=
    natCast_mul_inv_le (by rw [Generic.TargetCounts.bonsai_qG]; norm_num)
  have h4 : (1 : ℝ≥0∞) / 2 ^ 160 ≤ 1 / 2 ^ 6 := inv_two_pow_le (by norm_num)
  have e16 : (1 : ℝ≥0∞) / 16 = 2 ^ 2 * (1 / 2 ^ (2 + 4)) := by
    rw [two_pow_mul_inv]
    norm_num
  calc gErr q + (q : ℝ≥0∞) * (1 / 2 ^ 160) * (1 / 2 ^ 160)
      = (q : ℝ≥0∞) * (1 / 2 ^ 160) * (((2 ^ 32 : ℕ) : ℝ≥0∞) * (1 / 2 ^ 96) *
            ((q : ℝ≥0∞) * (1 / 2 ^ 160))) +
          (q : ℝ≥0∞) * (1 / 2 ^ 160) *
            (((Generic.TargetCounts.qG Generic.TargetCounts.bonsai * 2 ^ 32 : ℕ) : ℝ≥0∞) *
              (1 / 2 ^ 96)) +
          (q : ℝ≥0∞) * (1 / 2 ^ 160) *
            (((Generic.TargetCounts.qG Generic.TargetCounts.bonsai : ℕ) : ℝ≥0∞) * (1 / 2 ^ 96) *
              ((q : ℝ≥0∞) * (1 / 2 ^ 160))) +
          (q : ℝ≥0∞) * (1 / 2 ^ 160) * (1 / 2 ^ 160) := by
        rw [gErr, e]
        ring
    _ ≤ (q : ℝ≥0∞) * (1 / 2 ^ 160) * (1 / 2 ^ 6 * 1) +
          (q : ℝ≥0∞) * (1 / 2 ^ 160) * (1 / 2 ^ 6) +
          (q : ℝ≥0∞) * (1 / 2 ^ 160) * (1 / 2 ^ 6 * 1) +
          (q : ℝ≥0∞) * (1 / 2 ^ 160) * (1 / 2 ^ 6) := by gcongr
    _ = 1 / 16 * ((q : ℝ≥0∞) * (1 / 2 ^ 160)) := by
        rw [e16]
        ring

/-- **The terms of lower order are at most `etaIcm`**, for at most `2^28` signing queries. -/
theorem eta_le {q qs : ℕ} (hqs : qs ≤ 2 ^ 28) {E : ℝ≥0∞} (hE : E ≤ 1 / 2 ^ 173) :
    kErr q qs + (pErr q qs + pErr q qs) + iErr q qs + (tErr q qs + tErr q qs) +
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
  calc kErr q qs + (pErr q qs + pErr q qs) + iErr q qs + (tErr q qs + tErr q qs) +
        (E + E + 1 / 2 ^ 173)
      ≤ (1 / 2 ^ 173 + ((3 * N ^ 2 : ℕ) : ℝ≥0∞) * (1 / 2 ^ 512)) +
          (((2 * N ^ 2 + 4 * N ^ 2 : ℕ) : ℝ≥0∞) * (1 / 2 ^ 512) +
            ((2 * N ^ 2 + 4 * N ^ 2 : ℕ) : ℝ≥0∞) * (1 / 2 ^ 512)) +
          ((4 * N ^ 2 : ℕ) : ℝ≥0∞) * (1 / 2 ^ 512) +
          (((3 * N ^ 2 : ℕ) : ℝ≥0∞) * (1 / 2 ^ 512) + ((3 * N ^ 2 : ℕ) : ℝ≥0∞) * (1 / 2 ^ 512)) +
          (E + E + 1 / 2 ^ 173) := by gcongr
    _ = (1 / 2 ^ 173 + (E + E + 1 / 2 ^ 173)) + 25 * (1 / 2 ^ 512) * (N ^ 2 : ℕ) := by
        push_cast
        ring
    _ ≤ 1 / 2 ^ 171 + 2 ^ 5 * (1 / 2 ^ (5 + 507)) * (N ^ 2 : ℕ) := by
        gcongr
        norm_num
    _ = etaIcm q qs := by rw [etaIcm, ← e32]

set_option exponentiation.threshold 600 in
/-- **The terms of lower order are at most `t / 16`** for an adversary with `1 ≤ q ≤ 2^158` and
at most `2^28` signing queries. -/
theorem etaIcm_le {q qs : ℕ} (hq1 : 1 ≤ q) (hq : q ≤ 2 ^ 158) (hqs : qs ≤ 2 ^ 28) :
    etaIcm q qs ≤ 1 / 16 * ((q : ℝ≥0∞) * (1 / 2 ^ 160)) := by
  have hN : (q + qs * 2 ^ 96 + 2 ^ 98) ^ 2 ≤ q * 2 ^ 252 :=
    calc (q + qs * 2 ^ 96 + 2 ^ 98) ^ 2 ≤ (q + 2 ^ 125) ^ 2 :=
          Nat.pow_le_pow_left (by omega) 2
      _ = q * q + 2 ^ 126 * q + 2 ^ 250 := by ring
      _ ≤ q * 2 ^ 158 + 2 ^ 126 * q + q * 2 ^ 250 :=
          Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left q hq) le_rfl)
            (Nat.le_mul_of_pos_left _ hq1)
      _ ≤ q * 2 ^ 252 := by omega
  have e : (1 : ℝ≥0∞) / 2 ^ 165 = 1 / 2 ^ 5 * (1 / 2 ^ 160) := inv_two_pow_add 5 160
  have h1 : (1 : ℝ≥0∞) / 2 ^ 171 ≤ (q : ℝ≥0∞) * (1 / 2 ^ 165) :=
    (inv_two_pow_le (show 165 ≤ 171 by norm_num)).trans
      (le_mul_of_one_le_left zero_le (by exact_mod_cast hq1))
  have h2 : (((q + qs * 2 ^ 96 + 2 ^ 98) ^ 2 : ℕ) : ℝ≥0∞) / 2 ^ 507 ≤
      (q : ℝ≥0∞) * (1 / 2 ^ 165) := by
    have e2 : (1 : ℝ≥0∞) / 2 ^ 507 = 1 / 2 ^ 342 * (1 / 2 ^ 165) := inv_two_pow_add 342 165
    have h3 : ((2 ^ 252 : ℕ) : ℝ≥0∞) * (1 / 2 ^ 342) ≤ 1 :=
      (natCast_mul_inv_le (m := 0) (by norm_num)).trans_eq (by norm_num)
    calc (((q + qs * 2 ^ 96 + 2 ^ 98) ^ 2 : ℕ) : ℝ≥0∞) / 2 ^ 507
        ≤ ((q * 2 ^ 252 : ℕ) : ℝ≥0∞) * (1 / 2 ^ 507) := by
          rw [← mul_one_div]
          exact mul_le_mul_left (Nat.cast_le.2 hN) _
      _ = (q : ℝ≥0∞) * (1 / 2 ^ 165) * (((2 ^ 252 : ℕ) : ℝ≥0∞) * (1 / 2 ^ 342)) := by
          rw [e2]
          push_cast
          ring
      _ ≤ (q : ℝ≥0∞) * (1 / 2 ^ 165) * 1 := by gcongr
      _ = (q : ℝ≥0∞) * (1 / 2 ^ 165) := mul_one _
  have e16 : (1 : ℝ≥0∞) / 16 = 2 ^ 1 * (1 / 2 ^ (1 + 4)) := by
    rw [two_pow_mul_inv]
    norm_num
  calc etaIcm q qs ≤ (q : ℝ≥0∞) * (1 / 2 ^ 165) + (q : ℝ≥0∞) * (1 / 2 ^ 165) :=
        add_le_add h1 h2
    _ = 1 / 16 * ((q : ℝ≥0∞) * (1 / 2 ^ 160)) := by
        rw [e16, e]
        ring

end Numbers

/-! ## The hops -/

/-- **The bounds of the hops**, for an adversary of cost `q` with `qs` signing queries. The
bound of ITSR is 1: the chain takes the covered digest of `game3` instead
(`advantage_le_of_hops_covered`). -/
noncomputable def icmBounds (mode : Mode) (A : Security.Compression.Adversary) (q qs : ℕ) :
    HopBounds where
  key := keyErr (33 + kN q qs) (33 + kN q qs)
  seed := 1 / 2 ^ 160 * classCount secShape (game1S mode A)
  prf := prfErr mode A (kN q qs) (kN q qs)
  itsr := 1
  openPre := 2 * openErr mode A
  tree := 1 / 2 ^ 160 * g3CountW mode A 𝟙hShape
  sibling := 1 / 2 ^ 160 * g3CountW mode A 𝟙(sibShape mode)
  roots := 1 / 2 ^ 160 * g3CountW mode A 𝟙(tShape 18) + tErr q qs
  otsKey := 1 / 2 ^ 160 * g3CountW mode A 𝟙(tShape 53) + tErr q qs
  leaf := 1 / 2 ^ 160 * g3CountW mode A 𝟙fShape
  stcr := 1 / 2 ^ 160 * udCountR mode A 𝟙gFinal +
    (gErr q + (1 / 2 ^ 160 * ((1 * q : ℕ) * exhAvg mode) + exhAvg mode))
  ud := udErr mode A
  tcr := 1 / 2 ^ 160 * udCount mode A 5 (udShape chainK)
  pre := 2 * preErr mode A
  exhaustion := 1 / 2 ^ 173

/-- **Every hop of T6-B in the compression model**, with the bounds `icmBounds`. -/
theorem hops_icm (mode : Mode) {A : Security.Compression.Adversary} {q qs : ℕ}
    (hA : A.QueryBound q qs) : Hops mode A (icmBounds mode A q qs) where
  key := hop_key_closed hA
  seed := hop_seed hA mode
  prf := hop_prf_closed hA
  itsr := avg_itsrAdvantage_le_one mode A
  openPre := hop_openPre mode A
  tree := hop_tree mode A hA
  sibling := hop_sibling mode A
  roots := hop_roots_closed mode A hA
  otsKey := hop_otsKey_closed mode A hA
  leaf := hop_leaf mode A hA
  stcr := hop_stcr mode hA
  ud := fun k _ => hop_ud_rec mode A k
  tcr := hop_tcr mode hA
  pre := hop_pre mode A
  exhaustion := hop_exhaustion mode

/-! ## The sum -/

section Sum

open Numerics.IcmTotal

variable (mode : Mode) {A : Security.Compression.Adversary} {q qs : ℕ}

/-- The bounds of the six hops are finite. -/
theorem sum_udErr_ne_top (hA : A.QueryBound q qs) :
    ∑ k ∈ Finset.range 6, udErr mode A k ≠ ⊤ := by
  refine (ENNReal.sum_lt_top.2 fun k _ => lt_of_le_of_lt (b := 1 / 2 ^ 160 * (q : ℝ≥0∞)) ?_ ?_).ne
  · refine mul_le_mul_right ((classCount_gameIO_le mode A hA k _).trans ?_) _
    rw [← udCountW_ind]
    refine (udCountW_le mode A hA k (W := 1) fun x => ?_).trans_eq (by rw [Nat.cast_one, one_mul])
    split_ifs <;> omega
  · exact ENNReal.mul_lt_top (ENNReal.div_lt_top (by simp) (by positivity)) (by simp)

/-- The bound of the hop of SM-PRE is finite. -/
theorem preErr_ne_top (hA : A.QueryBound q qs) : preErr mode A ≠ ⊤ := by
  refine ne_top_of_le_ne_top (b := 1 / 2 ^ 160 * (q : ℝ≥0∞))
    (ENNReal.mul_lt_top (ENNReal.div_lt_top (by simp) (by positivity)) (by simp)).ne ?_
  refine (preErr_le_count mode A hA).trans (mul_le_mul_right ?_ _)
  exact tsum_prEvent_mul_le_of_forall_mem_support _ fun o ho =>
    Nat.cast_le.2 (cntO_outPI_le mode A hA _ ho)

/-- The bound of the hop of T-openPRE is finite. -/
theorem openErr_ne_top (hA : A.QueryBound q qs) : openErr mode A ≠ ⊤ := by
  refine ne_top_of_le_ne_top (b := 1 / 2 ^ 160 * (q : ℝ≥0∞))
    (ENNReal.mul_lt_top (ENNReal.div_lt_top (by simp) (by positivity)) (by simp)).ne ?_
  rw [openErr_eq]
  refine mul_le_mul_right ?_ _
  exact tsum_prEvent_mul_le_of_forall_mem_support _ fun z hz =>
    Nat.cast_le.2 ((openRunI_spec mode hA hz).1.trans (openRunI_spec mode hA hz).2)

/-- Where `63/8 · q / 2^160 ≤ 1`, the cost is at most `2^158`. -/
theorem le_of_cost {q : ℕ} (ht : 63 / 8 * ((q : ℝ≥0∞) * (1 / 2 ^ 160)) ≤ 1) : q ≤ 2 ^ 158 := by
  have h4 := four_mul_le ht
  have e4 : (4 : ℝ≥0∞) = 2 ^ 2 := by norm_num
  refine le_of_mul_inv_le (j := 2) (d := 158) ?_
  have h5 := mul_le_mul_right h4 (1 / 2 ^ 2 : ℝ≥0∞)
  rw [mul_one, ← mul_assoc, mul_comm _ (4 : ℝ≥0∞), e4, mul_one_div (2 ^ 2 : ℝ≥0∞),
    ENNReal.div_self (by positivity) (by simp), one_mul] at h5
  exact h5

/-- **The compression advantage from a bound of the covered digest.** For `1 ≤ q` and wherever
`63/8 · q / 2^160 ≤ 1`: if the covered digest of `game3` is bounded by a weight `wD ≤ 2` on the
count of the finals of D, a term `Rc ≤ 1/4 · q / 2^160` and the term of the first digest stage,
the advantage is at most `63/8 · q / 2^160`. The terms of lower order are below `q / 2^164`
there, and the constant has room for them. -/
theorem advantage_le_of_covered (hA : A.QueryBound q qs) (hqs : qs ≤ 2 ^ 28) (hq1 : 1 ≤ q)
    (ht : 63 / 8 * ((q : ℝ≥0∞) * (1 / 2 ^ 160)) ≤ 1) {wD : ℕ} (hwD : wD ≤ 2) {Rc : ℝ≥0∞}
    (hRc : Rc ≤ 1 / 4 * ((q : ℝ≥0∞) * (1 / 2 ^ 160)))
    (hcov : avg (fun g => Pr{let o ← game3 (hashesAt g) mode (stdAdv g A)}[
        CoveredEv (hashesAt g) mode o]) ≤
      wD * (1 / 2 ^ 160 * g3CountW mode A 𝟙dFinal) + Rc + iErr q qs) :
    Security.Compression.advantage mode A ≤ 63 / 8 * ((q : ℝ≥0∞) * (1 / 2 ^ 160)) := by
  have hq : q ≤ 2 ^ 158 := le_of_cost ht
  -- The hops and their bounds by the counts.
  have hS : 1 / 2 ^ 160 * classCount secShape (game1S mode A) ≤
      1 / 2 ^ 160 * g3CountW mode A 𝟙secShape +
        (q : ℝ≥0∞) * (1 / 2 ^ 160) * prfErr mode A (kN q qs) (kN q qs) := by
    refine (mul_le_mul_right ((classCount_game1S_le_closed hA secShape).trans
      (add_le_add (classCount_game2P_le mode A secShape) le_rfl)) _).trans_eq ?_
    ring
  have hP : prfErr mode A (kN q qs) (kN q qs) ≤
      1 / 2 ^ 160 * g3CountW mode A 𝟙keyShape + pErr q qs :=
    (prfErr_le_closed hA).trans
      (add_le_add (mul_le_mul_right (classCount_game2P_le mode A keyShape) _) le_rfl)
  have hcl : ∀ cls : Security.Compression.Query → Bool,
      1 / 2 ^ 160 * g3CountW mode A 𝟙cls ≤ (q : ℝ≥0∞) * (1 / 2 ^ 160) := fun cls =>
    (mul_le_mul_right (g3CountW_ind_le mode A hA cls) _).trans_eq (mul_comm _ _)
  have hXb := sum_udErr_le mode A hA
  have ha₁ : 1 / 2 ^ 160 * ∑ k ∈ Finset.range 6, udCount mode A 5 (udShape (stepK k)) ≤
      (q : ℝ≥0∞) * (1 / 2 ^ 160) :=
    (mul_le_mul_right (sum_udCount_step_le mode A hA) _).trans_eq (mul_comm _ _)
  have hYb : preErr mode A ≤ 1 / 2 ^ 160 * udCount mode A 5 (udShape chainK) +
      (q : ℝ≥0∞) * (1 / 2 ^ 160) * preErr mode A := by
    have h := preErr_le mode A hA
    rwa [← mul_one_div (q : ℝ≥0∞)] at h
  have hU : 1 / 2 ^ 160 * udCount mode A 5 (udShape chainK) ≤ (q : ℝ≥0∞) * (1 / 2 ^ 160) :=
    (mul_le_mul_right (udCount_last_le mode A hA _) _).trans_eq (mul_comm _ _)
  have hYb' : openErr mode A ≤ 1 / 2 ^ 160 * g3CountW mode A 𝟙fShape +
      (q : ℝ≥0∞) * (1 / 2 ^ 160) * openErr mode A := by
    have h := openErr_le mode A hA
    rwa [← mul_one_div (q : ℝ≥0∞)] at h
  have hmove : 1 / 2 ^ 160 * g3CountW mode A 𝟙secShape +
      1 / 2 ^ 160 * g3CountW mode A 𝟙keyShape +
      wD * (1 / 2 ^ 160 * g3CountW mode A 𝟙dFinal) + 3 * (1 / 2 ^ 160 * g3CountW mode A 𝟙fShape) +
      1 / 2 ^ 160 * g3CountW mode A 𝟙hShape + 1 / 2 ^ 160 * g3CountW mode A 𝟙(sibShape mode) +
      1 / 2 ^ 160 * g3CountW mode A 𝟙(tShape 18) + 1 / 2 ^ 160 * g3CountW mode A 𝟙(tShape 53) +
      1 / 2 ^ 160 * udCountR mode A 𝟙gFinal ≤
      1 / 2 ^ 160 * udCountW mode A 5
          (fun x => w3 mode wD x + (if gFinal x = true then 1 else 0)) +
        3 * ((q : ℝ≥0∞) * (1 / 2 ^ 160)) *
          (∑ k ∈ Finset.range 6, udErr mode A k + exhAvg mode) := by
    have h := mul_le_mul_right (g3CountW_w3_add_le mode A hA hwD) (1 / 2 ^ 160 : ℝ≥0∞)
    rw [g3CountW_w3] at h
    refine (le_of_eq ?_).trans (h.trans_eq ?_)
    · ring
    · push_cast
      ring
  have hcount : 1 / 2 ^ 160 * ∑ k ∈ Finset.range 6, udCount mode A 5 (udShape (stepK k)) +
      (1 / 2 ^ 160 * udCountW mode A 5
          (fun x => w3 mode wD x + (if gFinal x = true then 1 else 0)) +
        3 * (1 / 2 ^ 160 * udCount mode A 5 (udShape chainK))) ≤
      4 * ((q : ℝ≥0∞) * (1 / 2 ^ 160)) := by
    have h := mul_le_mul_right (udCountW_all_le mode A hA hwD) (1 / 2 ^ 160 : ℝ≥0∞)
    refine (le_of_eq ?_).trans (h.trans_eq ?_) <;> ring
  have hsm : Rc + gErr q + (q : ℝ≥0∞) * (1 / 2 ^ 160) * (1 / 2 ^ 160) +
      (kErr q qs + (pErr q qs + pErr q qs) + iErr q qs + (tErr q qs + tErr q qs) +
        (exhAvg mode + exhAvg mode + 1 / 2 ^ 173)) ≤
      3 / 8 * ((q : ℝ≥0∞) * (1 / 2 ^ 160)) := by
    rw [add_assoc Rc, three_eighths, add_mul, add_mul, add_assoc]
    exact add_le_add hRc (add_le_add (gErr_le hq)
      ((eta_le hqs (exhAvg_le mode)).trans (etaIcm_le hq1 hq hqs)))
  have hsum := sum_le (K := keyErr (33 + kN q qs) (33 + kN q qs)) (ηK := kErr q qs)
    (S := 1 / 2 ^ 160 * classCount secShape (game1S mode A)) (ηI := iErr q qs)
    (ηT := tErr q qs) (Gh := 1 / 2 ^ 160 * g3CountW mode A 𝟙hShape)
    (Gb := 1 / 2 ^ 160 * g3CountW mode A 𝟙(sibShape mode))
    (Gr := 1 / 2 ^ 160 * g3CountW mode A 𝟙(tShape 18))
    (Go := 1 / 2 ^ 160 * g3CountW mode A 𝟙(tShape 53))
    (Rg := 1 / 2 ^ 160 * udCountR mode A 𝟙gFinal) (E' := 1 / 2 ^ 173)
    (sum_udErr_ne_top mode hA) (preErr_ne_top mode hA) (openErr_ne_top mode hA) ht
    (keyErr_eq q qs).le hS hP (hcl keyShape) hXb ha₁ hYb hU hYb' (hcl fShape) hmove hcount hsm
    le_rfl
  refine (advantage_le_of_hops_covered (hops_icm mode hA) hcov).trans ?_
  refine (le_of_eq ?_).trans hsum
  simp only [icmBounds, Nat.one_mul]
  ring

/-- **Custody keys.** For an adversary of cost `q` with at most `2^28` signing queries the
advantage is at most `63/8 · q / 2^160`. An adversary of cost 0 has advantage 0, and where
`63/8 · q / 2^160` exceeds 1 the bound is that of a probability. -/
theorem advantage_le_custody {mode : Mode} (hm : mode = .custody) (hA : A.QueryBound q qs)
    (hqs : qs ≤ 2 ^ 28) :
    Security.Compression.advantage mode A ≤ 63 / 8 * ((q : ℝ≥0∞) * (1 / 2 ^ 160)) := by
  rcases Nat.eq_zero_or_pos q with rfl | hq1
  · rw [advantage_eq_zero mode A hA]
    exact zero_le
  by_cases ht : 63 / 8 * ((q : ℝ≥0∞) * (1 / 2 ^ 160)) ≤ 1
  · refine advantage_le_of_covered mode hA hqs hq1 ht (wD := 1) (by norm_num)
      (Rc := q * (1 / 2 ^ 163)) ?_ ((hop_covered_custody hm hA hqs).trans_eq ?_)
    · have e : (1 : ℝ≥0∞) / 2 ^ 163 = 1 / 2 ^ 3 * (1 / 2 ^ 160) := inv_two_pow_add 3 160
      have h4 : (1 : ℝ≥0∞) / 2 ^ 3 ≤ 1 / 4 :=
        (inv_two_pow_le (show 2 ≤ 3 by norm_num)).trans_eq (by norm_num)
      rw [e, mul_left_comm]
      exact mul_le_mul_left h4 _
    · rw [iErr, Nat.cast_one, one_mul]
  · exact (prEvent_le_one _).trans (not_le.1 ht).le

/-- **Regular keys.** For an adversary of cost `q` with at most `2^21` signing queries the
advantage is at most `63/8 · q / 2^160`. An adversary of cost 0 has advantage 0, and where
`63/8 · q / 2^160` exceeds 1 the bound is that of a probability; below, `q ≤ 2^158`, which the
bound of the prepared randomizers needs. -/
theorem advantage_le_regular {mode : Mode} (hm : mode = .regular) (hA : A.QueryBound q qs)
    (hqs : qs ≤ 2 ^ 21) :
    Security.Compression.advantage mode A ≤ 63 / 8 * ((q : ℝ≥0∞) * (1 / 2 ^ 160)) := by
  rcases Nat.eq_zero_or_pos q with rfl | hq1
  · rw [advantage_eq_zero mode A hA]
    exact zero_le
  by_cases ht : 63 / 8 * ((q : ℝ≥0∞) * (1 / 2 ^ 160)) ≤ 1
  · have hq : q ≤ 2 ^ 158 := le_of_cost ht
    refine advantage_le_of_covered mode hA (hqs.trans (by norm_num)) hq1 ht (wD := 2) le_rfl
      (Rc := q * (1 / 2 ^ 162)) ?_ ((hop_covered_regular' hm hA hq hqs).trans_eq ?_)
    · have e : (1 : ℝ≥0∞) / 2 ^ 162 = 1 / 2 ^ 2 * (1 / 2 ^ 160) := inv_two_pow_add 2 160
      rw [e, mul_left_comm]
      exact le_of_eq (by norm_num)
    · rw [iErr]
      push_cast
      ring
  · exact (prEvent_le_one _).trans (not_le.1 ht).le

end Sum

/-! ## The release statements -/

/-- The linear term of the release statements. -/
theorem linear_eq (q : ℕ) :
    ((63 / 8 : ℝ≥0) : ℝ≥0∞) * q / 2 ^ 160 = 63 / 8 * ((q : ℝ≥0∞) * (1 / 2 ^ 160)) := by
  rw [ENNReal.coe_div (by norm_num), ENNReal.coe_ofNat, ENNReal.coe_ofNat, mul_div_assoc,
    ← mul_one_div (q : ℝ≥0∞)]

/-- **Custody keys in the compression model, through T6-B.** The statement `CustodyBoundC` holds
with `c = 63/8`, `c₀ = 0` and no lower-order term: for every adversary of cost `q` with at most
`2^28` signing queries, the advantage is at most `63/8 · q / 2^160`.

The game sequence is that of T6-B at the hash family of a uniform compression table
(`advantage_le_of_hops_covered`), and every hop is bounded with a lazily sampled compression
function (`hops_icm`). A compression query is charged only to the terms that its class can
serve, and the classes of one query have at most the weight 4 (`weights_le`): a final
compression of F at a chain address serves the hop of its step, SM-TCR, and SM-PRE twice. The
rest of `c` is of second order in `q / 2^160`, and the covered digests, `1/8`, which are charged
to the budget (`BonsaiProof/Numerics/IcmConstants.lean`). The terms of lower order, the
exhausted searches and the 512-bit chaining values of BLAKE2b, are below `q / 2^164` for
`q ≥ 1`, inside the constant; an adversary with `q = 0` has advantage 0
(`advantage_eq_zero`). -/
theorem custodyBoundIcm : Security.Compression.CustodyBoundC (63 / 8) 0 fun _ _ => 0 := by
  refine ⟨fun A q qs hs hA => ?_, fun q qs _ _ => zero_le⟩
  beta_reduce
  rw [show Statements.securityBits = 160 from rfl, ENNReal.coe_zero, add_zero, add_zero,
    linear_eq]
  exact advantage_le_custody rfl hA hs

/-- **Regular keys in the compression model, through T6-B.** The statement `RegularBoundC` holds
with `c = 63/8`, `c₀ = 0` and no lower-order term: for every adversary of cost `q` with at most
`2^21` signing queries, the advantage is at most `63/8 · q / 2^160`.

The proof is that of `custodyBoundIcm`. The finals of D have the weight 2, for the randomizers
that the signer prepares, and the covered digests cost `1/4`. -/
theorem regularBoundIcm : Security.Compression.RegularBoundC (63 / 8) 0 fun _ _ => 0 := by
  refine ⟨fun A q qs hs hA => ?_, fun q qs _ _ => zero_le⟩
  beta_reduce
  rw [show Statements.securityBits = 160 from rfl, ENNReal.coe_zero, add_zero, add_zero,
    linear_eq]
  exact advantage_le_regular rfl hA hs

/-- **A release statement holds with every larger lower-order term** that is at most `2^-160`:
the statements of this file give the statement at the lower-order term of another proof. -/
theorem securityLevelC_mono {mode : Mode} {c c₀ : ℝ≥0} {η η' : ℕ → ℕ → ℝ≥0∞}
    (h : Security.Compression.SecurityLevelC mode c c₀ η) (hη : ∀ q qs, η q qs ≤ η' q qs)
    (hL : Statements.LowerOrder mode η') : Security.Compression.SecurityLevelC mode c c₀ η' :=
  ⟨fun A q qs hs hA => (h.1 A q qs hs hA).trans (add_le_add le_rfl (hη q qs)), hL⟩

end BonsaiProof.Compression
