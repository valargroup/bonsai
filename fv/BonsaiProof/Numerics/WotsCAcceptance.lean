import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# WOTS+C acceptance (NUM1)

Exact WOTS+C acceptance probability and expected trials per layer.

Source: spec section 5, step 3 (the counter search, with a mean of about 4,141 trials per layer);
the row on WOTS+C of the table in the section "Where Bonsai bends the roadmap" of
`fv/sphincs-roadmap.typ` (acceptance probability).

A digit hash is accepted if its leading bit is zero and its 53 digits in base 8 sum to 232. PROB4
is the probability that a uniform digit hash is accepted, as a formula in the size of the
fixed-sum slice; NUM1 is its exact value for Bonsai and the expected number of trials.

* `slice len w s`: the fixed-sum slice `S_{len,w,s}`, the digit vectors in `{0, …, w-1}^len`
  with digit sum `s`.
* `sliceCount`: its cardinality as a dynamic program over `ℕ` (`card_slice`, for all parameters).
* `row`: the same numbers as one list of coefficients per length, the powers of
  `1 + x + … + x^(w-1)`; `row_getD` proves it equal to `sliceCount`. This is the form the kernel
  evaluates.
* `card_slice_bonsai`: `|S_{53,8,232}|` as an exact numeral, by kernel reduction (`decide`).
* `acceptProb`: the WOTS+C acceptance probability over digit hashes `G` of `1 + 53·3 = 160` bits,
  with leading bit zero and digit sum `232`; `acceptProb_bonsai` gives it as an exact rational and
  `trials_bonsai` brackets the expected number of trials `1/p` between 4140 and 4141.
-/

namespace BonsaiProof.Numerics.WotsCAcceptance

open Finset

/-! ## The fixed-sum slice and its dynamic program -/

/-- The fixed-sum slice `S_{len,w,s}`: digit vectors of length `len` in base `w` with digit sum
`s`. -/
def slice (len w s : ℕ) : Finset (Fin len → Fin w) :=
  univ.filter fun x => ∑ i, (x i : ℕ) = s

/-- The number of digit vectors of length `n` in base `w` with digit sum `s`, by the recursion on
the first digit. -/
def sliceCount (w : ℕ) : ℕ → ℕ → ℕ
  | 0, s => if s = 0 then 1 else 0
  | n + 1, s => ∑ d ∈ range w, if d ≤ s then sliceCount w n (s - d) else 0

/-- `|S_{len,w,s}| = sliceCount w len s`, for all `len`, `w`, `s`. -/
theorem card_slice (len w s : ℕ) : (slice len w s).card = sliceCount w len s := by
  induction len generalizing s with
  | zero =>
    by_cases hs : s = 0
    · subst hs; simp [slice, sliceCount]
    · simp [slice, sliceCount, hs, Ne.symm hs]
  | succ n ih =>
    simp only [slice, card_filter] at ih ⊢
    rw [← Fintype.sum_equiv (Fin.consEquiv fun _ => Fin w) _ _ (fun _ => rfl),
      Fintype.sum_prod_type, sliceCount, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun d _ => ?_
    simp only [Fin.consEquiv_apply, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
    split_ifs with hd
    · rw [← ih (s - d)]
      refine Finset.sum_congr rfl fun y _ => ?_
      congr 1
      exact propext ⟨fun h => by omega, fun h => by omega⟩
    · refine Finset.sum_eq_zero fun y _ => ?_
      rw [ite_eq_right_iff]
      omega

/-! ## Fast evaluation -/

/-- Coefficientwise sum of two coefficient lists, the shorter padded with zeros. -/
def addL : List ℕ → List ℕ → List ℕ
  | [], l => l
  | a :: as, [] => a :: as
  | a :: as, b :: bs => (a + b) :: addL as bs

/-- `stepAux r d` is the product of the polynomial with coefficients `r` and
`1 + x + … + x^(d-1)`. -/
def stepAux (r : List ℕ) : ℕ → List ℕ
  | 0 => []
  | d + 1 => addL (stepAux r d) (List.replicate d 0 ++ r)

/-- `row w n` lists the coefficients of `(1 + x + … + x^(w-1))^n`: entry `s` is the number of
digit vectors of length `n` in base `w` with digit sum `s`. -/
def row (w : ℕ) : ℕ → List ℕ
  | 0 => [1]
  | n + 1 => stepAux (row w n) w

theorem getD_addL (l m : List ℕ) (i : ℕ) :
    (addL l m).getD i 0 = l.getD i 0 + m.getD i 0 := by
  induction l generalizing m i with
  | nil => simp [addL]
  | cons a as ih =>
    cases m with
    | nil => simp [addL]
    | cons b bs =>
      cases i with
      | zero => simp [addL]
      | succ i =>
        simp only [addL, List.getD_cons_succ]
        exact ih bs i

theorem getD_replicate_append (d : ℕ) (r : List ℕ) (s : ℕ) :
    (List.replicate d 0 ++ r).getD s 0 = if d ≤ s then r.getD (s - d) 0 else 0 := by
  induction d generalizing s with
  | zero => simp
  | succ d ih =>
    cases s with
    | zero => simp [List.replicate_succ]
    | succ s =>
      rw [List.replicate_succ, List.cons_append, List.getD_cons_succ, ih]
      by_cases h : d ≤ s
      · simp only [h, d.add_one_le_add_one_iff.mpr h, ite_true, Nat.add_sub_add_right]
      · have h' : ¬ d + 1 ≤ s + 1 := by omega
        simp only [h, h', ite_false]

theorem getD_stepAux (r : List ℕ) (w s : ℕ) :
    (stepAux r w).getD s 0 = ∑ d ∈ range w, if d ≤ s then r.getD (s - d) 0 else 0 := by
  induction w with
  | zero => simp [stepAux]
  | succ w ih => rw [stepAux, getD_addL, ih, getD_replicate_append, sum_range_succ]

/-- The fast form agrees with the dynamic program: `(row w n).getD s 0 = sliceCount w n s`. -/
theorem row_getD (w n s : ℕ) : (row w n).getD s 0 = sliceCount w n s := by
  induction n generalizing s with
  | zero =>
    cases s with
    | zero => rfl
    | succ s => simp [row, sliceCount]
  | succ n ih => simp only [row, sliceCount, getD_stepAux, ih]

/-! ## Bonsai: the slice (53, 8, 232) -/

/-- The coefficient of `x^232` in `(1 + x + … + x^7)^53`, by kernel reduction. -/
theorem row_bonsai : (row 8 53).getD 232 0 = 352966617337546878494264511422461867248257216 := by
  decide +kernel

/-- NUM1 / PROB4: `|S_{53,8,232}|` as an exact numeral. -/
theorem card_slice_bonsai :
    (slice 53 8 232).card = 352966617337546878494264511422461867248257216 := by
  rw [card_slice, ← row_getD, row_bonsai]

/-! ## Acceptance probability -/

/-- The digit hashes `G` that WOTS+C accepts, read as a leading bit and `len` digits in base `w`:
leading bit zero and digit sum `s`. -/
def accept (len w s : ℕ) : Finset (Fin 2 × (Fin len → Fin w)) :=
  univ.filter fun g => g.1 = 0 ∧ ∑ i, (g.2 i : ℕ) = s

/-- PROB4: the probability that a uniform digit hash is accepted. -/
def acceptProb (len w s : ℕ) : ℚ :=
  (accept len w s).card / Fintype.card (Fin 2 × (Fin len → Fin w))

theorem accept_eq (len w s : ℕ) : accept len w s = {0} ×ˢ slice len w s := by
  ext ⟨b, x⟩
  simp only [accept, slice, mem_filter, mem_univ, true_and, mem_product, mem_singleton]

/-- PROB4: `p = (1/2) |S_{len,w,s}| / w^len`. -/
theorem acceptProb_eq (len w s : ℕ) :
    acceptProb len w s = 1 / 2 * (sliceCount w len s : ℚ) / (w : ℚ) ^ len := by
  rw [acceptProb, accept_eq, card_product, card_singleton, one_mul, card_slice,
    Fintype.card_prod, Fintype.card_fin, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  push_cast
  ring

/-- NUM1: the WOTS+C acceptance probability of Bonsai as an exact rational,
`p = |S_{53,8,232}| / 2^160`. -/
theorem acceptProb_bonsai :
    acceptProb 53 8 232 = 352966617337546878494264511422461867248257216 / 2 ^ 160 := by
  rw [acceptProb_eq, ← row_getD, row_bonsai]
  norm_num

/-- NUM1: the expected number of trials per layer, `1/p`, lies strictly between 4140 and 4141
(its value is about 4140.62). -/
theorem trials_bonsai : 4140 < 1 / acceptProb 53 8 232 ∧ 1 / acceptProb 53 8 232 < 4141 := by
  rw [acceptProb_bonsai]
  constructor <;> norm_num

/-- NUM1: the sharper bracket `4140.62 < 1/p < 4140.63`. -/
theorem trials_bonsai_sharp :
    (414062 : ℚ) / 100 < 1 / acceptProb 53 8 232 ∧
      1 / acceptProb 53 8 232 < (414063 : ℚ) / 100 := by
  rw [acceptProb_bonsai]
  constructor <;> norm_num

end BonsaiProof.Numerics.WotsCAcceptance
