import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Combinatorics.Enumerative.Stirling
import Mathlib.Data.Fin.Embedding
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Logic.Equiv.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# FORS coverage (NUM2)

Average FORS coverage at the signing budgets is at most 2^-160.

Source: definition D10 (ITSR) and the generic bound B3 of `fv/sphincs-roadmap.typ` (the notes);
the signing budgets of spec section 5. NUM2 is the bound of this file at Bonsai's parameters and
budgets.

FORS has `k` trees of `m = 2^a` leaves. A signature at a hypertree position reveals one leaf per
tree there. A candidate digest (a position and one leaf index per tree) is covered by a history if
each of its leaves was revealed at its position.

* `Covered`, `coveredFraction`: coverage of a digest and the covered fraction of all
  `P · m^k` digests, for an arbitrary history (a list of signatures).
* `coveredFraction_mono`: the covered fraction is monotone in the history.
* `coveredFraction_le`: the per-history bound `(Σ_J X_J^k) / (P · m^k)`, where `X_J = visits hs J`
  is the number of signatures at position `J`.
* `avgCoveredFraction`: the ideal signing experiment, `n` signatures at independent uniform
  positions among `L` live positions (embedded in all `P` positions) with independent uniform
  index tuples, averaged over all `(L · m^k)^n` outcomes.
* `avgCoveredFraction_le_exact`, `avgCoveredFraction_le`: the moment bound
  `(L/P) · (Σ_{j ≤ k} S(k,j) n^{(j)} / L^j) / m^k ≤ (L/P) · (Σ_{j ≤ k} S(k,j) n^j / L^j) / m^k`
  (`coverageBoundExact`, `coverageBound`), from the factorial moments `E[X^{(j)}] = n^{(j)} / L^j`
  of the number of signatures at a live position (`sum_descFactorial_count`).
* Bonsai (`k = 18`, `m = 2^10`, `P = 2^32`): `avgCoveredFraction_custody_le` (`L = 2^32`,
  `n ≤ 2^28`) and `avgCoveredFraction_regular_le` (`L = 2^23`, `n ≤ 2^21`) give `2^-160`; the
  `_sharp` forms give `2^-163` and `2^-162`; `coverageBound_custody_bracket` and
  `coverageBound_regular_bracket` place `log₂` of the bound at the budget in `[-163.49, -163.48]`
  and `[-162.70, -162.69]`.
* [R3.1]'s example (`a = 14`, `k = 22`, `h = 64`, `q_s = 2^64`): the bound is `Bell(22) / 2^308`
  (`coverageBound_r31_eq`), with `log₂` in `[-256.00, -255.99]` (`coverageBound_r31_bracket`) and
  strictly above `-256` (`coverageBound_r31`). The exact formula of the notes,
  `Σ_γ (1 - (1 - 2^-a)^γ)^k · Pr[Bin(q_s, 2^-h) = γ]`, is smaller (about `2^-256.01`), since
  `1 - (1 - 2^-a)^γ ≤ γ · 2^-a`; this file bounds the `X^k` form, not the exact formula.
-/

namespace BonsaiProof.Numerics.ForsCoverage

open Finset

/-! ## The model -/

section Model

variable {Pos : Type*} [Fintype Pos] [DecidableEq Pos] {k m : ℕ}

/-- A signature, or a candidate digest: a hypertree position and one leaf index in each of the
`k` FORS trees of `m` leaves. -/
abbrev Sig (Pos : Type*) (k m : ℕ) := Pos × (Fin k → Fin m)

/-- NUM2: the candidate digest `d` is covered by the history `hs` if, in every tree `t`, its leaf
`d.2 t` at its position `d.1` was revealed by some signature of `hs` at that position. -/
def Covered (hs : List (Sig Pos k m)) (d : Sig Pos k m) : Prop :=
  ∀ t, ∃ s ∈ hs, s.1 = d.1 ∧ s.2 t = d.2 t

instance (hs : List (Sig Pos k m)) : DecidablePred (Covered hs) :=
  fun _ => inferInstanceAs (Decidable (∀ _, _))

/-- NUM2: the fraction of all `P · m^k` digests covered by the history `hs`. -/
def coveredFraction (hs : List (Sig Pos k m)) : ℚ :=
  #{d | Covered hs d} / Fintype.card (Sig Pos k m)

/-- NUM2: the number `X_J` of signatures of the history `hs` at position `J`. -/
def visits (hs : List (Sig Pos k m)) (J : Pos) : ℕ :=
  hs.countP fun s => s.1 = J

omit [DecidableEq Pos] in
/-- There are `P · m^k` digests. -/
theorem card_sig : Fintype.card (Sig Pos k m) = Fintype.card Pos * m ^ k := by
  simp [Sig]

/-- NUM2 (B3): coverage is monotone in the history; adding signatures never decreases it. -/
theorem coveredFraction_mono {hs hs' : List (Sig Pos k m)} (h : hs ⊆ hs') :
    coveredFraction hs ≤ coveredFraction hs' := by
  unfold coveredFraction
  gcongr with d
  exact fun hc t => let ⟨s, hs, h1⟩ := hc t; ⟨s, h hs, h1⟩

/-- NUM2: the per-history bound. At a position reached by `X_J` signatures at most `X_J` leaves
are revealed in each tree, so `coveredFraction hs ≤ (Σ_J X_J^k) / (P · m^k)`. -/
theorem coveredFraction_le (hs : List (Sig Pos k m)) :
    coveredFraction hs ≤ (∑ J, (visits hs J : ℚ) ^ k) / (Fintype.card Pos * m ^ k) := by
  rw [coveredFraction, card_sig]
  push_cast
  gcongr
  rw [card_filter, Fintype.sum_prod_type]
  push_cast
  refine sum_le_sum fun J _ => ?_
  let A : Fin k → Finset (Fin m) := fun t =>
    ((hs.filter fun s => s.1 = J).map fun s => s.2 t).toFinset
  have hsub : ∀ idx, Covered hs (J, idx) → idx ∈ Fintype.piFinset A := by
    intro idx hc
    rw [Fintype.mem_piFinset]
    intro t
    obtain ⟨s, hs, h1, h2⟩ := hc t
    simp only [A, List.mem_toFinset, List.mem_map, List.mem_filter]
    exact ⟨s, ⟨hs, by simpa using h1⟩, h2⟩
  have hA : ∀ t, #(A t) ≤ visits hs J := by
    intro t
    refine (List.toFinset_card_le _).trans ?_
    rw [List.length_map, visits, List.countP_eq_length_filter]
  calc (∑ idx, if Covered hs (J, idx) then (1 : ℚ) else 0)
      = (#{idx | Covered hs (J, idx)} : ℚ) := by rw [card_filter]; push_cast; rfl
    _ ≤ (#(Fintype.piFinset A) : ℚ) := by
        exact_mod_cast card_le_card fun idx h => hsub idx (by simpa using h)
    _ ≤ (visits hs J : ℚ) ^ k := by
        rw [Fintype.card_piFinset]
        exact_mod_cast (Finset.prod_le_pow_card _ _ _ fun t _ => hA t).trans (by simp)

end Model

/-! ## Moments of the number of signatures at a live position -/

section Count

variable {Live : Type*} [Fintype Live] [DecidableEq Live]

/-- The number of the `n` signature positions `pos` equal to the live position `ℓ`. -/
def count (ℓ : Live) {n : ℕ} (pos : Fin n → Live) : ℕ :=
  ∑ i, if pos i = ℓ then 1 else 0

omit [Fintype Live] in
/-- Inserting one position adds one to the count if it equals `ℓ`. -/
theorem count_insertNth (ℓ : Live) {n : ℕ} (i : Fin (n + 1)) (a : Live) (rest : Fin n → Live) :
    count ℓ (Fin.insertNth i a rest) = (if a = ℓ then 1 else 0) + count ℓ rest := by
  rw [count, Fin.sum_univ_succAbove _ i]
  simp [count]

/-- `c^{(j+1)} = c · (c-1)^{(j)}`. -/
theorem descFactorial_succ_eq_mul (c j : ℕ) :
    c.descFactorial (j + 1) = c * (c - 1).descFactorial j := by
  cases c with
  | zero => simp
  | succ c => rw [Nat.add_sub_cancel]; exact Nat.succ_descFactorial_succ c j

/-- `Σ_pos X^{(j+1)} = (n+1) · Σ_rest X^{(j)}`: each of the `n+1` signatures in turn sits at `ℓ`,
and the others are counted by `X - 1`. -/
theorem sum_descFactorial_count_succ (ℓ : Live) (n j : ℕ) :
    ∑ pos : Fin (n + 1) → Live, (count ℓ pos).descFactorial (j + 1) =
      (n + 1) * ∑ pos : Fin n → Live, (count ℓ pos).descFactorial j := by
  have key : ∀ pos : Fin (n + 1) → Live, (count ℓ pos).descFactorial (j + 1) =
      ∑ i, if pos i = ℓ then (count ℓ pos - 1).descFactorial j else 0 := by
    intro pos
    rw [descFactorial_succ_eq_mul]
    nth_rewrite 1 [count]
    rw [Finset.sum_mul]
    refine sum_congr rfl fun i _ => ?_
    split_ifs <;> simp
  have slice : ∀ i : Fin (n + 1),
      ∑ pos : Fin (n + 1) → Live, (if pos i = ℓ then (count ℓ pos - 1).descFactorial j else 0) =
        ∑ rest : Fin n → Live, (count ℓ rest).descFactorial j := by
    intro i
    rw [← (Fin.insertNthEquiv (fun _ => Live) i).sum_comp, Fintype.sum_prod_type]
    simp [count_insertNth]
  simp_rw [key]
  rw [Finset.sum_comm, sum_congr rfl fun i _ => slice i]
  simp

/-- The factorial moments of the number of signatures at a live position:
`Σ_pos (X_ℓ)^{(j)} · L^j = n^{(j)} · L^n`, that is `E[X^{(j)}] = n^{(j)} / L^j`. -/
theorem sum_descFactorial_count (ℓ : Live) : ∀ n j : ℕ,
    (∑ pos : Fin n → Live, (count ℓ pos).descFactorial j) * Fintype.card Live ^ j =
      n.descFactorial j * Fintype.card Live ^ n
  | 0, j => by cases j <;> simp [count]
  | n + 1, 0 => by simp
  | n + 1, j + 1 => by
    have ih := sum_descFactorial_count ℓ n j
    rw [sum_descFactorial_count_succ, Nat.succ_descFactorial_succ]
    calc (n + 1) * (∑ pos : Fin n → Live, (count ℓ pos).descFactorial j) *
          Fintype.card Live ^ (j + 1)
        = (n + 1) * ((∑ pos : Fin n → Live, (count ℓ pos).descFactorial j) *
            Fintype.card Live ^ j) * Fintype.card Live := by ring
      _ = _ := by rw [ih]; ring

/-- The `k`-th moment of the number of signatures at a live position, through Stirling numbers of
the second kind: `Σ_pos X_ℓ^k = L^n · Σ_{j ≤ k} S(k,j) n^{(j)} / L^j`. -/
theorem sum_pow_count (ℓ : Live) (n k : ℕ) (hL : Fintype.card Live ≠ 0) :
    ∑ pos : Fin n → Live, (count ℓ pos : ℚ) ^ k =
      (Fintype.card Live : ℚ) ^ n * ∑ j ∈ range (k + 1),
        (Nat.stirlingSecond k j : ℚ) * n.descFactorial j / (Fintype.card Live : ℚ) ^ j := by
  have h1 : ∀ pos : Fin n → Live, (count ℓ pos : ℚ) ^ k =
      ∑ j ∈ range (k + 1), (Nat.stirlingSecond k j : ℚ) * (count ℓ pos).descFactorial j := by
    intro pos
    exact_mod_cast Nat.pow_eq_sum_stirlingSecond_mul_descFactorial _ k
  simp_rw [h1]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [← Finset.mul_sum]
  have h2 : (∑ pos : Fin n → Live, ((count ℓ pos).descFactorial j : ℚ)) =
      n.descFactorial j * (Fintype.card Live : ℚ) ^ n / (Fintype.card Live : ℚ) ^ j := by
    rw [eq_div_iff (by positivity)]
    exact_mod_cast sum_descFactorial_count ℓ n j
  rw [h2]
  ring

end Count

/-! ## The ideal signing experiment -/

/-- NUM2: the bound `(L/P) · (Σ_{j ≤ k} S(k,j) · n^{(j)} / L^j) / m^k` with falling factorials
`n^{(j)} = n (n-1) ⋯ (n-j+1)`, for `L` live positions out of `P`, `n` signatures and `k` trees of
`m` leaves. It is the average of the per-history bound of `coveredFraction_le` in the ideal
experiment (`avg_visits_bound_eq`). -/
def coverageBoundExact (k m L P n : ℕ) : ℚ :=
  (L / P : ℚ) * (∑ j ∈ range (k + 1), (Nat.stirlingSecond k j : ℚ) * n.descFactorial j / L ^ j) /
    m ^ k

/-- NUM2: the bound `(L/P) · (Σ_{j ≤ k} S(k,j) · n^j / L^j) / m^k`, that is
`(L/P) · M_k(n/L) / m^k` with `M_k(λ)` the `k`-th moment of a Poisson variable of mean `λ`. -/
def coverageBound (k m L P n : ℕ) : ℚ :=
  (L / P : ℚ) * (∑ j ∈ range (k + 1), (Nat.stirlingSecond k j : ℚ) * n ^ j / L ^ j) / m ^ k

section Experiment

variable {Pos Live : Type*} [Fintype Pos] [DecidableEq Pos] [Fintype Live] [DecidableEq Live]
  {k m n : ℕ}

/-- NUM2: the history of an outcome `ω` of the ideal experiment: signature `i` is at the live
position `e (ω i).1` with index tuple `(ω i).2`. -/
def toHistory (e : Live ↪ Pos) (ω : Fin n → Live × (Fin k → Fin m)) : List (Sig Pos k m) :=
  List.ofFn fun i => (e (ω i).1, (ω i).2)

/-- NUM2: the ideal signing experiment's expected covered fraction. The `n` signatures take
independent uniform positions among the live positions `Live`, embedded by `e` in all positions
`Pos`, and independent uniform index tuples; the expectation is the average over all
`(L · m^k)^n` outcomes. -/
def avgCoveredFraction (e : Live ↪ Pos) (k m n : ℕ) : ℚ :=
  (∑ ω : Fin n → Live × (Fin k → Fin m), coveredFraction (toHistory e ω)) /
    Fintype.card (Fin n → Live × (Fin k → Fin m))

omit [Fintype Pos] [Fintype Live] [DecidableEq Live] in
/-- The number of signatures of an outcome's history at position `J`. -/
theorem visits_toHistory (e : Live ↪ Pos) (ω : Fin n → Live × (Fin k → Fin m)) (J : Pos) :
    visits (toHistory e ω) J = #{i | e (ω i).1 = J} := by
  simp [visits, toHistory]

omit [Fintype Pos] [Fintype Live] in
/-- At a live position `e ℓ`, the history's visits are the count of positions equal to `ℓ`. -/
theorem visits_toHistory_emb (e : Live ↪ Pos) (ω : Fin n → Live × (Fin k → Fin m)) (ℓ : Live) :
    visits (toHistory e ω) (e ℓ) = count ℓ fun i => (ω i).1 := by
  rw [visits_toHistory, count, card_filter]
  simp

/-- For `k ≠ 0`, `Σ_J X_J^k` runs over the live positions only. -/
theorem sum_visits_pow (e : Live ↪ Pos) (hk : k ≠ 0) (ω : Fin n → Live × (Fin k → Fin m)) :
    ∑ J, (visits (toHistory e ω) J : ℚ) ^ k = ∑ ℓ, (count ℓ fun i => (ω i).1 : ℚ) ^ k := by
  rw [← Finset.sum_subset (subset_univ (univ.map e)), sum_map]
  · simp [visits_toHistory_emb]
  · intro J _ hJ
    have : visits (toHistory e ω) J = 0 := by
      rw [visits_toHistory, card_eq_zero, filter_eq_empty_iff]
      exact fun i _ h => hJ (mem_map.2 ⟨_, mem_univ _, h⟩)
    simp [this, hk]

omit [DecidableEq Live] in
/-- Summing a function of the positions alone over all outcomes multiplies by `(m^k)^n`. -/
theorem sum_outcomes (F : (Fin n → Live) → ℚ) :
    ∑ ω : Fin n → Live × (Fin k → Fin m), F (fun i => (ω i).1) =
      ((m : ℚ) ^ k) ^ n * ∑ pos : Fin n → Live, F pos := by
  rw [← (Equiv.arrowProdEquivProdArrow (Fin n) (fun _ => Live)
    (fun _ => Fin k → Fin m)).symm.sum_comp, Fintype.sum_prod_type]
  simp [Finset.mul_sum, mul_comm]

/-- NUM2: the average over the ideal experiment of the per-history bound of
`coveredFraction_le` equals `(L/P) · (Σ_{j ≤ k} S(k,j) · n^{(j)} / L^j) / m^k`. -/
theorem avg_visits_bound_eq (e : Live ↪ Pos) (hk : k ≠ 0) (hm : m ≠ 0)
    (hL : Fintype.card Live ≠ 0) :
    (∑ ω : Fin n → Live × (Fin k → Fin m),
        (∑ J, (visits (toHistory e ω) J : ℚ) ^ k) / (Fintype.card Pos * m ^ k)) /
      (Fintype.card (Fin n → Live × (Fin k → Fin m)) : ℚ) =
      coverageBoundExact k m (Fintype.card Live) (Fintype.card Pos) n := by
  have hP : Fintype.card Pos ≠ 0 :=
    Nat.pos_iff_ne_zero.1 ((Nat.pos_iff_ne_zero.2 hL).trans_le (Fintype.card_le_of_embedding e))
  simp_rw [sum_visits_pow e hk]
  rw [← Finset.sum_div, Finset.sum_comm]
  rw [sum_congr rfl fun ℓ _ =>
    sum_outcomes (k := k) (m := m) fun pos => (count ℓ pos : ℚ) ^ k]
  simp_rw [sum_pow_count _ n k hL]
  simp only [sum_const, card_univ, nsmul_eq_mul, Fintype.card_fun, Fintype.card_prod,
    Fintype.card_fin, coverageBoundExact]
  push_cast
  field_simp
  ring

/-- NUM2: the moment bound. In the ideal experiment the expected covered fraction is at most
`(L/P) · (Σ_{j ≤ k} S(k,j) · n^{(j)} / L^j) / m^k`. -/
theorem avgCoveredFraction_le_exact (e : Live ↪ Pos) (hk : k ≠ 0) (hm : m ≠ 0)
    (hL : Fintype.card Live ≠ 0) :
    avgCoveredFraction e k m n ≤
      coverageBoundExact k m (Fintype.card Live) (Fintype.card Pos) n := by
  rw [← avg_visits_bound_eq e hk hm hL, avgCoveredFraction]
  gcongr with ω
  exact coveredFraction_le _

end Experiment

/-! ## The closed form -/

/-- NUM2: the falling-factorial bound is at most the Poisson-moment bound. -/
theorem coverageBoundExact_le (k m L P n : ℕ) :
    coverageBoundExact k m L P n ≤ coverageBound k m L P n := by
  unfold coverageBoundExact coverageBound
  gcongr with j
  exact_mod_cast Nat.descFactorial_le_pow n j

/-- NUM2: the bound is monotone in the number of signatures. -/
theorem coverageBound_mono (k m L P : ℕ) {n n' : ℕ} (h : n ≤ n') :
    coverageBound k m L P n ≤ coverageBound k m L P n' := by
  unfold coverageBound
  gcongr

/-- NUM2: the general moment bound. In the ideal experiment the expected covered fraction is at
most `(L/P) · (Σ_{j ≤ k} S(k,j) · n^j / L^j) / m^k`. -/
theorem avgCoveredFraction_le {Pos Live : Type*} [Fintype Pos] [DecidableEq Pos] [Fintype Live]
    [DecidableEq Live] (e : Live ↪ Pos) {k m : ℕ} (n : ℕ) (hk : k ≠ 0) (hm : m ≠ 0)
    (hL : Fintype.card Live ≠ 0) :
    avgCoveredFraction e k m n ≤ coverageBound k m (Fintype.card Live) (Fintype.card Pos) n :=
  (avgCoveredFraction_le_exact e hk hm hL).trans (coverageBoundExact_le ..)

/-! ## Evaluating the Stirling numbers -/

/-- One row of the Stirling triangle from the previous one:
`S(n+1, j) = j · S(n, j) + S(n, j-1)`. -/
def stirlingStep (r : List ℕ) : List ℕ :=
  (List.range (r.length + 1)).map fun j => if j = 0 then 0 else j * r.getD j 0 + r.getD (j - 1) 0

/-- The row `[S(n,0), …, S(n,n)]` of Stirling numbers of the second kind. -/
def stirlingRow : ℕ → List ℕ
  | 0 => [1]
  | n + 1 => stirlingStep (stirlingRow n)

/-- Row `n` has `n + 1` entries. -/
theorem length_stirlingRow (n : ℕ) : (stirlingRow n).length = n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [stirlingRow, stirlingStep, ih]

/-- `stirlingRow n` lists `S(n, 0), …, S(n, n)`. -/
theorem stirlingRow_getD (n j : ℕ) : (stirlingRow n).getD j 0 = Nat.stirlingSecond n j := by
  induction n generalizing j with
  | zero => cases j <;> simp [stirlingRow]
  | succ n ih =>
    rw [stirlingRow, stirlingStep, length_stirlingRow, List.getD_eq_getElem?_getD,
      List.getElem?_map]
    by_cases hj : j < n + 1 + 1
    · rw [List.getElem?_range hj]
      cases j with
      | zero => simp
      | succ j =>
        show (if j + 1 = 0 then 0 else
          (j + 1) * (stirlingRow n).getD (j + 1) 0 + (stirlingRow n).getD (j + 1 - 1) 0) = _
        simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel, ih]
        rfl
    · rw [List.getElem?_eq_none (by simpa using hj),
        Nat.stirlingSecond_eq_zero_of_lt (by omega)]
      rfl

/-- `S(18, j)` for `j ≤ 18`, by kernel reduction. -/
theorem stirlingRow_18 : stirlingRow 18 = [0, 1, 131071, 64439010, 2798806985, 28958095545,
    110687251039, 197462483400, 189036065010, 106175395755, 37112163803, 8391004908, 1256328866,
    125854638, 8408778, 367200, 9996, 153, 1] := by
  decide +kernel

/-- `S(22, j)` for `j ≤ 22`, by kernel reduction. -/
theorem stirlingRow_22 : stirlingRow 22 = [0, 1, 2097151, 5228079450, 727778623825,
    19137821912055, 163305339345225, 602762379967440, 1142399079991620, 1241963303533920,
    835143799377954, 366282500870286, 108823356051137, 22496861868481, 3295165281331,
    345615943200, 26046574004, 1404142047, 53374629, 1389850, 23485, 231, 1] := by
  decide +kernel

/-- A bracket `2^-a ≤ x^c ≤ 2^-b` for `x = N / 2^E`, reduced to two inequalities between
natural numbers. -/
theorem pow_bracket {x : ℚ} {N E : ℕ} (hx : x = N / 2 ^ E) {a b c : ℕ}
    (h1 : 2 ^ (E * c) ≤ N ^ c * 2 ^ a) (h2 : N ^ c * 2 ^ b ≤ 2 ^ (E * c)) :
    1 / 2 ^ a ≤ x ^ c ∧ x ^ c ≤ 1 / 2 ^ b := by
  have hx' : x ^ c = (N ^ c : ℕ) / (2 ^ (E * c) : ℕ) := by
    rw [hx, div_pow, ← pow_mul]; push_cast; rfl
  rw [hx', div_le_div_iff₀ (by positivity) (by positivity),
    div_le_div_iff₀ (by positivity) (by positivity)]
  constructor
  · exact_mod_cast (by simpa [mul_comm] using h1 : 1 * 2 ^ (E * c) ≤ N ^ c * 2 ^ a)
  · exact_mod_cast (by simpa [mul_comm] using h2 : N ^ c * 2 ^ b ≤ 1 * 2 ^ (E * c))

/-! ## Bonsai: `k = 18` trees of `2^10` leaves, `2^32` positions -/

/-- NUM2, custody keys: the bound at `n = 2^28` signatures on all `2^32` positions, as an exact
rational. -/
theorem coverageBound_custody_eq :
    coverageBound 18 (2 ^ 10) (2 ^ 32) (2 ^ 32) (2 ^ 28) =
      443647008017937874153837969 / 2 ^ 252 := by
  simp only [coverageBound, sum_range_succ, sum_range_zero, ← stirlingRow_getD, stirlingRow_18]
  norm_num

/-- NUM2, custody keys: the bound at `n = 2^28` is at most `2^-163`. -/
theorem coverageBound_custody_le :
    coverageBound 18 (2 ^ 10) (2 ^ 32) (2 ^ 32) (2 ^ 28) ≤ 1 / 2 ^ 163 := by
  rw [coverageBound_custody_eq]
  norm_num

/-- NUM2, custody keys: `log₂` of the bound at `n = 2^28` lies in `[-163.49, -163.48]`. -/
theorem coverageBound_custody_bracket :
    1 / 2 ^ 16349 ≤ coverageBound 18 (2 ^ 10) (2 ^ 32) (2 ^ 32) (2 ^ 28) ^ 100 ∧
      coverageBound 18 (2 ^ 10) (2 ^ 32) (2 ^ 32) (2 ^ 28) ^ 100 ≤ 1 / 2 ^ 16348 :=
  pow_bracket coverageBound_custody_eq (by decide +kernel) (by decide +kernel)

/-- NUM2, regular keys: the bound at `n = 2^21` signatures on the `2^23` live positions out of
`2^32`, as an exact rational. -/
theorem coverageBound_regular_eq :
    coverageBound 18 (2 ^ 10) (2 ^ 23) (2 ^ 32) (2 ^ 21) = 5678266212792053029 / 2 ^ 225 := by
  simp only [coverageBound, sum_range_succ, sum_range_zero, ← stirlingRow_getD, stirlingRow_18]
  norm_num

/-- NUM2, regular keys: the bound at `n = 2^21` is at most `2^-162`. -/
theorem coverageBound_regular_le :
    coverageBound 18 (2 ^ 10) (2 ^ 23) (2 ^ 32) (2 ^ 21) ≤ 1 / 2 ^ 162 := by
  rw [coverageBound_regular_eq]
  norm_num

/-- NUM2, regular keys: `log₂` of the bound at `n = 2^21` lies in `[-162.70, -162.69]`. -/
theorem coverageBound_regular_bracket :
    1 / 2 ^ 16270 ≤ coverageBound 18 (2 ^ 10) (2 ^ 23) (2 ^ 32) (2 ^ 21) ^ 100 ∧
      coverageBound 18 (2 ^ 10) (2 ^ 23) (2 ^ 32) (2 ^ 21) ^ 100 ≤ 1 / 2 ^ 16269 :=
  pow_bracket coverageBound_regular_eq (by decide +kernel) (by decide +kernel)

/-- NUM2, custody keys: in the ideal experiment with `2^32` live positions out of `2^32`, the
expected covered fraction is at most `2^-163` for every number of signatures `n ≤ 2^28`. -/
theorem avgCoveredFraction_custody_le_sharp {Pos Live : Type*} [Fintype Pos] [DecidableEq Pos]
    [Fintype Live] [DecidableEq Live] (e : Live ↪ Pos) (hLive : Fintype.card Live = 2 ^ 32)
    (hPos : Fintype.card Pos = 2 ^ 32) {n : ℕ} (hn : n ≤ 2 ^ 28) :
    avgCoveredFraction e 18 (2 ^ 10) n ≤ 1 / 2 ^ 163 := by
  refine (avgCoveredFraction_le e n (by norm_num) (by norm_num) (by rw [hLive]; norm_num)).trans ?_
  rw [hLive, hPos]
  exact (coverageBound_mono _ _ _ _ hn).trans coverageBound_custody_le

/-- NUM2, custody keys: the expected covered fraction is at most `2^-160` for every
`n ≤ 2^28`. -/
theorem avgCoveredFraction_custody_le {Pos Live : Type*} [Fintype Pos] [DecidableEq Pos]
    [Fintype Live] [DecidableEq Live] (e : Live ↪ Pos) (hLive : Fintype.card Live = 2 ^ 32)
    (hPos : Fintype.card Pos = 2 ^ 32) {n : ℕ} (hn : n ≤ 2 ^ 28) :
    avgCoveredFraction e 18 (2 ^ 10) n ≤ 1 / 2 ^ 160 :=
  (avgCoveredFraction_custody_le_sharp e hLive hPos hn).trans (by norm_num)

/-- NUM2, regular keys: in the ideal experiment with `2^23` live positions out of `2^32`, the
expected covered fraction is at most `2^-162` for every number of signatures `n ≤ 2^21`. -/
theorem avgCoveredFraction_regular_le_sharp {Pos Live : Type*} [Fintype Pos] [DecidableEq Pos]
    [Fintype Live] [DecidableEq Live] (e : Live ↪ Pos) (hLive : Fintype.card Live = 2 ^ 23)
    (hPos : Fintype.card Pos = 2 ^ 32) {n : ℕ} (hn : n ≤ 2 ^ 21) :
    avgCoveredFraction e 18 (2 ^ 10) n ≤ 1 / 2 ^ 162 := by
  refine (avgCoveredFraction_le e n (by norm_num) (by norm_num) (by rw [hLive]; norm_num)).trans ?_
  rw [hLive, hPos]
  exact (coverageBound_mono _ _ _ _ hn).trans coverageBound_regular_le

/-- NUM2, regular keys: the expected covered fraction is at most `2^-160` for every
`n ≤ 2^21`. -/
theorem avgCoveredFraction_regular_le {Pos Live : Type*} [Fintype Pos] [DecidableEq Pos]
    [Fintype Live] [DecidableEq Live] (e : Live ↪ Pos) (hLive : Fintype.card Live = 2 ^ 23)
    (hPos : Fintype.card Pos = 2 ^ 32) {n : ℕ} (hn : n ≤ 2 ^ 21) :
    avgCoveredFraction e 18 (2 ^ 10) n ≤ 1 / 2 ^ 160 :=
  (avgCoveredFraction_regular_le_sharp e hLive hPos hn).trans (by norm_num)

/-! ## Sanity check at [R3.1]'s example parameters -/

/-- [R3.1] example (`a = 14`, `k = 22`, `h = 64`, `q_s = 2^64`): the bound is `Bell(22) / 2^308`,
with `Bell(22) = Σ_j S(22,j) = 4506715738447323`. -/
theorem coverageBound_r31_eq :
    coverageBound 22 (2 ^ 14) (2 ^ 64) (2 ^ 64) (2 ^ 64) = 4506715738447323 / 2 ^ 308 := by
  simp only [coverageBound, sum_range_succ, sum_range_zero, ← stirlingRow_getD, stirlingRow_22]
  set_option exponentiation.threshold 400 in norm_num

/-- [R3.1] example: the bound lies strictly above `2^-256` and at most `1.0007 · 2^-256`, so its
`log₂` lies in `(-256, -255.998]`. -/
theorem coverageBound_r31 :
    1 / 2 ^ 256 < coverageBound 22 (2 ^ 14) (2 ^ 64) (2 ^ 64) (2 ^ 64) ∧
      coverageBound 22 (2 ^ 14) (2 ^ 64) (2 ^ 64) (2 ^ 64) ≤ 10007 / 10000 / 2 ^ 256 := by
  rw [coverageBound_r31_eq]
  set_option exponentiation.threshold 400 in constructor <;> norm_num

/-- [R3.1] example: `log₂` of the bound lies in `[-256.00, -255.99]`. -/
theorem coverageBound_r31_bracket :
    1 / 2 ^ 25600 ≤ coverageBound 22 (2 ^ 14) (2 ^ 64) (2 ^ 64) (2 ^ 64) ^ 100 ∧
      coverageBound 22 (2 ^ 14) (2 ^ 64) (2 ^ 64) (2 ^ 64) ^ 100 ≤ 1 / 2 ^ 25599 :=
  pow_bracket coverageBound_r31_eq (by decide +kernel) (by decide +kernel)

end BonsaiProof.Numerics.ForsCoverage
