module

public import Zpq.DigestLaw
public import Mathlib.Tactic

@[expose] public section
namespace Zpq.Game

open Finset

/-- A prior inner input for this public key can affect only one message and
randomizer. No assumption on the message length is needed. -/
theorem innerUnique {r r' pk m m' : Bytes} (len : r.length = r'.length)
    (eq : innerInput r pk m = innerInput r' pk m') : r = r' ∧ m = m' := by
  unfold innerInput at eq
  have width : (label ++ r ++ pk).length = (label ++ r' ++ pk).length := by simp [len]
  simpa using List.append_inj eq width

/-- Fresh outer replies at the distinct ranks preceding a prequery. -/
def allRejected (mode : Mode) : ℕ → Coins Bool
  | 0 => .result true
  | k+1 => (sampleBytes 64).bind fun bs =>
      if positionScore mode (parseDigest bs).index = 0 then .result false
      else allRejected mode k

theorem rejectionLaw (mode : Mode) (k : ℕ) :
    probability (allRejected mode k) = (1 - 1/(gateCount mode : ℚ))^k := by
  induction k with
  | zero => simp [allRejected]
  | succ k ih =>
    let p := probability (allRejected mode k)
    have split (bs : Bytes) :
        probability (if positionScore mode (parseDigest bs).index = 0 then .result false
          else allRejected mode k) =
        (if positionScore mode (parseDigest bs).index = 0 then -p else 0) + p := by
      split <;> simp [p]
    have const : liveMean mode (fun _ _ => -p) = -p := by
      cases mode <;> simp only [liveMean, mean_const _ (by decide : 0 < 2^23),
        mean_const _ (by decide : 0 < 2^32), mean_const _ (by decide : 0 < 2^180)]
    rw [allRejected, probability, expect_bind]
    change expect (sampleBytes 64) (fun bs =>
      probability (if positionScore mode (parseDigest bs).index = 0 then .result false
        else allRejected mode k)) = _
    simp_rw [split]
    rw [expect_add, expect_const, fresh_passing mode (fun _ _ => -p), const, pow_succ]
    unfold p
    rw [ih]
    ring

/-- A trial stops at a prequery or a passing digest. Repeated rejected
randomizers reuse the same reply, including after intervening trials. -/
def interrupt {α : Type} (prior pass : α → Bool) : List α → Bool
  | [] => false
  | r :: rs => if prior r then true else if pass r then false else interrupt prior pass rs

theorem discardRejected {α : Type} [DecidableEq α] (prior pass : α → Bool)
    (r : α) (rs : List α) :
    interrupt prior pass (r :: rs) =
      interrupt prior pass (r :: rs.filter (· ≠ r)) := by
  by_cases h : prior r = true
  · simp [interrupt,h]
  by_cases p : pass r = true
  · simp [interrupt,p]
  suffices interrupt prior pass rs = interrupt prior pass (rs.filter (· ≠ r)) by
    simpa [interrupt,h,p]
  induction rs with
  | nil => rfl
  | cons a as ih =>
    by_cases eq : a = r
    · subst a; simpa [interrupt,h,p]
    · simp [eq,interrupt,ih]

variable {n : ℕ} [NeZero n]

/-- A permutation maps each distinct randomizer to its zero-based rank.
The chance that all lower ranks fail is the corresponding geometric power. -/
def survival (mode : Mode) (rank : Fin n) : ℚ :=
  (1 - 1 / (gateCount mode : ℚ)) ^ rank.val

omit [NeZero n] in
private theorem geometric (mode : Mode) :
    (∑ j : Fin n, survival mode j) ≤ (gateCount mode : ℚ) := by
  let g : ℚ := gateCount mode
  have pos : 0 < g := by cases mode <;> norm_num [g,gateCount]
  have h : 0 ≤ 1 - 1 / g := by cases mode <;> norm_num [g,gateCount]
  unfold survival
  rw [Fin.sum_univ_eq_sum_range (fun i => (1 - 1 / g)^i)]
  have eq := geom_sum_mul (1 - 1 / g) n
  have hp := pow_nonneg h n
  rw [show 1 - 1 / g - 1 = -(1 / g) by ring, mul_neg, ← mul_div_assoc, mul_one, ← neg_div,
      div_eq_iff pos.ne'] at eq
  change _ ≤ g
  nlinarith [mul_nonneg hp pos.le]

/-- Symmetry of the completed order, without an independence assumption
between ranks. Swap the selected randomizer with each possible randomizer. -/
theorem rankBound (mode : Mode) (i : Fin n) :
    (∑ π : Equiv.Perm (Fin n), survival mode (π i)) /
      Fintype.card (Equiv.Perm (Fin n)) ≤ (gateCount mode : ℚ) / n := by
  have equal (j : Fin n) :
      (∑ π : Equiv.Perm (Fin n), survival mode (π j)) =
        ∑ π : Equiv.Perm (Fin n), survival mode (π i) := by
    simpa [Equiv.Perm.mul_apply] using
      (Equiv.sum_comp (Equiv.mulRight (Equiv.swap i j))
        (fun π : Equiv.Perm (Fin n) => survival mode (π i)))
  have row (π : Equiv.Perm (Fin n)) :
      (∑ j, survival mode (π j)) ≤ gateCount mode := by
    rw [Equiv.sum_comp π (survival mode)]
    exact geometric mode
  have total := sum_le_sum (s := univ) (fun π _ => row π)
  rw [sum_comm] at total
  simp_rw [equal] at total
  have hn : 0 < n := NeZero.pos n
  rw [div_le_div_iff₀ (by positivity) (by positivity), mul_comm, mul_comm (gateCount mode : ℚ)]
  simpa using total

/-- Union over the frozen prequery set for one message. Only its earliest
member can interrupt. Dropping the search cap can only increase the cost. -/
noncomputable def interference (mode : Mode) (prior : Finset (Fin n)) (π : Equiv.Perm (Fin n)) : ℚ :=
  ∑ i ∈ prior, if ∀ j ∈ prior, π i ≤ π j then probability (allRejected mode (π i).val) else 0

theorem firstInterference (mode : Mode) (prior : Finset (Fin n)) :
    (∑ π : Equiv.Perm (Fin n), interference mode prior π) /
      Fintype.card (Equiv.Perm (Fin n)) ≤ prior.card * ((gateCount mode : ℚ) / n) := by
  unfold interference
  simp_rw [rejectionLaw]
  change (∑ π : Equiv.Perm (Fin n), ∑ i ∈ prior,
    if ∀ j ∈ prior, π i ≤ π j then survival mode (π i) else 0) / _ ≤ _
  rw [sum_comm, Finset.sum_div]
  have nonneg (r : Fin n) : 0 ≤ survival mode r := by
    apply pow_nonneg
    cases mode <;> norm_num [gateCount]
  refine le_trans (b := ∑ _i ∈ prior, (gateCount mode : ℚ) / n) ?_ (by simp)
  refine sum_le_sum fun i _ => le_trans ?_ (rankBound mode i)
  exact div_le_div_of_nonneg_right
    (sum_le_sum fun π _ => by split <;> [exact le_rfl; exact nonneg _]) (by positivity)

omit [NeZero n] in
/-- Each exact first-stage input names one message. The frozen sets may
be different subsets of the final transcript on every execution path. -/
theorem prequeryBudget (msgs : Finset Bytes) (queries : Finset (Bytes × Fin n))
    (prior : Bytes → Finset (Fin n)) (sub : ∀ m ∈ msgs, ∀ r ∈ prior m, (m,r) ∈ queries) :
    ∑ m ∈ msgs, (prior m).card ≤ queries.card := by
  refine le_trans ?_ (card_filter_le queries (fun p => p.1 ∈ msgs))
  rw [← sum_card_fiberwise_eq_card_filter queries msgs Prod.fst]
  refine sum_le_sum fun m hm => card_le_card_of_injOn (fun r => (m,r)) ?_ ?_
  · exact fun r hr => mem_filter.mpr ⟨sub m hm r hr,rfl⟩
  · exact fun _ _ _ _ h => (Prod.mk.inj h).2

end Zpq.Game
end
