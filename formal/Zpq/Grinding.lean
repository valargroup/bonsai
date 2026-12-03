module

public import Zpq.Signer
public import Mathlib.Tactic

@[expose] public section

namespace Zpq

private theorem first_zero (f : Nat → α) (score : α → Nat) (target : Nat) (start : Nat) :
    firstAccepted (m := Id) f score target 0 start = none := rfl

private theorem first_succ (f : Nat → α) (score : α → Nat) (target : Nat) (fuel start : Nat) :
    firstAccepted (m := Id) f score target (fuel+1) start =
      (if score (f start) == target then some (f start)
       else firstAccepted (m := Id) f score target fuel (start+1)) := rfl

theorem firstAccepted_none (f : Nat → α) (score : α → Nat) (target : Nat) (fuel start : Nat) :
    firstAccepted (m := Id) f score target fuel start = none ↔
      ∀ i < fuel, score (f (start+i)) ≠ target := by
  induction fuel generalizing start with
  | zero => simp [first_zero]
  | succ fuel ih =>
    rw [first_succ]
    simp only [beq_iff_eq]
    by_cases hit : score (f start) = target
    · simp [hit]
      exact ⟨0, by omega, by simpa using hit⟩
    · simp only [hit, ↓reduceIte, ih]
      constructor
      · intro h i hi
        cases i with
        | zero => simpa using hit
        | succ i => simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h i (by omega)
      · intro h i hi
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h (i+1) (by omega)

theorem firstAccepted_some (f : Nat → α) (score : α → Nat) (target : Nat) (fuel start : Nat) (out : α) :
    firstAccepted (m := Id) f score target fuel start = some out ↔
      ∃ i < fuel, f (start+i) = out ∧ score out = target ∧
        ∀ j < i, score (f (start+j)) ≠ target := by
  induction fuel generalizing start with
  | zero => simp [first_zero]
  | succ fuel ih =>
    rw [first_succ]
    simp only [beq_iff_eq]
    by_cases hit : score (f start) = target
    · simp only [hit, ↓reduceIte]
      constructor
      · intro equalOptions
        have eq := Option.some.inj equalOptions
        exact ⟨0, by omega, by simpa using eq, eq ▸ hit, by omega⟩
      · rintro ⟨i, _, eq, _, previous⟩
        have : i = 0 := by
          by_contra! hn
          exact previous 0 (by omega) (by simpa using hit)
        apply congrArg some
        simpa [this] using eq
    · simp only [hit, ↓reduceIte, ih]
      constructor
      · rintro ⟨i, hi, eq, good, previous⟩
        refine ⟨i+1, by omega, ?_, good, ?_⟩
        · simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using eq
        intro j hj
        cases j with
        | zero => simpa using hit
        | succ j => simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using previous j (by omega)
      · rintro ⟨i, hi, eq, good, previous⟩
        cases i with
        | zero => exact False.elim (hit (by simpa [← eq] using good))
        | succ i =>
          refine ⟨i, by omega, ?_, good, ?_⟩
          · simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using eq
          intro j hj
          simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using previous (j+1) (by omega)

/-- Subprobability of returning a view in an event of conditional mass a on a
fresh independent passing draw. Exhaustion contributes no returned view. -/
def iidFirstMass (rate a : ℚ) : Nat → ℚ
  | 0 => 0
  | n+1 => rate*a + (1-rate) * iidFirstMass rate a n

theorem iidFirstMass_exact (rate a : ℚ) (n : Nat) :
    iidFirstMass rate a n = (1 - (1-rate)^n) * a := by
  induction n with
  | zero => simp [iidFirstMass]
  | succ n ih => rw [iidFirstMass, ih, pow_succ]; ring

end Zpq
end
