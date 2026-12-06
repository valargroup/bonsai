module

public import Zpq.SecretConflict

@[expose] public section
namespace Zpq.Game.ByteTrace
noncomputable section

def traces (mode : Mode) (a : Bytes → Strategy s q) (r : Route) :=
  seeded fun k l seed => run r (session mode a k l seed) []

/-- Only histories supported by the actual finite execution require coverage. -/
def Every (P : α → Prop) : Coins α → Prop
  | .result x => P x
  | .draw _ k => ∀ i, Every P (k i)

private theorem supported {f g : α → ℚ} (c : Coins α) (P : α → Prop)
    (all : Every P c) (h : ∀ x, P x → f x ≤ g x) : expect c f ≤ expect c g := by
  induction c with
  | result x => exact h x all
  | draw n k ih =>
    rw [expect,expect]
    exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ => ih i (all i)) (by positivity)

abbrev Test := History → Option (Bytes × Bytes)

/-- A test predicts twenty bytes. An inactive slot contributes nothing.
The 40-byte derivation key can be charged by its first twenty bytes alone. -/
def reward (test : Test) (f : Bytes → Bytes → ℚ) (z : Bool × History) : ℚ :=
  match test z.2 with
  | none => 0
  | some (guess,actual) => f guess actual

def equal20 (guess actual : Bytes) : ℚ :=
  if guess.length = 20 ∧ actual.take 20 = guess then 1 else 0

/-- The two obligations are structural coverage and a one-slot distribution
identity. Other slots may be correlated. The identity must hold without
conditioning on earlier guesses having missed. -/
structure Charges (rows : Coins (Bool × History)) (event : History → Prop) (n : ℕ) where
  test : Fin n → Test
  cover : Every (fun z => event z.2 → ∃ i, reward (test i) equal20 z = 1) rows
  resample : ∀ i (f : Bytes → Bytes → ℚ), expect rows (reward (test i) f) =
    expect rows (reward (test i) fun guess _ => expect (sampleBytes 20) (f guess))

attribute [local irreducible] sampleBytes expect

private theorem single (guess : Bytes) :
    expect (sampleBytes 20) (equal20 guess) ≤ 1 / (2:ℚ)^160 := by
  unfold equal20
  by_cases len : guess.length = 20
  · simpa [len] using prefix_hit 20 le_rfl {guess} (by simp [len])
  · simp [len,expect_const]

theorem expectSum (c : Coins α) (f : ι → α → ℚ) (s : Finset ι) :
    expect c (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, expect c (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [expect_const]
  | insert i s hi ih => simp only [Finset.sum_insert hi,expect_add,ih]

open scoped Classical in
theorem chargeBound {rows : Coins (Bool × History)} {event : History → Prop} {n : ℕ}
    (c : Charges rows event n) :
    expect rows (fun z => if decide (event z.2) then 1 else 0) ≤ n / (2:ℚ)^160 := by
  let f := fun i => reward (c.test i) equal20
  have nn (z : Bool × History) (i : Fin n) (_ : i ∈ Finset.univ) : 0 ≤ f i z := by
    unfold f reward equal20
    split <;> (try split) <;> norm_num
  have row (i : Fin n) : expect rows (f i) ≤ 1 / (2:ℚ)^160 := by
    unfold f
    rw [c.resample]
    refine le_trans (expect_mono rows (g := fun _ => 1 / (2:ℚ)^160) ?_) (expect_const _ _).le
    intro z
    unfold reward
    split
    · norm_num
    · exact single _
  refine le_trans (b := expect rows (fun z => ∑ i, f i z)) ?_ ?_
  · apply supported rows _ c.cover
    intro z cover
    split
    · next bad =>
      obtain ⟨i,hit⟩ := cover (of_decide_eq_true bad)
      exact hit.ge.trans (Finset.single_le_sum (nn z) (Finset.mem_univ i))
    · exact Finset.sum_nonneg (nn z)
  · rw [expectSum]
    simpa [div_eq_mul_inv] using Finset.sum_le_sum (s := Finset.univ) (fun i _ => row i)

theorem observed (mode : Mode) (a : Bytes → Strategy s q) (r : Route)
    (out : Bool × History → Bool) :
    probability (observe mode a r out) =
      expect (traces mode a r) (fun z => if out z then 1 else 0) := by
  simp only [observe,traces,seeded,probability,expect_bind,expect]

theorem keyBound (mode : Mode) (a : Bytes → Strategy s q)
    (c : Charges (traces mode a splitKeys) SecretPair q) :
    probability (experiment mode a) ≤ probability (game mode a splitKeys) + q / (2:ℚ)^160 := by
  refine (replaceUntilGuess mode a).trans (add_le_add (le_refl _) ?_)
  rw [secretLoss,observed]
  exact chargeBound c

theorem hiddenBound (mode : Mode) (a : Bytes → Strategy s q)
    (c : Charges (traces mode a blind) HiddenPair n) :
    probability (game mode a splitKeys) ≤ probability (game mode a blind) + n / (2:ℚ)^160 := by
  refine (hideUntilGuess mode a).trans (add_le_add (le_refl _) ?_)
  rw [hiddenLoss,observed]
  exact chargeBound c

end
end Zpq.Game.ByteTrace
end
