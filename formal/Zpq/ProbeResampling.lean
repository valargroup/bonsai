module

public import Zpq.PrivateProbe
public import Zpq.TraceCharges

@[expose] public section
namespace Zpq.Game.ByteTrace
open PrivateProbe
noncomputable section

private theorem expectDiv (c : Coins α) (f : α → ℚ) (d : ℚ) :
    expect c (fun x => f x / d) = expect c f / d := by
  induction c with
  | result => rfl
  | draw n k ih => simp only [expect, ih, ← Finset.sum_div, div_right_comm _ d]

private theorem commute (c : Coins α) (d : Coins β) (f : α → β → ℚ) :
    expect c (fun x => expect d (f x)) = expect d (fun y => expect c (fun x => f x y)) := by
  induction c with
  | result => rfl
  | draw n k ih =>
    simp only [expect, ih, expectDiv, expectSum]

variable {I : Type} [DecidableEq I]

/-- Draw a fresh twenty-byte value at each listed coordinate. -/
def tape : List I → Coins (I → Bytes)
  | [] => .result (fun _ => [])
  | j :: js => (tape js).bind fun x =>
      (sampleBytes 20).bind fun b => .result (Function.update x j b)

attribute [local irreducible] sampleBytes expect

theorem refresh {i : I} {xs : List I} (hi : i ∈ xs) (g : (I → Bytes) → ℚ) :
    expect (tape xs) g = expect (tape xs) (fun x =>
      expect (sampleBytes 20) fun w => g (Function.update x i w)) := by
  induction xs generalizing g with
  | nil => simp at hi
  | cons j xs ih =>
    simp only [tape, expect_bind, expect]
    by_cases eq : i = j
    · subst j
      simp only [Function.update_idem, expect_const]
    · rw [ih (by simpa [eq] using hi) (fun x =>
        expect (sampleBytes 20) fun b => g (Function.update x j b))]
      congr 1
      funext x
      rw [commute]
      simp only [Function.update_comm eq]

variable {seen : Finset I} (p : Probe I Bytes seen)

private def atIndex (i : I) (f : Bytes → Bytes → ℚ) (x : I → Bytes) : ℚ :=
  match p.read x with
  | some (j,v) => if j = i then f v (x i) else 0
  | none => 0

def probeReward (f : Bytes → Bytes → ℚ) (x : I → Bytes) : ℚ :=
  match p.read x with
  | some (i,v) => f v (x i)
  | none => 0

private theorem expand [Fintype I] (f : Bytes → Bytes → ℚ) (x : I → Bytes) :
    probeReward p f x = ∑ i, atIndex p i f x := by
  cases h : p.read x with
  | none => simp [probeReward, atIndex, h]
  | some a => obtain ⟨j,v⟩ := a; simp [probeReward, atIndex, h]

private theorem inactive (i : I) (f : Bytes → Bytes → ℚ) (x : I → Bytes)
    (h : ∀ v, p.read x ≠ some (i,v)) : atIndex p i f x = 0 := by
  cases e : p.read x with
  | none => simp [atIndex,e]
  | some a =>
    obtain ⟨j,v⟩ := a
    have ne : j ≠ i := by rintro rfl; exact h _ e
    simp [atIndex,e,ne]

/-- A slot can inspect released values before selecting its hidden target.
Changing an unselected coordinate cannot make that coordinate the target,
since changing it back would preserve the new selection. -/
theorem resampleProbe [Fintype I] (f : Bytes → Bytes → ℚ) :
    expect (tape (Finset.univ : Finset I).toList) (probeReward p f) =
    expect (tape (Finset.univ : Finset I).toList)
      (probeReward p (fun v _ => expect (sampleBytes 20) (f v))) := by
  simp only [funext (expand p f), funext (expand p (fun v _ => expect (sampleBytes 20) (f v))),
    expectSum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [refresh (i := i) (by simp) (atIndex p i f)]
  congr 1
  funext x
  by_cases sel : ∃ v, p.read x = some (i,v)
  · obtain ⟨v,h⟩ := sel
    simp [atIndex, h, fun w => (unchanged p x h w).2]
  · push Not at sel
    have none (w : Bytes) (v : Bytes) : p.read (Function.update x i w) ≠ some (i,v) := by
      intro h
      exact sel v (by simpa using (unchanged p _ h (x i)).2)
    simp only [inactive p i _ x sel, fun w => inactive p i f _ (none w), expect_const]

/-- The public coins may determine the entire probe tree. Each slot only
needs its own joint law of guess and target, including skipped probes. -/
def chargesOfProbes [Fintype I] {rows : Coins (Bool × History)} {event : History → Prop}
    {n : ℕ} (test : Fin n → Test)
    (cover : Every (fun z => event z.2 → ∃ i, reward (test i) equal20 z = 1) rows)
    (probes : Fin n → Coins (Probe I Bytes ∅))
    (law : ∀ i f, expect rows (reward (test i) f) =
      expect (probes i) fun tree =>
        expect (tape (Finset.univ : Finset I).toList) (probeReward tree f)) :
    Charges rows event n where
  test := test
  cover := cover
  resample i f := by
    rw [law, law]
    exact congrArg (expect (probes i)) (funext fun tree => resampleProbe tree f)

end
end Zpq.Game.ByteTrace
end
