module

public import Mathlib.Tactic

@[expose] public section
namespace Zpq.PrivateProbe

/- Fix the public coins, dummy replies and the number of the probe to inspect.
The only other observations allowed before that probe are releases. An earlier
secret match cannot affect this tree. In particular there is no branch on a miss. -/
variable {I V : Type} [DecidableEq I]

inductive Probe (I V : Type) [DecidableEq I] : Finset I → Type where
  | skip {seen} : Probe I V seen
  | test {seen} (i : I) (guess : V) (hidden : i ∉ seen) : Probe I V seen
  | release {seen} (i : I) (next : V → Probe I V (insert i seen)) : Probe I V seen

def Probe.read {seen : Finset I} (p : Probe I V seen) (x : I → V) : Option (I × V) :=
  match p with
  | .skip => none
  | .test i v _ => some (i,v)
  | .release i k => (k (x i)).read x

/-- The selected coordinate and guess survive every replacement of that
coordinate, even when the release schedule itself depends on prior values. -/
theorem unchanged {seen : Finset I} (p : Probe I V seen) (x : I → V) {i : I} {v : V}
    (h : p.read x = some (i,v)) (w : V) :
    i ∉ seen ∧ p.read (Function.update x i w) = some (i,v) := by
  induction p with
  | skip => simp [Probe.read] at h
  | test j u hidden =>
    simp only [Probe.read, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl,rfl⟩ := h
    exact ⟨hidden, rfl⟩
  | release j k ih =>
    obtain ⟨fresh, same⟩ := ih (x j) h
    simp only [Finset.mem_insert, not_or] at fresh
    exact ⟨fresh.2, by simpa only [Probe.read, Function.update_of_ne (Ne.symm fresh.1)] using same⟩

variable {seen : Finset I} (p : Probe I V seen)

private def exchange (z : (I → V) × V) : (I → V) × V :=
  match p.read z.1 with
  | none => z
  | some (i,_) => (Function.update z.1 i z.2, z.1 i)

private theorem twice : Function.Involutive (exchange p) := by
  rintro ⟨x,w⟩
  cases h : p.read x with
  | none => simp [exchange,h]
  | some a =>
    obtain ⟨i,v⟩ := a
    simp [exchange,h,(unchanged p x h w).2]

variable [DecidableEq V]

def hit (x : I → V) : ℚ :=
  match p.read x with
  | none => 0
  | some (i,v) => if x i = v then 1 else 0

/-- Swap the secret tested at this slot with an independent spare value.
A skipped slot costs zero. No conditioning on the absence of earlier hits. -/
theorem hiddenGuess [Fintype I] [Fintype V] [Nonempty V] :
    (∑ x : I → V, hit p x) / Fintype.card (I → V) ≤ 1 / (Fintype.card V : ℚ) := by
  let e := (twice p).toPerm
  have row (x : I → V) : (∑ w : V, hit p (exchange p (x,w)).1) ≤ 1 := by
    cases h : p.read x with
    | none => simp [exchange, hit, h]
    | some a =>
      obtain ⟨i,v⟩ := a
      have eq (w : V) : hit p (exchange p (x,w)).1 = if w = v then 1 else 0 := by
        simp [exchange, hit, h, (unchanged p x h w).2]
      simp [eq]
  have total := Finset.sum_le_sum (s := Finset.univ) (fun x _ => row x)
  rw [← Fintype.sum_prod_type (fun z : (I → V) × V => hit p (exchange p z).1)] at total
  change (∑ z, (fun z : (I → V) × V => hit p z.1) (e z)) ≤ _ at total
  rw [Equiv.sum_comp e (fun z => hit p z.1), Fintype.sum_prod_type_right] at total
  rw [div_le_div_iff₀ (by positivity) (by positivity), mul_comm]
  simpa using total

end Zpq.PrivateProbe
end
