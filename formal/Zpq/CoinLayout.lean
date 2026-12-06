module

public import Zpq.OracleBounds

@[expose] public section
namespace Zpq.Game.Selection
noncomputable section

/-- Lay out an eager uniform sample for an adaptive byte experiment.
At every draw the bijection must account for both the answer and all
unused randomness. Different answers may rearrange later coins differently. -/
inductive Layout {α : Type} : Coins α → ℕ → Type where
  | done {x : α} {n} : Layout (.result x) n
  | draw {bits : ℕ} {k : Fin (2^bits) → Coins α} {n rest : ℕ}
      (split : Fin n ≃ Fin (2^bits) × Fin rest)
      (next : ∀ i, Layout (k i) rest) : Layout (.draw bits k) n

def Layout.run {c : Coins α} {n : ℕ} (l : Layout c n) (seed : Fin n) : α :=
  match l with
  | @done _ x _ => x
  | .draw split next => (next (split seed).1).run (split seed).2

theorem Layout.uniform {c : Coins α} {n : ℕ} (l : Layout c n) (pos : 0 < n) (f : α → ℚ) :
    expect c f = (∑ i, f (l.run i)) / n := by
  induction l with
  | @done x n => simp [expect,run,mul_div_cancel_left₀ _ (by positivity : (n:ℚ) ≠ 0)]
  | @draw bits k n rest e next ih =>
    have eq := Fintype.card_congr e
    simp only [Fintype.card_prod,Fintype.card_fin] at eq
    have pos' : 0 < rest := Nat.pos_of_mul_pos_left (eq ▸ pos : 0 < 2^bits * rest)
    have perm := e.sum_comp (fun z => f ((next z.1).run z.2))
    simp only [expect,ih _ pos',← Finset.sum_div,run]
    rw [perm,Fintype.sum_prod_type]
    have cast : (n:ℚ) = 2^bits * (rest:ℚ) := by exact_mod_cast eq
    rw [cast]
    ring

/-- A finite tree needs only the maximum number of bits on any one path.
There is always a layout, including for highly unbalanced rejection loops. -/
def depth : Coins α → ℕ
  | .result _ => 0
  | .draw b k => b + Finset.univ.sup fun i => depth (k i)

def canonical (c : Coins α) (budget : ℕ) (h : depth c ≤ budget) : Layout c (2^budget) :=
  match c with
  | .result _ => .done
  | .draw b k =>
    have enough : b + Finset.univ.sup (fun i => depth (k i)) ≤ budget := h
    have eq : Fintype.card (Fin (2^budget)) =
        Fintype.card (Fin (2^b) × Fin (2^(budget-b))) := by
      simp only [Fintype.card_prod,Fintype.card_fin,← pow_add]
      rw [Nat.add_sub_of_le (by omega : b ≤ budget)]
    .draw (Fintype.equivOfCardEq eq) fun i =>
      canonical (k i) (budget-b) (by
        have sub := Finset.le_sup (f := fun j => depth (k j)) (Finset.mem_univ i)
        omega)

end
end Zpq.Game.Selection
end
