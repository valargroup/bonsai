import BonsaiProof.Compression.TwinBudget
import BonsaiProof.Compression.ProfileSearch

/-!
# Structural cost rules for profile algorithms

One induction per constructor, independent of the hash implementation
and of which queries the budget counts.
-/

namespace BonsaiProof.Compression.Budget

open BonsaiSpec.Scheme

variable {m : Type → Type} [Monad m] (bgt : Budget m)
  {α β : Type} {n : ℕ}

theorem ret (x : α) (n : ℕ) : bgt.B n (pure x) :=
  bgt.mono (Nat.zero_le _) (bgt.pure' _)

theorem freeVector [LawfulMonad m] : ∀ {k : ℕ} (f : Fin k → m α),
    (∀ i, bgt.B 0 (f i)) → bgt.B 0 (Vector.ofFnM f)
  | 0, f, _ => by rw [Vector.ofFnM_zero]; exact bgt.pure' _
  | k + 1, f, h => by
    rw [Vector.ofFnM_succ]
    exact bgt.zero_bind (freeVector (fun i => f i.castSucc) fun _ => h _)
      fun _ => bgt.zero_bind (h (Fin.last k)) fun _ => bgt.pure' _

theorem treeFull {leaf : ℕ → m α}
    {parent : ℕ → ℕ → α → α → m α}
    (hl : ∀ i, bgt.B n (leaf i)) (hp : ∀ h i l r, bgt.B 0 (parent h i l r)) (x h i : ℕ) :
    bgt.B (2 ^ h * n) (subtree leaf parent x h i) := by
  induction h generalizing i with
  | zero =>
    rw [subtree, pow_zero, one_mul]
    exact bgt.bind' (hl i) fun _ => bgt.pure' _
  | succ h ih =>
    rw [subtree, pow_succ, mul_comm _ 2, mul_assoc, two_mul]
    exact bgt.bind' (ih _) fun _ => bgt.bind' (ih _) fun _ => bgt.bind' (hp _ _ _ _) fun _ => bgt.pure' _

theorem treePruned {leaf sibling : ℕ → m α}
    {parent : ℕ → ℕ → α → α → m α}
    (hl : ∀ i, bgt.B n (leaf i)) (hp : ∀ h i l r, bgt.B 0 (parent h i l r))
    (hs : ∀ j, bgt.B n (sibling j)) (built x h : ℕ) :
    bgt.B (2 ^ h * n) (prunedSubtree leaf parent sibling built x h) := by
  induction h with
  | zero => exact bgt.treeFull hl hp _ _ _
  | succ h ih =>
    rw [prunedSubtree]
    split
    · exact bgt.treeFull hl hp _ _ _
    refine bgt.mono ?_ (bgt.bind' ih fun _ => bgt.bind' (hs _) fun _ => bgt.bind' (hp _ _ _ _) fun _ =>
      bgt.pure' _)
    rw [pow_succ, mul_comm _ 2, mul_assoc, two_mul]
    simp only [add_zero]
    exact Nat.add_le_add_left (Nat.le_mul_of_pos_left _ (by positivity)) _

theorem counterCost {a : UInt32 → m (Option α)} (ha : ∀ c, bgt.B n (a c)) :
    bgt.B (2 ^ 32 * n) (smallestCounter a) := by
  suffices ∀ fuel c, bgt.B (fuel * n) (searchFrom a fuel c) from this _ _
  intro fuel
  induction fuel with
  | zero => intro c; rw [searchFrom]; exact bgt.ret _ _
  | succ fuel ih =>
    intro c
    rw [searchFrom, Nat.succ_mul, add_comm]
    refine bgt.bind' (ha c) fun r => ?_
    cases r
    · exact ih _
    · exact bgt.ret _ _

theorem layerCost (cost : α → ℕ) (xs : List α) (b : β) (f : α → β → m (ForInStep β))
    (hf : ∀ a b, bgt.B (cost a) (f a b)) : bgt.B (xs.map cost).sum (forIn xs b f) := by
  induction xs generalizing b with
  | nil => simp only [List.forIn_nil]; exact bgt.ret _ _
  | cons a xs ih =>
    rw [List.forIn_cons, List.map_cons, List.sum_cons]
    refine bgt.bind' (hf a b) fun v => ?_
    cases v
    · exact bgt.ret _ _
    · exact ih _

end BonsaiProof.Compression.Budget
