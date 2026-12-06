module

public import Zpq.ReportLayout
public import Zpq.WideHistory

@[expose] public section
namespace Zpq.Game.Selection.Coupling
open ByteTrace Finset
noncomputable section
open scoped Classical

/-- The ideal run continues without observing exceptions. Its inner table
can be numbered in order of first use for the identity naming alone. -/
structure Numbered (n b : ℕ) where
  schedule : Wide.Schedule n b
  history : Wide.Table n → History
  indexed : ∀ x, ∃ pk idx, Wide.Indexed pk (history x) x idx ∧
    Wide.actions x schedule = Wide.project idx (history x)

def Numbered.mean (d : Numbered n b) (f : History → ℚ) :=
  (∑ x, f (d.history x)) / Fintype.card (Wide.Table n)

theorem Numbered.loss (d : Numbered n b) :
    d.mean (fun h => if clean h then 0 else 1) ≤ (pairs n + n*b : ℕ)/(2:ℚ)^512 := by
  refine le_trans ?_ (Wide.bound d.schedule)
  refine div_le_div_of_nonneg_right (sum_le_sum fun x _ => ?_) (by positivity)
  obtain ⟨pk,idx,ok,view⟩ := d.indexed x
  cases e : clean (d.history x) with
  | true => simp [e]; split <;> norm_num
  | false => simp [e,Wide.historyBad ok _ view e]


end
end Zpq.Game.Selection.Coupling
end
