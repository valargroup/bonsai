module

public import Zpq.PrivateProbe
public import Zpq.Grinding

@[expose] public section
namespace Zpq.PrivateProbe

variable {I V : Type} [DecidableEq I]

/-- The query and target may depend on every released table value. An input
already inspected is a cache read and has no fresh assignment. -/
def fresh (seen : Finset I) (i : I) (v : V) : Probe I V seen :=
  if h : i ∈ seen then .skip else .test i v h

/-- Inspect the canonical counter rows in order, including failed rows.
The continuation may inspect more entries before choosing a competitor. -/
def prepare (addr : ℕ → I) (pass : V → Bool)
    (k : ℕ → V → (seen : Finset I) → Probe I V seen) :
    ℕ → ℕ → (seen : Finset I) → Probe I V seen
  | 0, _, _ => .skip
  | fuel+1, start, seen => .release (addr start) fun v =>
      if pass v then k start v (insert (addr start) seen)
      else prepare addr pass k fuel (start+1) (insert (addr start) seen)

private theorem reaches (addr : ℕ → I) (pass : V → Bool) (choose : ℕ → V → I)
    (x : I → V) (seen : Finset I) (fuel start j : ℕ) (v : V)
    (selected : firstAccepted (m := Id) (fun i => (i,x (addr i)))
      (fun a => if pass a.2 then 0 else 1) 0 fuel start = some (j,v))
    (diff : choose j v ≠ addr j) (unused : choose j v ∉ seen)
    (matchValue : x (choose j v) = v) :
    (prepare addr pass (fun i u s => fresh s (choose i u) u) fuel start seen).read x =
      some (choose j v,v) := by
  induction fuel generalizing start seen with
  | zero => contradiction
  | succ fuel ih =>
    change (if ((if pass (x (addr start)) then 0 else 1 : ℕ) == 0) then
      some (start,x (addr start)) else firstAccepted (m := Id) _ _ _ fuel (start+1)) =
      some (j,v) at selected
    by_cases ok : pass (x (addr start)) = true
    · simp [ok] at selected
      obtain ⟨rfl,rfl⟩ := selected
      simp [prepare, Probe.read, ok, fresh, diff, unused]
    · simp [ok] at selected
      have hv := (firstAccepted_some _ _ _ _ _ _).mp selected
      obtain ⟨_,_,_,good,_⟩ := hv
      have ne : choose j v ≠ addr start := by
        intro eq
        rw [eq] at matchValue
        simp [← matchValue, ok] at good
      simp only [prepare, Probe.read, ok]
      exact ih _ _ selected (by simp [ne, unused])

/-- The first passing encoding is generally biased. Even a competitor chosen
from that encoding and counter costs at most one uniform prefix guess.
A failed earlier counter cannot match and the selected row is excluded. -/
theorem encodingMatch [Fintype I] [Fintype V] [Nonempty V] [DecidableEq V]
    (addr : ℕ → I) (encode : V → Bytes) (choose : ℕ → V → I) (fuel : ℕ) :
    (∑ x : I → V, (match firstAccepted (m := Id) (fun i => (i,x (addr i)))
        (fun a => if validEncoding (encode a.2) then 0 else 1) 0 fuel 0 with
      | none => (0:ℚ)
      | some (j,v) => if choose j v ≠ addr j ∧ x (choose j v) = v then 1 else 0)) /
        Fintype.card (I → V) ≤ 1 / (Fintype.card V : ℚ) := by
  let p := prepare addr (fun v => validEncoding (encode v))
    (fun i v s => fresh s (choose i v) v) fuel 0 ∅
  refine le_trans (div_le_div_of_nonneg_right (Finset.sum_le_sum ?_) (by positivity))
    (hiddenGuess p)
  intro x _
  have nonneg : 0 ≤ hit p x := by unfold hit; split <;> (try split) <;> norm_num
  split
  · exact nonneg
  · rename_i j v sel
    split
    · next h =>
        have r : p.read x = some (choose j v,v) :=
          reaches addr (fun u => validEncoding (encode u)) choose x ∅ fuel 0 j v sel
            h.1 (by simp) h.2
        simp [hit, r, h.2]
    · exact nonneg

end Zpq.PrivateProbe
end
