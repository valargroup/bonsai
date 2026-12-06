module

public import Zpq.ByteGames

@[expose] public section
namespace Zpq.Game.ByteTrace

/-- A call together with the exact history available before that call.
The history is newest first. -/
def Occurs (h before : History) (c : Call) : Prop :=
  ∃ newer y, h = newer ++ (c,y)::before

theorem Occurs.here (h : History) (c : Call) (y : Bytes) : Occurs ((c,y)::h) h c :=
  ⟨[],y,rfl⟩

theorem Occurs.later {h b : History} {c : Call} (o : Occurs h b c) (row : Call × Bytes) :
    Occurs (row::h) b c := by
  obtain ⟨newer,y,rfl⟩ := o
  exact ⟨row::newer,y,rfl⟩

private theorem insert_other (st : Tables) {a b : Algorithm} {x y : Bytes}
    (diff : a ≠ b ∨ x ≠ y) (v : Bytes) :
    lookup (st.insert b y v) a x = lookup st a x := by
  cases a <;> cases b <;> simp_all [lookup,Tables.insert,Tables.entries,List.lookup_cons] <;>
    simp [beq_eq_false_iff_ne.mpr diff]

open scoped Classical in
theorem lookupAfter (r : Route) (h : History) (d : Call) (y : Bytes)
    (alg : Algorithm) (x : Bytes) :
    lookup (table r ((d,y)::h)) alg x =
      if alg = d.alg ∧ x = r h d then (lookup (table r h) alg x).or (some y)
      else lookup (table r h) alg x := by
  classical
  rw [table]
  by_cases eq : alg = d.alg ∧ x = r h d
  · rw [ite_eq_left eq,eq.1,eq.2]
    cases old : lookup (table r h) d.alg (r h d) with
    | none =>
      cases d with
      | mk o a b => cases a <;> simp [lookup,Tables.insert,Tables.entries]
    | some => exact old
  · rw [ite_eq_right eq]
    split
    · exact insert_other _ (not_and_or.mp eq) _
    · rfl

private theorem corresponding (r t : Route) (h : History) (alg : Algorithm) (x y : Bytes)
    (same : ∀ b d, Occurs h b d → alg = d.alg → (x = r b d ↔ y = t b d)) :
    lookup (table r h) alg x = lookup (table t h) alg y := by
  induction h with
  | nil => cases alg <;> rfl
  | cons row h ih =>
    obtain ⟨d,v⟩ := row
    rw [lookupAfter,lookupAfter,ih (fun b c oc => same b c (oc.later _))]
    by_cases ha : alg = d.alg
    · simp only [ha, true_and, same h d (.here h d v) ha]
    · simp [ha]

/-- A conflicting lookup requires two calls with the same hash algorithm for
which the two ways of indexing the tables disagree about equality. -/
theorem conflictWitness (r t : Route) (h : History) (bad : conflict r t h = true) :
    ∃ b c b' d, Occurs h b c ∧ Occurs b b' d ∧ c.alg = d.alg ∧
      ¬ (r b c = r b' d ↔ t b c = t b' d) := by
  induction h with
  | nil => contradiction
  | cons row h ih =>
    obtain ⟨c,y⟩ := row
    rw [conflict,Bool.or_eq_true] at bad
    rcases bad with bad | bad
    · by_contra! good
      have heq : prior r h c = prior t h c :=
        corresponding r t h _ _ _ (fun b d o ha => good h c b d (.here h c y) o ha)
      simp [heq] at bad
    · obtain ⟨b,e,b',d,o,rest⟩ := ih bad
      exact ⟨b,e,b',d,o.later _,rest⟩

end Zpq.Game.ByteTrace
end
