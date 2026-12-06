module

public import Zpq.DecodeReserve

@[expose] public section
namespace Zpq.Game.Selection.Reserve
open ByteTrace
noncomputable section
open scoped Classical

theorem first_bind (d : Coins α) (k : α → Coins β) :
    first (d.bind k) = first (k (first d)) := by
  induction d with
  | result => rfl
  | draw _ _ ih => exact ih _

theorem otherCell (pool : Pool) {i j : Cell} (ne : j ≠ i) :
    peek (first (take i pool)).2 j = peek pool j := by
  unfold peek
  induction pool with
  | nil => simp only [take,first_bind,first]
  | cons row tail ih =>
    obtain ⟨k,v⟩ := row
    by_cases a : k = i
    · subst k; simp only [take,first_bind,first,Ne.symm ne,↓reduceDIte]
    · by_cases b : k = j
      · subst k; simp only [take,first_bind,first,ne,↓reduceDIte]
      · simp only [take,first_bind,first,a,b,↓reduceDIte,ih]

structure State where
  history : History
  pos : ℕ

def realReply (pool : Pool) (p : Policy) (h : History) (c : Call) : Bytes :=
  (prior blind h c).getD (twist p h c (read pool c.alg (p.address h c)))

def eval (pool : Pool) (p : Policy) (prog : Program α) (s : State) : α × State :=
  match prog with
  | .done x => (x,s)
  | .bits b k => eval pool p (k (peek pool (.toss s.pos b))) {s with pos := s.pos+1}
  | .ask c k =>
    let y := realReply pool p s.history c
    eval pool p (k y) {s with history := (c,y)::s.history}

theorem eval_bind (pool : Pool) (p : Policy) (prog : Program α)
    (k : α → Program β) (s : State) :
    eval pool p (prog >>= k) s =
      let z := eval pool p prog s
      eval pool p (k z.1) z.2 := by
  induction prog generalizing s with
  | done => rfl
  | bits _ _ ih => exact ih _ _
  | ask _ _ ih => exact ih _ _

def Remains (seed : Bytes) (w : Naming) (pool full : Pool) (s : State) :=
  ∀ i, Unused seed w s.history s.pos i → peek pool i = peek full i

theorem afterAsk {seed : Bytes} {w : Naming} {pool full : Pool} {s : State}
    (keep : Remains seed w pool full s) (c : Call) (y : Bytes) :
    Remains seed w pool full ⟨(c,y)::s.history,s.pos⟩ ∧
    Remains seed w (first (take (.hash c.alg ((policy seed w).address s.history c)) pool)).2
      full ⟨(c,y)::s.history,s.pos⟩ := by
  have old : Remains seed w pool full ⟨(c,y)::s.history,s.pos⟩ := by
    intro i free
    apply keep
    cases i with
    | toss => exact free
    | hash => exact fun b d o => free b d (o.later _)
  refine ⟨old,fun i free => (otherCell _ ?_).trans (old i free)⟩
  rintro rfl
  exact free s.history c (.here _ _ _) rfl rfl

attribute [local irreducible] policy prior blind

theorem readOnly (seed : Bytes) (w : Naming) (full : Pool) (prog : Program α)
    (s : State) (pool : Pool) (memo : Memo s.history) (keep : Remains seed w pool full s) :
    first (play (policy seed w) prog s.history s.pos pool) =
      let z := eval full (policy seed w) prog s
      (z.1,z.2.history) := by
  induction prog generalizing s pool with
  | done => rfl
  | bits b k ih =>
    rw [play,first_bind,eval]
    have eq := keep (.toss s.pos b) le_rfl
    unfold peek at eq
    rw [eq]
    refine ih _ ⟨s.history,s.pos+1⟩ _ memo ?_
    intro j free
    have ne : j ≠ .toss s.pos b := by
      rintro rfl
      exact Nat.not_succ_le_self _ free
    rw [otherCell _ ne]
    apply keep
    cases j with
    | hash => exact free
    | toss => exact Nat.le_of_succ_le free
  | ask c k ih =>
    cases e : prior blind s.history c with
    | some y =>
      simp only [play,e,eval,realReply,Option.getD_some]
      exact ih y _ pool (memo_cons memo c y (by simp [e])) (afterAsk keep c y).1
    | none =>
      simp only [play,e,eval,realReply,Option.getD_none,first_bind]
      have eq := keep (.hash c.alg ((policy seed w).address s.history c)) (memo_fresh memo _ _ c e)
      unfold read peek at *
      rw [eq]
      exact ih _ _ _ (memo_cons memo c _ (by simp [e])) (afterAsk keep c _).2

attribute [local irreducible] session

/-- The reserve can now be read as a single immutable table throughout
the actual byte session. This equality holds even after an exception. -/
theorem readSession (mode : Mode) (a : Bytes → Strategy s q) (w : Naming) (x : Sample) :
    outcome mode a w x =
      let z := eval x.pool (policy x.seed w) (session mode a x.master x.prf x.seed) ⟨[],0⟩
      (z.1,z.2.history) :=
  readOnly x.seed w x.pool (session mode a x.master x.prf x.seed) ⟨[],0⟩ x.pool (by simp [Memo]) (fun _ _ => rfl)

end
end Zpq.Game.Selection.Reserve
end
