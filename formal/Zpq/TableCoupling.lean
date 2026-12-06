module

public import Zpq.ByteTrace

@[expose] public section
namespace Zpq.Game.ByteTrace

abbrev History := List (Call × Bytes)
abbrev Route := History → Call → Bytes

def physical : Route := fun _ c => c.input

def lookup (t : Tables) (alg : Algorithm) (key : Bytes) :=
  (t.entries alg).lookup key

/-- Rebuild each projection using only first assignments. In particular,
replaying a cached lookup adds no new row to that projection. -/
def table (r : Route) : History → Tables
  | [] => {}
  | (c,y)::h =>
    let t := table r h
    let key := r h c
    match lookup t c.alg key with
    | none => t.insert c.alg key y
    | some _ => t

def prior (r : Route) (h : History) (c : Call) := lookup (table r h) c.alg (r h c)

def reply (r : Route) (h : History) (c : Call) : Coins Bytes :=
  match prior r h c with
  | some y => .result y
  | none => sampleBytes c.alg.width

def run (r : Route) (p : Program α) (h : History) : Coins (α × History) :=
  match p with
  | .done x => .result (x,h)
  | .bits n k => .draw n fun i => run r (k i) h
  | .ask c k => (reply r h c).bind fun y => run r (k y) ((c,y)::h)

/-- Compare both complete cached answers before the call. A mismatch includes
a prequery in either direction. The simulator never branches on this flag. -/
def conflict (r t : Route) : History → Bool
  | [] => false
  | (c,_)::h => prior r h c != prior t h c || conflict r t h

theorem real_run (p : Program α) (h : History) (f : α → Tables → Coins β) :
    ((p.real.run (table physical h)).bind fun z => f z.1 z.2) =
      (run physical p h).bind fun z => f z.1 (table physical z.2) := by
  induction p generalizing h with
  | done => rfl
  | bits n k ih =>
    simp only [Program.real, StateT.run, run, Coins.bind]
    exact congrArg (Coins.draw n) (funext fun i => ih i h)
  | ask c k ih =>
    simp only [Program.real, StateT.run, StateT.bind, Bind.bind, query, run, reply, coins_assoc]
    cases hx : prior physical h c with
    | some y =>
      simp only [prior, lookup, physical] at hx
      simp only [hx, Coins.bind]
      simpa only [StateT.run, table, physical, lookup, hx] using ih y ((c,y)::h)
    | none =>
      simp only [prior, lookup, physical] at hx
      simp only [hx,coins_assoc,Coins.bind]
      congr 1
      funext y
      simpa only [StateT.run, table, physical, lookup, hx] using ih y ((c,y)::h)

def score (z : Bool × History) : ℚ := if z.1 then 1 else 0
def penalty (r t : Route) (z : Bool × History) : ℚ := if conflict r t z.2 then 1 else 0

private theorem persists (r t : Route) (p : Program Bool) (h : History)
    (hit : conflict r t h = true) :
    1 ≤ expect (run t p h) (fun z => score z + penalty r t z) := by
  induction p generalizing h with
  | done b => simp [run, expect, score, penalty, hit]; split <;> norm_num
  | bits n k ih =>
    rw [← expect_const (run t (.bits n k) h) 1, run, expect, expect]
    exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ =>
      (expect_const _ _).le.trans (ih i h hit)) (by positivity)
  | ask c k ih =>
    rw [run, expect_bind, ← expect_const (reply t h c) 1]
    exact expect_mono _ fun y => ih y _ (by simp [conflict, hit])

/-- The loss is evaluated entirely on the second run, including the suffix
after a conflicting lookup. There is no conditioning on previous misses. -/
theorem switch (r t : Route) (p : Program Bool) (h : History) :
    expect (run r p h) score ≤ expect (run t p h) (fun z => score z + penalty r t z) := by
  induction p generalizing h with
  | done b =>
    simp only [run, expect]
    exact le_add_of_nonneg_right (by unfold penalty; split <;> norm_num)
  | bits n k ih =>
    rw [run,run,expect,expect]
    exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ => ih i h) (by positivity)
  | ask c k ih =>
    by_cases same : prior r h c = prior t h c
    · have eq : reply r h c = reply t h c := by simp [reply,same]
      rw [run,run,expect_bind,expect_bind,eq]
      exact expect_mono _ fun y => ih y _
    refine le_trans (b := (1:ℚ)) ?_ ?_
    · rw [← expect_const (run r (.ask c k) h) 1]
      exact expect_mono _ fun z => by unfold score; split <;> norm_num
    · rw [run,expect_bind,← expect_const (reply t h c) 1]
      exact expect_mono _ fun y => persists r t _ _ (by simp [conflict,same])


def observe (mode : Mode) (a : Bytes → Strategy s q) (r : Route)
    (out : Bool × History → Bool) : Coins Bool :=
  seeded fun k l seed =>
    (run r (session mode a k l seed) []).bind fun z => .result (out z)

def game (mode : Mode) (a : Bytes → Strategy s q) (r : Route) :=
  observe mode a r Prod.fst

def loss (mode : Mode) (a : Bytes → Strategy s q) (r t : Route) :=
  observe mode a t fun z => conflict r t z.2

theorem original (mode : Mode) (a : Bytes → Strategy s q) :
    experiment mode a = game mode a physical := by
  rw [real_session]
  unfold game observe
  apply congrArg seeded
  funext k l seed
  exact real_run (session mode a k l seed) [] (fun b _ => .result b)

private theorem coins_le (c : Coins α) (f g d : α → Coins Bool)
    (h : ∀ x, probability (f x) ≤ probability (g x) + probability (d x)) :
    probability (c.bind f) ≤ probability (c.bind g) + probability (c.bind d) := by
  simp only [probability,expect_bind,← expect_add]
  exact expect_mono _ h

theorem compareGames (mode : Mode) (a : Bytes → Strategy s q) (r t : Route) :
    probability (game mode a r) ≤ probability (game mode a t) +
      probability (loss mode a r t) := by
  unfold game loss observe seeded
  apply coins_le
  intro k
  apply coins_le
  intro l
  apply coins_le
  intro seed
  simp only [probability,expect_bind,← expect_add]
  exact switch r t (session mode a k l seed) []

end Zpq.Game.ByteTrace
end
