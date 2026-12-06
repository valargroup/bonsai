module

public import Zpq.SelectedBytes
public import Zpq.CoinLayout

@[expose] public section
namespace Zpq.Game.Selection
open ByteTrace Finset
noncomputable section

/-- Only raw inner calls before the first signature and the randomizers
in returned signatures matter. No rejected trial belongs to the second set. -/
structure Evidence where
  prior : Finset (Bytes × Name) := ∅
  returned : Finset (Bytes × Name) := ∅

def replay (e : Evidence) : ℚ := if Disjoint e.prior e.returned then 0 else 1

def prefixOf (m sig : Bytes) : Option (Bytes × Name) :=
  (decode (sig.take 20)).map (m,·)

def prefixes (log : Transcript) := (log.filterMap fun z => prefixOf z.1 z.2).toFinset

/-- Read the exact public logs from the blinded byte experiment. Verifier
calls carry the final signing log but can never become prequeries. -/
def evidence : History → Evidence
  | [] => {}
  | (c,_)::h =>
    let e := evidence h
    match c.origin with
    | .derive | .internal => e
    | .verifier _ log => {e with returned := prefixes log}
    | .adversary pk log =>
      let out := {e with returned := prefixes log}
      match readInner pk c.alg c.input with
      | none => out
      | some (m,r) =>
        if log.any (fun z => z.1 == m) then out
        else {out with prior := insert (m,r) e.prior}

def projection (target : Bytes → Option Name) (w : World Bytes Name)
    {seen : Bytes → Finset Name} {closed : Finset Bytes} {q : ℕ}
    (p : Search Bytes Name seen closed q) : Evidence := match p with
  | .stop => {}
  | .skip k => projection target w k
  | .release m k =>
    let e := projection target w (k (w m))
    match target m with
    | none => e
    | some x => {e with returned := insert (m,(w m).symm x) e.returned}
  | .test m r _ _ k =>
    let e := projection target w (k (w m r))
    {e with prior := insert (m,r) e.prior}

attribute [local irreducible] sign

theorem returned_prefix (mode : Mode) (t : Tape) (m sig : Bytes) (π : Equiv.Perm Name)
    (signed : sign mode (t.hashes m) t.secret t.prf t.pk m = (some sig : Option Bytes)) :
    prefixOf m (render π sig) = (winner mode t m).map (fun x => (m,π.symm x)) := by
  unfold prefixOf winner
  rw [signed]
  cases h : decode (sig.take 20) with
  | none => simp [render,h]
  | some r =>
    have a := List.take_left (l₁ := encode (π.symm r)) (l₂ := sig.drop 20)
    rw [encode_length] at a
    simp [render,h,a]

variable {seen : Bytes → Finset Name} {closed : Finset Bytes} {q : ℕ}

private theorem returnedRow (target : Bytes → Option Name) (w : World Bytes Name)
    (p : Search Bytes Name seen closed q) (m : Bytes) (r : Name)
    (h : (m,r) ∈ (projection target w p).returned) : target m = some (w m r) := by
  induction p with
  | stop => simp [projection] at h
  | skip k ih => exact ih h
  | test j a _ _ k ih => exact ih _ h
  | release j k ih =>
    rw [projection] at h
    cases e : target j with
    | none => rw [e] at h; exact ih _ h
    | some x =>
      rw [e] at h
      rcases mem_insert.mp h with eq | hx
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
        simp [e]
      · exact ih _ hx

private theorem charged (target : Bytes → Option Name) (w : World Bytes Name)
    (p : Search Bytes Name seen closed q) :
    0 ≤ score target w p ∧
    (∀ z ∈ (projection target w p).prior, target z.1 = some (w z.1 z.2) → score target w p = 1) := by
  induction p with
  | stop => simp [score,projection]
  | skip k ih => exact ih
  | release m k ih =>
    rw [projection,score]
    cases target m <;> exact ih (w m)
  | test m r _ _ k ih =>
    rw [projection,score]
    split
    · exact ⟨by norm_num,fun _ _ _ => rfl⟩
    · next ne =>
      refine ⟨(ih (w m r)).1, ?_⟩
      intro z hz hit
      rcases mem_insert.mp hz with rfl | old
      · exact (ne hit).elim
      · exact (ih _).2 z old hit

theorem replay_le (target : Bytes → Option Name) (w : World Bytes Name)
    (p : Search Bytes Name seen closed q) :
    replay (projection target w p) ≤ score target w p := by
  have h := charged target w p
  unfold replay
  split
  · exact h.1
  · next nd =>
    obtain ⟨⟨m,r⟩,hp,hr⟩ := not_disjoint_iff.mp nd
    exact (h.2 _ hp (returnedRow target w p m r hr)).ge

attribute [local irreducible] traces game probability

/-- Each layout runs the exact blinded experiment. The eager assignments
used by the signer are fixed before the public names are chosen. -/
structure Coupling (mode : Mode) (a : Bytes → Strategy s q) where
  size : ℕ
  positive : 0 < size
  tape : Fin size → Tape
  layout : World Bytes Name → Layout (traces mode a blind) size

namespace Coupling
variable {mode : Mode} {a : Bytes → Strategy s q} (c : Coupling mode a)

def plan (i : Fin c.size) := search mode a (c.tape i)

def domain := univ.biUnion fun i => messages (c.plan i)

def names : Finset (World Bytes Name) := worlds c.domain

def simulated (w : World Bytes Name) (i : Fin c.size) :=
  projection (winner mode (c.tape i)) w (c.plan i)

def average (f : World Bytes Name → Fin c.size → ℚ) : ℚ :=
  (∑ w ∈ c.names, ∑ i, f w i) / c.size / c.names.card

theorem exactLaw (f : Bool × History → ℚ) :
    expect (traces mode a blind) f = c.average (fun w i => f ((c.layout w).run i)) := by
  have pos : 0 < c.names.card := worlds_pos _
  unfold average
  rw [Finset.sum_div]
  simp_rw [← Layout.uniform _ c.positive f]
  simp [mul_div_cancel_left₀ _ (by positivity : (c.names.card:ℚ) ≠ 0)]

theorem selectionBound :
    c.average (fun w i => replay (c.simulated w i)) ≤ (q:ℚ) / 2^160 := by
  unfold average
  rw [sum_comm,div_right_comm,Finset.sum_div]
  have row (i : Fin c.size) :
      (∑ w ∈ c.names, replay (c.simulated w i)) / c.names.card ≤ (q:ℚ) / 2^160 := by
    have cover : messages (c.plan i) ⊆ c.domain :=
      fun _ h => mem_biUnion.mpr ⟨i, mem_univ _, h⟩
    refine le_trans ?_ (selectedBound mode a (c.tape i) cover)
    exact div_le_div_of_nonneg_right (sum_le_sum fun _ _ => replay_le _ _ _) (by positivity)
  have pos := c.positive
  exact (div_le_div_of_nonneg_right (sum_le_sum (fun i _ => row i)) (by positivity)).trans_eq
    (by simp [mul_div_cancel_left₀ _ (by positivity : (c.size:ℚ) ≠ 0)])

private theorem mono {f g : World Bytes Name → Fin c.size → ℚ}
    (h : ∀ w ∈ c.names, ∀ i, f w i ≤ g w i) : c.average f ≤ c.average g :=
  div_le_div_of_nonneg_right (div_le_div_of_nonneg_right
    (sum_le_sum fun w hw => sum_le_sum fun i _ => h w hw i) (by positivity)) (by positivity)

/-- An inner row can be looked up repeatedly. Only distinct complete
first-stage inputs that received the same 64-byte answer conflict. -/
def InnerCollision (pk : Bytes) (h : History) : Prop :=
  ∃ o o' m m' r r' y,
    (⟨o,.blake2b,innerInput (encode r) pk m⟩,y) ∈ h ∧
    (⟨o',.blake2b,innerInput (encode r') pk m'⟩,y) ∈ h ∧
    (r,m) ≠ (r',m')

/-- The raw outer query can precede the inner row, or come after an
internal lookup while its 512-bit answer is still private. A previous
public query for the matching inner input makes this an ordinary replay. -/
def OuterGuess (pk : Bytes) (h : History) : Prop :=
  ∃ o m r y log before,
    (⟨o,.blake2b,innerInput (encode r) pk m⟩,y) ∈ h ∧
    Occurs h before ⟨.adversary pk log,.blake2b,outerInput (encode r) pk y⟩ ∧
    ¬ ∃ old b, Occurs before b ⟨.adversary pk old,.blake2b,innerInput (encode r) pk m⟩

def PublicKey (pk : Bytes) (h : History) : Prop :=
  ∃ b log alg x, Occurs h b ⟨.adversary pk log,alg,x⟩ ∨ Occurs h b ⟨.verifier pk log,alg,x⟩

open scoped Classical in
def clean (h : History) : Bool :=
  decide (∀ pk, PublicKey pk h → ¬ InnerCollision pk h ∧ ¬ OuterGuess pk h)

theorem outer_injective {pk x y : Bytes} {r s : Name}
    (eq : outerInput (encode r) pk x = outerInput (encode s) pk y) :
    r = s ∧ x = y := by
  unfold outerInput at eq
  have e := List.append_cancel_right eq
  obtain ⟨u,v⟩ := List.append_inj e (by simp)
  exact ⟨encode_inj (List.append_cancel_left (List.append_cancel_right u)),v⟩

/-- All encounters with a bound outer input resolve to the same private
row. In particular the row of a rejected candidate can be reused. -/
theorem uniqueBinding {pk : Bytes} {h : History} (key : PublicKey pk h)
    (ok : clean h = true) {o o' : Origin} {m m' x y : Bytes} {r r' : Name}
    (left : (⟨o,.blake2b,innerInput (encode r) pk m⟩,x) ∈ h)
    (right : (⟨o',.blake2b,innerInput (encode r') pk m'⟩,y) ∈ h)
    (eq : outerInput (encode r) pk x = outerInput (encode r') pk y) :
    r = r' ∧ m = m' := by
  classical
  unfold clean at ok
  obtain ⟨rfl,rfl⟩ := outer_injective eq
  by_contra ne
  exact ((of_decide_eq_true ok) pk key).1 ⟨o,o',m,m',r,r,x,left,right,by simpa using ne⟩

/-- A raw outer call that names a used inner row has already disclosed
that row's private name, regardless of when the signer first used it. -/
theorem bindingKnown {pk : Bytes} {h before : History} (ok : clean h = true)
    {o : Origin} {m y : Bytes} {r : Name} {log : Transcript}
    (row : (⟨o,.blake2b,innerInput (encode r) pk m⟩,y) ∈ h)
    (call : Occurs h before ⟨.adversary pk log,.blake2b,outerInput (encode r) pk y⟩) :
    ∃ old b, Occurs before b ⟨.adversary pk old,.blake2b,innerInput (encode r) pk m⟩ := by
  have key : PublicKey pk h := ⟨before,log,_,_,Or.inl call⟩
  classical
  unfold clean at ok
  by_contra missing
  exact ((of_decide_eq_true ok) pk key).2 ⟨o,m,r,y,log,before,row,call,missing⟩

def cleanWin (z : Bool × History) : ℚ :=
  if z.1 && clean z.2 then replay (evidence z.2) else 0

def residual (z : Bool × History) : ℚ :=
  if z.1 && clean z.2 then 1 - replay (evidence z.2) else 0

def exceptionCost (z : Bool × History) : ℚ :=
  if clean z.2 then 0 else 1

/-- Pointwise agreement on the public sets whenever the verifier accepted
and no wide-digest exception occurred. This includes wins without replay. -/
def Agrees : Prop :=
  ∀ w ∈ c.names, ∀ i, let z := (c.layout w).run i
    z.1 = true → clean z.2 = true → evidence z.2 = c.simulated w i

theorem replayBound (h : c.Agrees) :
    expect (traces mode a blind) cleanWin ≤ (q:ℚ) / 2^160 := by
  rw [c.exactLaw]
  refine le_trans (c.mono ?_) c.selectionBound
  intro w hw i
  unfold cleanWin
  split
  · next yes =>
    obtain ⟨ok,good⟩ := Bool.and_eq_true_iff.mp yes
    exact (congrArg replay (h w hw i ok good)).le
  · unfold replay; split <;> norm_num

theorem removeReplay (h : c.Agrees) :
    probability (game mode a blind) ≤ expect (traces mode a blind) residual +
      (q:ℚ) / 2^160 + expect (traces mode a blind) exceptionCost := by
  rw [game, observed]
  refine le_trans ?_ (add_le_add (add_le_add (le_refl _) (c.replayBound h)) (le_refl _))
  rw [← expect_add, ← expect_add]
  apply expect_mono
  rintro ⟨b,hist⟩
  cases b <;> cases e : clean hist <;> simp [cleanWin,residual,exceptionCost,e]

end Coupling
end
end Zpq.Game.Selection
end
