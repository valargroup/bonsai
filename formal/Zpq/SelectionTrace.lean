module

public import Zpq.SelectedBytes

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

end
end Zpq.Game.Selection
end
