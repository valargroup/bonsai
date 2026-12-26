import BonsaiProof.Compression.LiteFuture

/-!
# Identify the message and search result of a previously paid digest
-/

open OracleSpec OracleComp ENNReal

namespace BonsaiProof.Compression.Lite.Candidate

open BonsaiSpec.Scheme BonsaiSpec.Lite BonsaiSpec.Security.Compression
  BonsaiSpec.Security.Notions BonsaiSpec.Concrete.Blake2
  BonsaiSpec.Security.Lite OwnedKey ROM Predecessor
open SchemeGame (Adv)

variable {α β : Type} {k : profile.Key} {s t : State} {m : Bytes}

structure Status (k : profile.Key) (s : State) : Prop where
  valid : Valid s.1
  safe : OwnedKey.Good 18 s.1
  ready : Ready k s

def Recorded (k : profile.Key) (z : View α) :=
  ∀ row ∈ z.1.2, ∀ e, row.2 = some e → ∃ m, frame row = some m ∧ replay k m z.2 e

theorem step {i : Adv.Domain} (hs : Status k s) (hl : ¬ isLongSignQuery i = true)
    {y : View (Adv.Range i)} (hy : y ∈ support (run (ask k i) s)) :
    Status k y.2 ∧ Recorded k y ∧ (y.1.2 ≠ [] → NoNew s y.2) := by
  have hv := (along hs.valid hy).valid
  rcases i with (i|x)|⟨ctx,M⟩
  · rw [ordinary,map,support_map] at hy
    obtain ⟨z,hz,rfl⟩ := hy
    change z ∈ support (run (liftM (liftM (oSpec.query (.inl i)) : OracleComp oSpec _)) s) at hz
    rw [run_lift,support_map] at hz
    obtain ⟨w,hw,rfl⟩ := hz
    rw [simulateQ_spec_query, ownedRomImpl_run_inl,support_map] at hw
    obtain ⟨_,_,rfl⟩ := hw
    exact ⟨hs,by simp [Recorded],by simp⟩
  · rw [ordinary,map,support_map] at hy
    obtain ⟨z,hz,rfl⟩ := hy
    exact ⟨⟨hv,(Prf.paidOnly.direct x s hs.safe z hz).1,
      Quiet.ready (z := z) (fun _ _ _ => avoids _ _) hs.valid hs.ready hz⟩,by simp [Recorded],by simp⟩
  · rw [signing,map,support_map] at hy
    obtain ⟨z,hz,rfl⟩ := hy
    have hm : ∀ m, messageWithContext ctx M = some m → m.size < 2 ^ 64 := by
      intro m e
      simp [isLongSignQuery, e, signLengthBound] at hl
      exact Nat.lt_of_not_ge (of_decide_eq_false hl)
    have hc : (paid 18).B 0 (sign k ctx M) := by
      simpa using (Prf.sign_cost profile k ctx M hm).2
    have h := progress hs.valid hs.ready hz
    refine ⟨⟨hv,(hc s hs.safe z hz).1,h.1⟩,?_,fun _ => no_new (z := z) hc hs.safe hz⟩
    intro row hr
    cases List.mem_singleton.mp hr
    exact h.2

theorem recorded {a : OracleComp Adv α} (hs : Status k s)
    (hl : IsQueryBoundP a (isLongSignQuery · = true) 0)
    {z : View α} (hz : z ∈ support (run (talk k a) s)) : Recorded k z := by
  induction a using OracleComp.inductionOn generalizing s z with
  | pure v =>
    simp only [talk,simulateQ_pure,WriterT.run_pure',ret,support_pure,Set.mem_singleton_iff] at hz
    simp [hz,Recorded]
  | query_bind i f ih =>
    rw [isQueryBoundP_query_bind_iff] at hl
    rw [speak,mem_support_bind_iff] at hz
    obtain ⟨y,hy,hz⟩ := hz
    rw [support_map] at hz
    obtain ⟨w,hw,rfl⟩ := hz
    have h := step hs (fun e => (Nat.lt_irrefl 0) (hl.1.resolve_left (not_not.mpr e))) hy
    intro row hr e he
    rcases List.mem_append.mp hr with hr|hr
    · obtain ⟨m,hm,hr⟩ := h.2.1 row hr e he
      exact ⟨m,hm,hr.mono (above (z := w) h.1.valid hw)⟩
    exact ih _ h.1 (by simpa using hl.2 y.1.1) hw row hr e he

def Use (k : profile.Key) (x : CQ) (l : Prf.Log) :=
  ∃ row ∈ l, ∃ e, row.2 = some e ∧ cell k e.R e.I = x

def Hit (k : profile.Key) (x : CQ) (z : View α) :=
  Use k x z.1.2 ∧ Small z.2 ∧ ¬ Bad z.2.1

theorem ticket {x : CQ} (hs : Status k s) (hx : (false,x) ∈ s.1.log)
    {a : OracleComp Adv α} (hl : IsQueryBoundP a (isLongSignQuery · = true) 0)
    {z : View α} (hz : z ∈ support (run (talk k a) s)) (h : Hit k x z) :
    ∃ m e, cell k e.R e.I = x ∧ Stored k m s e ∧ replay k m z.2 e ∧ Picked k m e.R z := by
  obtain ⟨⟨row,hr,e,he,rfl⟩,hb,hc⟩ := h
  obtain ⟨m,hm,hrp⟩ := recorded hs hl hz row hr e he
  have hg := along hs.valid hz
  obtain ⟨hi,ha,u,hu,hd⟩ := hrp.1
  have hs' := hg.prior hc hx hi
  obtain ⟨v,hv⟩ := Option.isSome_iff_exists.mp (hs.valid.logged _ hx)
  have heq := Option.some.inj ((hg.cache hv).symm.trans hu)
  subst v
  exact ⟨m,e,rfl,⟨hs',ha,u,hv,hd⟩,hrp,hb,⟨row,hr,hm⟩,e,hrp,rfl⟩

end BonsaiProof.Compression.Lite.Candidate
