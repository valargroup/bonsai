import BonsaiProof.Compression.LitePayment

/-!
# Charge the first payment in an adaptive conversation
-/

open OracleSpec OracleComp ENNReal

namespace BonsaiProof.Compression.Lite.Candidate

open BonsaiSpec.Scheme BonsaiSpec.Lite BonsaiSpec.Security.Compression
  BonsaiSpec.Security.Notions BonsaiSpec.Concrete.Blake2
  BonsaiSpec.Security.Lite OwnedKey ROM Predecessor
open SchemeGame (Adv)

variable {α β : Type} {k : profile.Key} {s t : State} {m : Bytes}

def Danger (k : profile.Key) (s : State) (z : View α) :=
  ∃ x, s.1.cache x = none ∧ (false,x) ∈ z.2.1.log ∧ Hit k x z

def Fresh (k : profile.Key) (s : State) (w : View β × View α) :=
  ∃ x, s.1.cache x = none ∧ (false,x) ∈ w.1.2.1.log ∧ Hit k x w.2

variable {i : Adv.Domain} (f : Adv.Range i → OracleComp Adv α)

noncomputable def joint (k : profile.Key) (s : State) :=
  run (ask k i) s >>= fun y => Prod.mk y <$> run (talk k (f y.1.1)) y.2

theorem absent {x : CQ} (hs : Valid s.1) (hx : s.1.cache x = none) :
    (false,x) ∉ s.1.log := by
  intro h
  have he : (s.1.cache x).isSome = true := hs.logged _ h
  simp [hx] at he

theorem joint_le (hs : Status k s) (hi : ¬ isLongSignQuery i = true) :
    Pr{let z ← run (talk k (Adv.query i >>= f)) s}[Danger k s z] ≤
      Pr{let w ← joint f k s}[Fresh k s w] +
      Pr{let w ← joint f k s}[Danger k w.1.2 w.2] := by
  refine le_trans ?_ (prEvent_or_le _ _ _)
  rw [speak,joint,prEvent_bind_eq_tsum,prEvent_bind_eq_tsum]
  refine tsum_le_tsum fun y => ?_
  by_cases hy : y ∈ support (run (ask k i) s)
  · have h := step hs hi hy
    refine mul_le_mul_right ?_ _
    rw [prEvent_map,prEvent_map]
    refine prEvent_mono_of_support _ _ _ fun z hz he => ?_
    obtain ⟨x,hx,ho,⟨row,hr,e,he,he'⟩,hb,hc⟩ := he
    have hg := along h.1.valid hz
    by_cases he : y.2.1.cache x = none
    · right
      refine ⟨x,he,ho,⟨row,?_,e,‹row.2 = some e›,he'⟩,hb,hc⟩
      refine (List.mem_append.mp hr).resolve_left fun hr => ?_
      obtain ⟨_,_,hrep⟩ := h.2.1 _ hr _ ‹row.2 = some e›
      obtain ⟨_,hu,_⟩ := hrep.1.2.2
      subst x; rw [he] at hu
      contradiction
    · have ho' := hg.old false x ho he
      have hem : y.1.2 = [] := by
        by_contra hn
        exact absent hs.valid hx (h.2.2 hn x ho')
      left
      exact ⟨x,hx,ho',⟨row,by simpa [append,hem] using hr,e,‹row.2 = some e›,he'⟩,hb,hc⟩
  · rw [prEvent_eq_zero_of_forall_mem_support _ (· = y) (by rintro _ hz rfl; contradiction)]
    simp

theorem current (hs : Status k s) (hi : ¬ isLongSignQuery i = true)
    (hl : ∀ r, IsQueryBoundP (f r) (isLongSignQuery · = true) 0) :
    Pr{let w ← joint f k s}[Fresh k s w] ≤
      if isCompQuery i = true then 2 * (1 / 2 ^ 144) else 0 := by
  rcases i with (i|x)|⟨ctx,M⟩
  · refine (prEvent_eq_zero_of_forall_mem_support _ _ ?_).le.trans zero_le
    rintro w hw ⟨x,hx,ho,-⟩
    rw [joint,mem_support_bind_iff] at hw
    obtain ⟨y,hy,hw⟩ := hw
    rw [support_map] at hw
    obtain ⟨_,_,rfl⟩ := hw
    rw [ordinary,map,run_lift] at hy
    simp only [tagImpl,simulateQ_spec_query,Functor.map_map,support_map] at hy
    obtain ⟨w,hw,rfl⟩ := hy
    rw [ownedRomImpl_run_inl,support_map] at hw
    obtain ⟨_,_,rfl⟩ := hw
    exact absent hs.valid hx ho
  · rw [joint,ordinary,map,run_lift]
    simp only [tagImpl,simulateQ_spec_query,isCompQuery,↓reduceIte]
    cases hx : s.1.cache x with
    | some v =>
      rw [ownedRomImpl_run_of_some false hx,map_pure,map_pure,pure_bind,prEvent_map]
      exact (prEvent_eq_zero_of_forall_mem_support _ _ fun _ _ ⟨_,ha,hb,_⟩ =>
        absent hs.valid ha hb).le.trans zero_le
    | none =>
      rw [ownedRomImpl_run_of_none false hx,bind_map_left,bind_map_left,bind_map_left]
      refine le_trans ?_ (pay f hs hx hl)
      rw [prEvent_bind_eq_tsum,prEvent_bind_eq_tsum]
      refine tsum_le_tsum fun u => mul_le_mul_right ?_ _
      rw [prEvent_map]
      refine prEvent_mono _ _ _ fun z h => ?_
      obtain ⟨a,ha,ho,h⟩ := h
      rcases List.mem_cons.mp ho with ho | ho
      · cases ho
        exact h
      exact (absent hs.valid ha ho).elim
  · refine (prEvent_eq_zero_of_forall_mem_support _ _ ?_).le.trans zero_le
    rintro w hw ⟨x,hx,ho,-⟩
    rw [joint,mem_support_bind_iff] at hw
    obtain ⟨y,hy,hw⟩ := hw
    rw [support_map] at hw
    obtain ⟨_,_,rfl⟩ := hw
    refine absent hs.valid hx ((step hs hi hy).2.2 ?_ x ho)
    rw [signing,map,support_map] at hy
    obtain ⟨_,_,rfl⟩ := hy
    simp


theorem adaptive (a : OracleComp Adv α) {q : ℕ} (hs : Status k s)
    (hq : IsQueryBoundP a (isCompQuery · = true) q)
    (hl : IsQueryBoundP a (isLongSignQuery · = true) 0) :
    Pr{let z ← run (talk k a) s}[Danger k s z] ≤ q * (2 * (1 / 2 ^ 144)) := by
  induction a using OracleComp.inductionOn generalizing s q with
  | pure v =>
    rw [talk,simulateQ_pure,WriterT.run_pure',ret]
    refine (prEvent_eq_zero_of_forall_mem_support _ _ ?_).le.trans zero_le
    simp [Danger,Hit,Use]
  | query_bind i f ih =>
    rw [isQueryBoundP_query_bind_iff] at hq hl
    have hi : ¬ isLongSignQuery i = true :=
      fun e => (Nat.lt_irrefl 0) (hl.1.resolve_left (not_not.mpr e))
    have hl' (r) : IsQueryBoundP (f r) (isLongSignQuery · = true) 0 := by simpa using hl.2 r
    refine (joint_le f hs hi).trans ?_
    let b := if isCompQuery i = true then q-1 else q
    refine le_trans (add_le_add (current f hs hi hl') (show
      Pr{let w ← joint f k s}[Danger k w.1.2 w.2] ≤ b * (2 * (1 / 2 ^ 144)) from ?_)) ?_
    · rw [joint,prEvent_bind_eq_tsum]
      refine tsum_prEvent_mul_le_of_forall_mem_support _ fun y hy => ?_
      rw [prEvent_map]
      exact ih y.1.1 (step hs hi hy).1 (by simpa [b] using hq.2 y.1.1) (hl' _)
    · dsimp [b]
      split
      · rename_i e
        have he := hq.1.resolve_left (not_not.mpr e)
        nth_rw 2 [show q = 1 + (q-1) by omega]
        rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul]
      · simp

end BonsaiProof.Compression.Lite.Candidate
