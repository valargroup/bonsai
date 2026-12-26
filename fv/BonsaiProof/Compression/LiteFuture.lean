import BonsaiProof.Compression.LiteProgress
import BonsaiProof.Compression.ExhaustBound

/-!
# Bound the first search for a fixed message in an adaptive conversation
-/

open OracleSpec OracleComp ENNReal

namespace BonsaiProof.Compression.Lite.Candidate

open BonsaiSpec.Scheme BonsaiSpec.Lite BonsaiSpec.Security.Compression
  BonsaiSpec.Security.Notions BonsaiSpec.Concrete.Blake2
  BonsaiSpec.Security.Lite OwnedKey ROM Predecessor
open SchemeGame (Adv)

variable {α β : Type} {k : profile.Key} {s t : State} {m : Bytes}

abbrev View (α : Type) := (α × Prf.Log) × State
abbrev ask (k : profile.Key) (i : Adv.Domain) := (Prf.handler k i).run
abbrev talk (k : profile.Key) (a : OracleComp Adv α) := (simulateQ (Prf.handler k) a).run
def append (l : Prf.Log) (z : View α) : View α := ((z.1.1, l ++ z.1.2), z.2)

theorem speak (i : Adv.Domain) (f : Adv.Range i → OracleComp Adv α) :
    run (talk k (Adv.query i >>= f)) s =
      run (ask k i) s >>= fun y => append y.1.2 <$> run (talk k (f y.1.1)) y.2 := by
  rw [talk,simulateQ_bind,simulateQ_spec_query,WriterT.run_bind',seq]
  exact bind_congr fun y => map _ _ _

theorem signing (ctx M : Bytes) :
    ask k (.inr (ctx,M)) = (fun z => (z.1,[(⟨(ctx,M),z.1⟩,z.2)])) <$> sign k ctx M := by
  rw [ask, Prf.handler, QueryImpl.add_apply_inr,WriterT.run_mk,bind_pure_comp]

theorem ordinary (i : gameSpec.Domain) :
    ask k (.inl i) = (fun r => (r,([] : Prf.Log))) <$>
      (liftM (tagImpl compSpec false i) : OracleComp Spec _) := rfl

def request : Adv.Domain → Option Bytes
  | .inr (ctx,M) => messageWithContext ctx M
  | _ => none

def frame (r : Receipt.Row profile) := messageWithContext r.1.1.1 r.1.1.2

theorem untouched {i : Adv.Domain} (hi : request i ≠ some m) (h : New k m s 0)
    {y : View (Adv.Range i)} (hy : y ∈ support (run (ask k i) s)) :
    New k m y.2 0 ∧ ∀ r ∈ y.1.2, frame r ≠ some m := by
  have ha (d : UInt32) : AllQueriesSatisfy (ask k i) (Avoid (input k.S m d)) := by
    rcases i with i|⟨ctx,M⟩
    · rw [ordinary,map_eq_bind_pure_comp]
      exact allQueriesSatisfy_bind (avoids _ _) fun _ => allQueriesSatisfy_pure _ _
    rw [signing,map_eq_bind_pure_comp]
    refine allQueriesSatisfy_bind ?_ fun _ => allQueriesSatisfy_pure _ _
    unfold sign Receipt.sign
    split
    · rename_i m' hm'
      refine allQueriesSatisfy_bind (other_message k m' (m' := m)
        (fun e => hi (e.symm ▸ hm')) d) fun v => ?_
      cases v
      · exact allQueriesSatisfy_pure _ _
      · exact allQueriesSatisfy_bind (quiet_after (k := k) _ _ k.S m d) fun _ =>
          allQueriesSatisfy_pure _ _
    · exact allQueriesSatisfy_pure _ _
  constructor
  · intro d hd
    rw [unchanged s _ (ha d) hy]
    exact h d hd
  · rcases i with i | ⟨ctx,M⟩
    · rw [ordinary,map,support_map] at hy
      obtain ⟨_,_,rfl⟩ := hy
      simp
    rw [signing,map,support_map] at hy
    obtain ⟨_,_,rfl⟩ := hy
    intro r hr
    cases List.mem_singleton.mp hr
    exact hi

def Picked (k : profile.Key) (m : Bytes) (r : Node18) (z : View α) :=
  Small z.2 ∧ (∃ row ∈ z.1.2, frame row = some m) ∧ ∃ e, replay k m z.2 e ∧ e.R = r

theorem same {a : OracleComp Spec α} {v w : α} (hv : Frozen a s v) (hw : Frozen a s w) :
    v = w := by
  have e := (hv s ⟨le_rfl,le_rfl⟩).symm.trans (hw s ⟨le_rfl,le_rfl⟩)
  have h : (v,s) ∈ support (pure (w,s) : ProbComp _) := e ▸ by simp
  exact congrArg Prod.fst (Set.mem_singleton_iff.mp (by rwa [support_pure] at h : (v,s) ∈ {(w,s)}))

theorem during (a : OracleComp Spec α) (f : α → OracleComp Spec β) (P : β × State → Prop)
    (E : α × State → Prop)
    (h : ∀ y ∈ support (run a s), ∀ z ∈ support (run (f y.1) y.2), P z → E y) :
    Pr{let z ← run (a >>= f) s}[P z] ≤ Pr{let y ← run a s}[E y] := by
  rw [seq]
  refine le_trans (prEvent_bind_le_add _ _ _ E le_rfl (b := 0) fun y hy he => ?_) (add_zero _).le
  exact (prEvent_eq_zero_of_forall_mem_support _ _ fun z hz hp => he (h y hy z hz hp)).le


theorem future (a : OracleComp Adv α) (r : Node18) (h : New k m s 0)
    (hs : Valid s.1) (hl : IsQueryBoundP a (isLongSignQuery · = true) 0) :
    Pr{let z ← run (talk k a) s}[Picked k m r z] ≤ weight k.mode := by
  induction a using OracleComp.inductionOn generalizing s with
  | pure v =>
    rw [talk,simulateQ_pure,WriterT.run_pure',ret]
    refine (prEvent_eq_zero_of_forall_mem_support _ _ ?_).le.trans zero_le
    simp [Picked]
  | query_bind i f ih =>
    rw [isQueryBoundP_query_bind_iff] at hl
    by_cases he : request i = some m
    · rcases i with i|⟨ctx,M⟩
      · cases he
      change messageWithContext ctx M = some m at he
      have hm : m.size < 2 ^ 64 := by
        have ha : ¬ isLongSignQuery (.inr (ctx,M)) = true :=
          fun e => (Nat.lt_irrefl 0) (hl.1.resolve_left (not_not.mpr e))
        simp [isLongSignQuery,he,signLengthBound] at ha
        exact Nat.lt_of_not_ge (of_decide_eq_false ha)
      by_cases hb : Small s
      · refine le_trans ?_ (first k m hm r h (good hs hb))
        rw [talk,simulateQ_bind,simulateQ_spec_query,WriterT.run_bind']
        change Pr{let z ← run (ask k (.inr (ctx,M)) >>= _) s}[Picked k m r z] ≤ _
        rw [signing,bind_map_left,sign,Receipt.sign,he]
        simp only [bind_assoc]
        refine during _ _ _ _ fun y hy z hz hp => ?_
        obtain ⟨e,⟨_,c,hc⟩,hr⟩ := hp.2.2
        have hf := (stable_search k m _ _ hs hy).1
        exact ⟨c,e,same (hf.mono (above (along hs hy).valid hz)) hc,hr⟩
      · exact (prEvent_eq_zero_of_forall_mem_support _ _ fun _ hz hp =>
          hb (small hz hp.1)).le.trans zero_le
    · rw [speak, prEvent_bind_eq_tsum]
      refine tsum_prEvent_mul_le_of_forall_mem_support _ fun y hy => ?_
      obtain ⟨hn,hm⟩ := untouched he h hy
      rw [prEvent_map]
      refine le_trans ?_ (ih y.1.1 hn (along hs hy).valid (by simpa using hl.2 y.1.1))
      refine prEvent_mono _ _ _ fun z hp => ⟨hp.1,?_,hp.2.2⟩
      obtain ⟨row,hrow,heq⟩ := hp.2.1
      exact ⟨row,(List.mem_append.mp hrow).resolve_left fun h => hm _ h heq,heq⟩

end BonsaiProof.Compression.Lite.Candidate
