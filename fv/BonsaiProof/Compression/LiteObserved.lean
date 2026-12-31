import BonsaiProof.Compression.LiteWatch

/-!
# Compare the real paid trace with the disclosure log

Every paid cache entry occurs in the log. Every disclosure in the log
belongs to a real signing request. These two implications suffice for
the probability inequality, including cache hits.
-/

open OracleSpec OracleComp ENNReal

namespace BonsaiProof.Compression.Lite.Disclosure

open BonsaiSpec.Scheme BonsaiSpec.Lite BonsaiSpec.Security.Compression
  BonsaiSpec.Security.Notions BonsaiSpec.Security.Lite SchemeGame
  Scheme.ProfileExtraction ProfileTables ROM ProfileB

variable {α β : Type}

open FixedTrace ProfilePaid

variable (k : profile.Key) (g : Table)

abbrev Calls := QueryLog Receipt.Sign
abbrev Played (α : Type) := (α × Calls) × Cache
noncomputable abbrev Paid (k : profile.Key) (g : Table) (a : OracleComp Adv α) (s : Cache) :=
  atOwner g false (runWithLoggedOracle (signer profile g k) a) s

noncomputable abbrev fixed (k : profile.Key) (g : Table) (a : OracleComp Adv α) :=
  simulateQ (tableImpl g) (log k a)

def Reflects (s : Cache) (z : Played α) (l : Log) :=
  (∀ x, z.2.cache x ≠ none → s.cache x ≠ none ∨ Sum.inl x ∈ l) ∧
  (∀ t d, Sum.inr (t,d) ∈ l → t ∈ z.1.2.map Sigma.fst ∧ d = (observe (atHash g) k t.1 t.2).run)

theorem fixed_step (i : Adv.Domain) (f : Adv.Range i → OracleComp Adv α) :
    fixed k g (Adv.query i >>= f) =
      simulateQ (tableImpl g) (record k i).run >>= fun y =>
        (fun z => (z.1,y.2 ++ z.2)) <$> fixed k g (f y.1) := by
  simp only [fixed,log,simulateQ_bind,simulateQ_spec_query,WriterT.run_bind',simulateQ_map]
  rfl

abbrev send (i : Adv.Domain) :=
  (gameSpec.passthrough + (signer profile g k).withLogging) i

theorem paid_step (i : Adv.Domain) (f : Adv.Range i → OracleComp Adv α) (s : Cache) :
    Paid k g (Adv.query i >>= f) s =
      atOwner g false (send k g i).run s >>= fun y =>
        (fun z => ((z.1.1,y.1.2 ++ z.1.2),z.2)) <$> Paid k g (f y.1.1) y.2 := by
  simp only [Paid,send,runWithLoggedOracle_def,simulateQ_bind,simulateQ_spec_query,
    WriterT.run_bind',atOwner,tagged,FixedTrace.run,StateT.run_bind,simulateQ_map,StateT.run_map]
  refine bind_congr fun _ => ?_
  rfl

theorem reflect_one (i : Adv.Domain) (s : Cache)
    (P : Played (Adv.Range i) → ℝ≥0∞) (Q : Adv.Range i × Log → ℝ≥0∞)
    (h : ∀ z l, Reflects k g s z l → P z ≤ Q (z.1.1,l)) :
    (∑' y, Pr{let z ← atOwner g false (send k g i).run s}[z = y] * P y) ≤
    ∑' y, Pr{let z ← simulateQ (tableImpl g) (record k i).run}[z = y] * Q y := by
  rcases i with (n|x)|⟨ctx,M⟩
  · have hp : atOwner g false (send k g (.inl (.inl n))).run s =
        (fun r => ((r,[]),s)) <$> (liftM (unifSpec.query n) : ProbComp _) := by
      change atOwner g false ((fun r => (r,([] : Calls))) <$>
        (liftM (gameSpec.query (.inl n)) : OracleComp gameSpec _)) s = _
      rw [atOwner,tagged,simulateQ_map]
      have hm (a : OracleComp Spec (Fin (n+1))) :
          FixedTrace.run g ((fun r => (r,([] : Calls))) <$> a) s =
            (fun y => ((y.1,[]),y.2)) <$> FixedTrace.run g a s := by
        simp [FixedTrace.run]
      erw [hm,simulateQ_spec_query]
      change _ <$> FixedTrace.run g (liftM (Spec.query (.inl n))) s = _
      rw [Resample.coin,Functor.map_map]
    rw [hp]
    simp only [record, WriterT.run_mk,simulateQ_map,simulateQ_spec_query]
    rw [tsum_prEvent_map_mul,tsum_prEvent_map_mul]
    exact tsum_le_tsum fun r => mul_le_mul_right (h ((r,[]),s) [] (by simp [Reflects])) _
  · have hp : atOwner g false (send k g (.inl (.inr x))).run s =
        pure ((g x,[]),advance g s false x) := by
      change atOwner g false ((fun r => (r,([] : Calls))) <$>
        (liftM (gameSpec.query (.inr x)) : OracleComp gameSpec _)) s = _
      simp only [atOwner,tagged,simulateQ_map,simulateQ_spec_query]
      have hq := FixedTrace.query g false x s
      simp only [FixedTrace.run, simulateQ_map,StateT.run_map] at *
      erw [hq,map_pure]
    rw [hp]
    have eq : simulateQ (tableImpl g) (record k (.inl (.inr x))).run = pure (g x,[Sum.inl x]) := by
      simp only [record, WriterT.run_mk,simulateQ_map,simulateQ_spec_query]
      change _ <$> (pure (g x) : ProbComp _) = _
      rw [map_pure]
    rw [eq,tsum_prEvent_pure_mul,tsum_prEvent_pure_mul]
    refine h ((g x,[]),advance g s false x) [.inl x] ⟨fun y hy => ?_,by simp⟩
    by_cases he : y = x
    · subst y; simp
    · left
      unfold advance at hy
      split at hy
      · exact hy
      simpa [OwnedCache.record, QueryCache.cacheQuery_of_ne _ _ he] using hy
  · erw [send,QueryImpl.add_apply_inr,QueryImpl.run_withLogging_apply]
    simp only [signer,atOwner,tagged,FixedTrace.run,record,WriterT.run_mk,simulateQ_bind,simulateQ_pure,StateT.run_pure,pure_bind,ProfileTables.sign_at,observe_at,tsum_prEvent_pure_mul]
    let r := (profile.sign (atHash g) k ctx M).run
    exact h ((r,[⟨(ctx,M),r⟩]),s) [.inr ((ctx,M),(observe (atHash g) k ctx M).run)] (by simp [Reflects])


theorem compare (a : OracleComp Adv α) (s : Cache)
    (P : Played α → Prop) (Q : α × Log → Prop)
    (h : ∀ z l, Reflects k g s z l → P z → Q (z.1.1,l)) :
    Pr{let z ← Paid k g a s}[P z] ≤ Pr{let w ← fixed k g a}[Q w] := by
  induction a using OracleComp.inductionOn generalizing s P Q with
  | pure x =>
    simp only [Paid,runWithLoggedOracle_def,simulateQ_pure,WriterT.run_pure',atOwner,tagged,
      FixedTrace.run,StateT.run_pure,fixed,log]
    have he := h ((x,[]),s) [] (by simp [Reflects])
    by_cases hx : P ((x,[]),s)
    · simp [hx,he hx]
    · simp [hx]
  | query_bind i f ih =>
    rw [paid_step,fixed_step,prEvent_bind_eq_tsum,prEvent_bind_eq_tsum]
    refine reflect_one k g i s _ _ fun y l hy => ?_
    rw [prEvent_map,prEvent_map]
    refine ih y.1.1 y.2 _ _ fun z m hz => h _ _ ⟨?_,?_⟩
    · intro x hx
      rcases hz.1 x hx with he|he
      · exact (hy.1 x he).imp_right fun e => List.mem_append_left _ e
      exact .inr (List.mem_append_right _ he)
    · intro t d hd
      simp only [List.map_append,List.mem_append]
      rcases List.mem_append.mp hd with he|he
      · exact (hy.2 t d he).imp_left Or.inl
      exact (hz.2 t d he).imp_left Or.inr

def possible (z : Played α) :=
  ∃ i, (∀ ctx M, z.1.2.wasQueried (ctx,M) = true →
    ¬ (observe (atHash g) k ctx M).run i) ∧ z.2.cache (test k g i) ≠ none

theorem detection (A : Adversary) :
    Pr{let z ← atOwner g false (playAt profile g k A) OwnedCache.empty}[OpeningGuess g z.1] ≤
      Pr{let u ← simulateQ (tableImpl g) (check k A)}[u] := by
  let a := inspectOutput scheme A k.public
  have h : Pr{let z ← Paid k g a OwnedCache.empty}[possible k g z] ≤
      Pr{let w ← fixed k g a}[event (fun i => some (test k g i)) w.2] := by
    refine compare k g a _ _ _ ?_
    rintro z l hr ⟨i,hi,hx⟩
    refine ⟨i,_,rfl,(hr.1 _ hx).resolve_left (by simp [OwnedCache.empty]),?_⟩
    rintro ⟨ctx,M⟩ d hd
    obtain ⟨ht,rfl⟩ := hr.2 _ _ hd
    exact hi ctx M (by simp only [QueryLog.wasQueried_eq_decide_mem_map_fst,decide_eq_true_eq]; exact ht)
  rw [check,simulateQ_bind]
  simp only [simulateQ_bind,points_at,pure_bind,simulateQ_pure]
  rw [bind_pure_comp]
  refine le_trans ?_ h
  let pack (z : Receipt.Answer × Calls) : Transcript scheme :=
    ⟨k,z.1.2.1,z.1.2.2.1,z.1.2.2.2,z.1.1,z.2⟩
  have he : atOwner g false (playAt profile g k A) OwnedCache.empty =
      Prod.map pack id <$> Paid k g a OwnedCache.empty := by
    simp only [playAt,bind_pure_comp,atOwner,tagged,FixedTrace.run,simulateQ_map,StateT.run_map,Paid]
    rfl
  erw [he,prEvent_map]
  refine prEvent_mono_of_support _ _ _ fun z hz hp => ?_
  have hw := (verified profile g k A (z := Prod.map pack id z) (by erw [he,support_map]; exact ⟨_,hz,rfl⟩)).2
  exact witness g hw hp

end BonsaiProof.Compression.Lite.Disclosure
