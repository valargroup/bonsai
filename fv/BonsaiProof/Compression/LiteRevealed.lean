import BonsaiProof.Compression.LiteReveal

/-!
# A supplied unopened secret occurs at a paid verifier input
-/

open OracleSpec OracleComp ENNReal

namespace BonsaiProof.Compression.Lite.Disclosure

open BonsaiSpec.Scheme BonsaiSpec.Lite BonsaiSpec.Security.Compression
  BonsaiSpec.Security.Notions BonsaiSpec.Security.Lite SchemeGame
  Scheme.ProfileExtraction ProfileTables ROM ProfileB

variable {α β : Type}

variable (H : Profile.Hash Id) (k : profile.Key) (e : Endpoint)

theorem walk_sound (ls : List Layer) (j : UInt32) (off : ℕ) (v : profile.Value)
    (h : (walk H k ls j v).run e) :
    ∃ r i u, r ∈ frames profile ls j off ∧ wots r.pos i = e ∧
      firstDigits H profile k.S r.pos (inputs profile H k (frames profile ls j off) v r) = some u ∧
      (vec u)[i] = 0 := by
  induction ls generalizing j off v with
  | nil => cases h
  | cons l ls ih =>
    simp only [walk,Id.run_bind,Id.run_pure] at h
    rcases h with ⟨i,u,hp,hd,hz⟩ | ht
    · refine ⟨⟨l,j,off⟩,i,u,List.mem_cons_self,hp,?_,hz⟩
      simp only [frames,inputs,↓reduceIte]
      exact hd
    · obtain ⟨r,i,u,hr,he,hd,hz⟩ := ih _ (off + profile.otsSize + profile.n*l.fullHeight) _ ht
      refine ⟨r,i,u,List.mem_cons_of_mem _ hr,he,?_,hz⟩
      rw [inputs_tail profile H k l ls j off v hr]
      exact hd

theorem reveal_eq (D : Digest512) :
    (reveal H k D).run = fun i => (∃ j, selectedEndpoint profile D j = i) ∨
      (walk H k profile.layers (profile.index D) (firstValue profile H k D)).run i := by
  simp only [reveal, Id.run_bind, ProfileT.collect_correct]
  rfl

theorem observe_sound (g : Table) (t : Transcript scheme) (ctx M : Bytes)
    (hq : t.signed.wasQueried (ctx,M) = true)
    (h : (observe (atHash g) t.key ctx M).run e) : MayOpen g t e := by
  unfold observe at h
  split at h
  · rename_i m hm
    rw [Id.run_bind] at h
    cases hd : (smallestCounter (profile.randomizer (atHash g) t.key m)).run with
    | none => rw [hd] at h; cases h
    | some v =>
      rcases v with ⟨c,R,D⟩
      rw [hd] at h
      change (reveal (atHash g) t.key D).run e at h
      erw [reveal_eq] at h
      refine ⟨D,⟨ctx,M,m,c,R,hq,hm,hd⟩,h.imp_right ?_⟩
      exact fun hr => walk_sound _ _ _ _ _ profile.forsEnd _ hr
  · cases h

variable (g : Table)

def test (i : Endpoint) : CQ := .blake2s (endpointInput (publicCV g k) i (derived g k i))

open ProfileVisits

theorem witness {t : Transcript scheme} {s : Cache}
    (hw : Saw g s (profile.verify hashes (Profile.Key.public t.key) t.ctx t.msg t.sig))
    (h : OpeningGuess g t) :
    ∃ i, (∀ ctx M, t.signed.wasQueried (ctx,M) = true →
      ¬ (observe (atHash g) t.key ctx M).run i) ∧ s.cache (test t.key g i) ≠ none := by
  obtain ⟨D,⟨hg,-,hs,msg,hm,hd,-⟩,i,hno,hu⟩ := h
  refine ⟨i,fun ctx M hq hr => hno (observe_sound _ _ _ ctx M hq hr), ?_⟩
  let k : profile.Key := t.key
  have hv := verify_calls profile t.sig k _ _ _ D hs hm hd hg hw
  rcases hu with ⟨j,rfl,he⟩|⟨j,r,v,c,hj,hv',hvalid,hz,rfl,he⟩
  · unfold test
    erw [he]
    exact saw_end g k (saw_opening g k D t.sig j hv.1).1
  · have hstep := (loop profile k.S t.sig (treesFor profile (atHash g) k D) _ _ _ _
        hv.2.2 j r v hj hv' hvalid).2.1
    unfold test
    erw [he]
    exact saw_end g k (saw_step g k _ _ _ c hstep hz)

end BonsaiProof.Compression.Lite.Disclosure
