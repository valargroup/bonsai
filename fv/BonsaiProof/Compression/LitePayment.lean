import BonsaiProof.Compression.LiteTicket

/-!
# A fresh payment passes the filter before the search can use it
-/

open OracleSpec OracleComp ENNReal

namespace BonsaiProof.Compression.Lite.Candidate

open BonsaiSpec.Scheme BonsaiSpec.Lite BonsaiSpec.Security.Compression
  BonsaiSpec.Security.Notions BonsaiSpec.Concrete.Blake2
  BonsaiSpec.Security.Lite OwnedKey ROM Predecessor
open SchemeGame (Adv)

variable {α β : Type} {k : profile.Key} {s t : State} {m : Bytes}

variable {x : CQ}

theorem on_payment (a : OracleComp Adv α) (hl : IsQueryBoundP a (isLongSignQuery · = true) 0)
    (hs : Status k s) (ht : Status k t) (hx : s.1.cache x = none)
    (hx' : (false,x) ∈ t.1.log) (he : Above s t) (hv : t.2 = s.2) :
    Pr{let z ← run (talk k a) t}[Hit k x z] ≤ weight k.mode := by
  by_cases h : ∃ z ∈ support (run (talk k a) t), Hit k x z
  · obtain ⟨z,hz,hh⟩ := h
    have hc := (along ht.valid hz).clean hh.2.2
    obtain ⟨m,e,rfl,hst,hr,-⟩ := ticket ht hx' hl hz hh
    have hn : New k m t 0 := by
      rcases hs.ready m with hn|⟨v,hf,hv'⟩
      · intro c hd
        rw [hv]
        exact hn c hd
      obtain ⟨c,hc⟩ := hr.2
      have eq := same (hf.mono (he.trans (above ht.valid hz))) hc
      obtain ⟨u,hu,-⟩ := (hv' c e eq).2.2
      rw [hx] at hu
      contradiction
    refine le_trans ?_ (future a e.R hn ht.valid hl)
    refine prEvent_mono_of_support _ _ _ fun y hy h => ?_
    obtain ⟨m',e',he',hst',-,hp⟩ := ticket ht hx' hl hy h
    obtain ⟨hR,-,hI⟩ := fields (Query.blake2b.inj he')
    have hi := hst'.1
    erw [hR,hI] at hi
    have hm := Predecessor.unique hc hi hst.1
    rw [hm,hR] at hp
    exact hp
  · exact (prEvent_eq_zero_of_forall_mem_support _ _ fun z hz hh => h ⟨z,hz,hh⟩).le.trans zero_le

def post (s : State) (x : CQ) (u : x.Out) : State := (s.1.record false x u,s.2)

theorem accepts {u : CvB} {b : Input UInt64} {a : OracleComp Adv α}
    (ht : Status k (post s (.blake2b b) u))
    (hl : IsQueryBoundP a (isLongSignQuery · = true) 0)
    {z : View α} (hz : z ∈ support (run (talk k a) (post s (.blake2b b) u)))
    (h : Hit k (.blake2b b) z) : profile.accepts k.mode (digest 64 u) = true := by
  obtain ⟨m,e,he,hs,-⟩ := ticket ht (List.mem_cons_self) hl hz h
  cases Query.blake2b.inj he
  obtain ⟨-,ha,v,hv,hd⟩ := hs
  have huu : (post s (cell k e.R e.I) u).1.cache (cell k e.R e.I) = some u := by
    exact QueryCache.cacheQuery_self _ _ _
  cases Option.some.inj (hv.symm.trans huu)
  rwa [← hd]

theorem status_post (hs : Status k s) (hx : s.1.cache x = none) (u : x.Out) :
    Status k (post s x u) := by
  refine (step (i := .inl (.inr x)) (y := ((u,[]),post s x u)) hs (by simp [isLongSignQuery]) ?_).1
  rw [ordinary,map,run_lift]
  simp only [tagImpl]
  rw [simulateQ_spec_query,ownedRomImpl_run_of_none false hx,Functor.map_map,Functor.map_map,support_map]
  exact ⟨u,by simp,rfl⟩

theorem pay (f : x.Out → OracleComp Adv α) (hs : Status k s)
    (hx : s.1.cache x = none) (hl : ∀ u, IsQueryBoundP (f u) (isLongSignQuery · = true) 0) :
    Pr{let z ← (($ᵗ x.Out : ProbComp _) >>= fun u => run (talk k (f u)) (post s x u))}[Hit k x z] ≤ 2 * (1 / 2 ^ 144) := by
  cases x with
  | blake2s b =>
    refine (prEvent_eq_zero_of_forall_mem_support _ _ ?_).le.trans zero_le
    rintro z _ ⟨⟨_,_,_,_,he⟩,_⟩
    cases he
  | blake2b b =>
    refine le_trans (prEvent_bind_le_mul _ _ _
      (fun u => profile.accepts k.mode (digest 64 u) = true) (K := weight k.mode) ?_ ?_) ?_
    · intro u _
      exact on_payment _ (hl u) hs (status_post hs hx u) hx List.mem_cons_self
        ⟨(extend hs.valid false hx u).cache, le_rfl⟩ rfl
    · intro u hu
      exact prEvent_eq_zero_of_forall_mem_support _ _ fun z hz hh =>
        hu (accepts (status_post hs hx u) (hl u) hz hh)
    · have hp : (1 / 2 ^ costBits k.mode : ℝ≥0∞) ≠ 0 :=
        ENNReal.div_ne_zero.mpr ⟨one_ne_zero, by finiteness⟩
      erw [fresh_acceptance,weight,mul_comm,ENNReal.div_mul_cancel hp (by finiteness)]

end BonsaiProof.Compression.Lite.Candidate
