import BonsaiProof.Compression.LiteCharge

/-!
# Bound prepared digests after setup and verification
-/

open OracleSpec OracleComp ENNReal

namespace BonsaiProof.Compression.Lite.Candidate

open BonsaiSpec.Scheme BonsaiSpec.Lite BonsaiSpec.Security.Compression
  BonsaiSpec.Security.Notions BonsaiSpec.Concrete.Blake2
  BonsaiSpec.Security.Lite OwnedKey ROM Predecessor
open SchemeGame (Adv)

variable {α β : Type} {k : profile.Key} {s t : State} {m : Bytes}

open SchemeGame (inspectOutput checked_eq_inspect)
open BonsaiProof.Numerics.IcmEvents

structure Initial (s : State) : Prop where
  status : ∀ k, Status k s
  empty : ∀ x, (false,x) ∉ s.1.log

theorem initial : Initial start where
  status k := ⟨⟨logged_empty,covered_empty⟩,.inr (fun _ h => by cases h),
    fun _ => .inl fun _ _ => rfl⟩
  empty _ h := by cases h

theorem init_step {a : OracleComp Spec α} {z : α × State} (hs : Initial s)
    (ha : Quiet a) {n : ℕ} (hc : Prf.budget.B n a) (hz : z ∈ support (run a s)) :
    Initial z.2 := by
  have hp : (paid 18).B 0 a := by simpa using hc.2
  constructor
  · intro k
    have h := hs.status k
    exact ⟨(along h.valid hz).valid,(hp s h.safe z hz).1,ha.ready h.valid h.ready hz⟩
  · intro x hx
    exact hs.empty _ (no_new hp (hs.status (Prf.key profile .regular Prf.dummy Prf.dummy
      Prf.dummy Prf.dummy)).safe hz x hx)

variable {q n : ℕ} {A : Adversary}

def GoodUse (z : Prf.Result × State) :=
  Prf.used (z.1,(pF z.2.1).log) ∧ Small z.2 ∧ ¬ Bad z.2.1

theorem interact (ha : scheme.QueryBound A q n) (hs : Initial s) (k : profile.Key) :
    Pr{let z ← run (do
      let l ← Prf.interaction A k
      return (k.S,l)) s}[GoodUse z] ≤ q * (2 * (1 / 2 ^ 144)) := by
  have hl := profile_checked_bound profile A k.public _ (fun t ht => by
    rcases t with (i | x) | x <;> simp [isCompQuery, isLongSignQuery] at *) (ha.signLength k.public)
  have hc := ha.comp k.public
  erw [checked_eq_inspect, isQueryBoundP_map_iff] at hl hc
  refine le_trans ?_ (adaptive (inspectOutput scheme A k.public) (hs.status k) hc hl)
  erw [bind_pure_comp,Prf.interaction,map,map,prEvent_map,prEvent_map]
  refine prEvent_mono_of_support _ _ _ ?_
  rintro z hz ⟨⟨row,hr,e,he,ho⟩,hb,hg⟩
  have hm : (false,cell k e.R e.I) ∈ z.2.1.log := (List.mem_filter.mp ho).1
  refine ⟨_,?_,hm,⟨row,hr,e,he,rfl⟩,hb,hg⟩
  by_contra h
  exact hs.empty _ ((along (hs.status k).valid hz).old false _ hm h)

theorem clean_use (mode : Mode) (ha : scheme.QueryBound A q n) :
    Pr{let z ← run (Prf.game mode A) start}[GoodUse z] ≤ q * (2 * (1 / 2 ^ 144)) := by
  rw [Prf.game,seq,prEvent_bind_eq_tsum]
  refine tsum_prEvent_mul_le_of_forall_mem_support _ fun y hy => ?_
  have h := init_step initial (fun _ _ _ => avoids _ _) Prf.initial_cost hy
  rw [Prf.stage,seq,prEvent_bind_eq_tsum]
  refine tsum_prEvent_mul_le_of_forall_mem_support _ fun z hz => ?_
  exact interact ha (init_step h (quiet_tree _ _ _ _ _ _) ((Prf.costs profile).tree _ _ _ _ _ _) hz)
    (Prf.key profile mode y.1.1 y.1.2 z.1.1 Prf.dummy)

theorem ideal_le (mode : Mode) (ha : scheme.QueryBound A q n)
    (hn : n ≤ 2^21) (hq : q ≤ 2^142) :
    Prf.idealRisk mode A ≤ q * (2 * (1 / 2 ^ 144)) + 1 / 2 ^ 221 := by
  refine le_trans ?_ (add_le_add (clean_use mode ha) (wide mode ha hn (by omega)))
  refine le_trans ?_ (prEvent_or_le _ _ _)
  refine prEvent_mono_of_support _ _ _ fun z hz h => ?_
  by_cases he : Bad z.2.1
  · exact .inr he
  refine .inl ⟨h,?_,he⟩
  have hl := Predecessor.length (Prf.game_cost Prf.allBlocks mode ha) start hz
  simp only [show (bLog start.1.log).length = 0 from rfl,zero_add,one_mul] at hl
  have he' : ProfileB.setup profile + 2^21 * ProfileB.signCost profile ≤ 2^130 := by decide +kernel
  have := Nat.mul_le_mul_right (ProfileB.signCost profile) hn
  unfold Small
  omega


/-- The sole remaining term refers to a supplied secret that was never
opened. The prepared digest term here includes all adaptive retries. -/
theorem advantage_le_opening (mode : Mode) (ha : scheme.QueryBound A q n)
    (hn : n ≤ 2^21) (hq : q ≤ 2^142) :
    scheme.advantage mode A ≤ q * ((charge mode n : ℝ≥0∞) / 2 ^ 154) +
      5 * (q * (1 / 2 ^ 144)) + openingRisk mode A +
      q * (1 / 2 ^ 288) + 1 / 2 ^ 157 + 3 * (1 / 2 ^ 222) + 1 / 2 ^ 221 := by
  refine (Prf.advantage_le_ideal mode ha hn (by omega)).trans ?_
  refine le_trans (add_le_add (add_le_add (add_le_add (add_le_add
    (add_le_add le_rfl (ideal_le mode ha hn hq)) le_rfl) le_rfl) le_rfl) le_rfl) ?_
  exact le_of_eq (by ring)

end BonsaiProof.Compression.Lite.Candidate
