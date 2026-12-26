import BonsaiProof.Compression.LiteWorlds
import BonsaiProof.Compression.LiteResponse
import BonsaiProof.Compression.LiteAnswers

/-!
# Adaptive disclosure at a fixed public table

The continuation can branch on every answer. Its weight may depend on
all previously released coordinates. Each direct query costs one test
and a signing query only changes the set of visible coordinates.
-/

open OracleSpec OracleComp ENNReal

namespace BonsaiProof.Compression.Lite.Disclosure

open BonsaiSpec.Scheme BonsaiSpec.Lite BonsaiSpec.Security.Compression
  BonsaiSpec.Security.Notions BonsaiSpec.Security.Lite SchemeGame
  Scheme.ProfileExtraction ProfileTables ROM ProfileB

variable {α β : Type}

variable (mode : Mode) (S prf : Node18) (g : Table) (w : Bank) (z : World) (H : Mask)

noncomputable def answer (ctx M : Bytes) :=
  (profile.sign (atHash (table S g w z)) (key mode S prf g w z) ctx M).run

noncomputable def disclosed (ctx M : Bytes) :=
  (observe (atHash (table S g w z)) (key mode S prf g w z) ctx M).run

theorem same_disclosed (y : World) (ctx M : Bytes) :
    disclosed mode S prf g w z ctx M = disclosed mode S prf g w y ctx M :=
  (shared mode S prf g w z y).observe_same (public_eq mode S prf g w z y) ctx M

def remaining (H D : Mask) : Mask := fun i => H i ∧ ¬ D i

theorem visible_answer (ctx M : Bytes) :
    Visible (remaining H (disclosed mode S prf g w z ctx M))
      (fun y => answer mode S prf g w y ctx M) := by
  intro a b hab
  apply (shared mode S prf g w a b).sign_same (public_eq mode S prf g w a b)
  intro i hi
  have he := hab i (fun h => h.2 (by rw [same_disclosed mode S prf g w z a]; exact hi))
  rw [origin,origin,he]

def found (l : Log) :=
  ∃ i, H i ∧ Sum.inl (target S g z i) ∈ l ∧ ∀ t m, Sum.inr (t,m) ∈ l → ¬ m i

noncomputable def chance (a : OracleComp Adv α) :=
  Pr{let y ← fixed (key mode S prf g w z) (table S g w z) a}[found S g z H y.2]

theorem sign_step (ref : World) (ctx M : Bytes)
    (f : Adv.Range (.inr (ctx,M)) → OracleComp Adv α) :
    chance mode S prf g w z H (Adv.query (.inr (ctx,M)) >>= f) ≤
      chance mode S prf g w z (remaining H (disclosed mode S prf g w ref ctx M))
        (f (answer mode S prf g w z ctx M)) := by
  rw [chance,fixed_step]
  simp only [record,WriterT.run_mk,simulateQ_bind,ProfileTables.sign_at,observe_at,
    pure_bind,simulateQ_pure,prEvent_map]
  refine prEvent_mono _ _ _ ?_
  rintro y ⟨i,hi,hm,hd⟩
  refine ⟨i,⟨hi,?_⟩,?_,fun t m h => hd _ _ (List.mem_cons_of_mem _ h)⟩
  · rw [same_disclosed mode S prf g w ref z]
    exact hd _ _ List.mem_cons_self
  · exact (List.mem_cons.mp hm).resolve_left (by simp)

theorem query_step (x : CQ) (f : Adv.Range (.inl (.inr x)) → OracleComp Adv α)
    (h : ¬ exposed S g H x z) :
    chance mode S prf g w z H (Adv.query (.inl (.inr x)) >>= f) ≤
      chance mode S prf g w z H (f (table S g w z x)) := by
  rw [chance,fixed_step]
  have he (k : profile.Key) (g : Table) :
      simulateQ (tableImpl g) (record k (.inl (.inr x))).run = pure (g x,[Sum.inl x]) := by
    simp only [record, WriterT.run_mk,simulateQ_map,simulateQ_spec_query]
    change _ <$> (pure (g x) : ProbComp _) = _
    rw [map_pure]
  rw [he,pure_bind,prEvent_map]
  refine prEvent_mono _ _ _ ?_
  rintro y ⟨i,hi,hm,hd⟩
  exact ⟨i,hi,(List.mem_cons.mp hm).resolve_left (fun e =>
    h (.inr ⟨i,hi,Sum.inl.inj e⟩)), fun t m he => hd _ _ (List.mem_cons_of_mem _ he)⟩

theorem coin_step (n : ℕ) (f : Adv.Range (.inl (.inl n)) → OracleComp Adv α) :
    chance mode S prf g w z H (Adv.query (.inl (.inl n)) >>= f) =
      ∑' u, Pr{let r ← (liftM (unifSpec.query n) : ProbComp _)}[r = u] *
        chance mode S prf g w z H (f u) := by
  rw [chance,fixed_step]
  simp only [record,WriterT.run_mk,simulateQ_map,simulateQ_spec_query,bind_map_left,
    List.nil_append,prEvent_bind_eq_tsum,prEvent_map]
  rfl


/-- The prior weight may depend on any starts already released, including
those used in earlier signatures. A fresh test is paid only at a direct
query. Signing enlarges the set of visible coordinates for the suffix. -/
theorem adaptive (a : OracleComp Adv α) {q : ℕ} (hq : IsQueryBoundP a (isCompQuery · = true) q)
    (p : World → ℝ≥0∞) (hp : Visible H p) :
    expect (fun z => p z * chance mode S prf g w z H a) ≤ expect p * (q * (1 / 2^144)) := by
  induction a using OracleComp.inductionOn generalizing q H p with
  | pure v =>
    have h (z) : chance mode S prf g w z H (pure v : OracleComp Adv _) = 0 := by
      simp [chance,fixed,log,found]
    simp only [h,mul_zero,expect,const]
    exact zero_le
  | query_bind i f ih =>
    rw [isQueryBoundP_query_bind_iff] at hq
    rcases i with (n|x)|⟨ctx,M⟩
    · simp only [coin_step]
      exact coins _ p (fun z u => chance mode S prf g w z H (f u)) _ fun u =>
        ih u H (hq.2 u) p hp
    · have hq' : 0 < q := hq.1.resolve_left (by simp [isCompQuery])
      have he : (q : ℝ≥0∞) * (1 / 2^144) =
          1 / 2^144 + ((q-1 : ℕ) : ℝ≥0∞) * (1 / 2^144) := by
        nth_rw 1 [show q = 1 + (q-1) by omega]
        rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul]
      rw [he]
      exact answer_bound (exposed S g H x) (fun z => table S g w z x)
        (fun _ _ => consistent S g w H x) hp (charge S g x hp)
        (fun u z => chance mode S prf g w z H (f u)) _
        (fun _ => prEvent_le_one _) (fun z => query_step mode S prf g w z H x f)
        (fun u => ih u H (hq.2 u))
    · let d : World := (Vector.replicate 18 0,fun _ => Vector.replicate 8 0)
      let R := remaining H (disclosed mode S prf g w d ctx M)
      have hv : Visible R p := fun a b hab => hp a b fun i hi => hab i fun hh => hi hh.1
      refine le_trans ?_ (conditioning hv (visible_answer mode S prf g w d H ctx M)
        (fun u z => chance mode S prf g w z R (f u)) _
        (fun u => ih u R (hq.2 u)))
      exact emono fun z => mul_le_mul_right (sign_step mode S prf g w z H d ctx M f) _

end BonsaiProof.Compression.Lite.Disclosure
