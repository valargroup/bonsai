import BonsaiProof.Compression.LiteCandidate

/-!
# The first search for a message

Project away the private cache after each trial. Distinct remaining
counters are still fresh. Induction on the actual fuel therefore
identifies the distribution of the selected pair with the stopping
experiment, including exhaustion.
-/

open OracleSpec OracleComp ENNReal

namespace BonsaiProof.Compression.Lite.Candidate

open BonsaiSpec.Scheme BonsaiSpec.Lite BonsaiSpec.Security.Compression
  BonsaiSpec.Security.Notions BonsaiSpec.Concrete.Blake2
  BonsaiSpec.Security.Lite OwnedKey ROM Predecessor

variable {α : Type} (k : profile.Key) (m : Bytes)

theorem avoids (i : Index) (a : OracleComp oSpec α) :
    AllQueriesSatisfy (liftM a : OracleComp Spec α) (Avoid i) := by
  induction a using OracleComp.inductionOn with
  | pure v => rw [liftM_pure]; exact allQueriesSatisfy_pure _ _
  | query_bind t f ih =>
    rw [liftM_bind]
    refine allQueriesSatisfy_bind ?_ ih
    change AllQueriesSatisfy (liftM (Spec.query (.inl t))) _
    exact (allQueriesSatisfy_query_iff _ _).mpr trivial

theorem other (i : Index) (c : UInt32) (hi : i ≠ input k.S m c) :
    AllQueriesSatisfy (attempt k m c) (Avoid i) := by
  erw [attempt_eq, rand, map_eq_bind_pure_comp]
  refine allQueriesSatisfy_bind (allQueriesSatisfy_bind ?_ fun _ => allQueriesSatisfy_pure _ _) fun r => ?_
  · exact (allQueriesSatisfy_query_iff _ _).mpr hi
  · rw [map_eq_bind_pure_comp]
    exact allQueriesSatisfy_bind (avoids i _) fun _ => allQueriesSatisfy_pure _ _

def New (s : State) (c : UInt32) :=
  ∀ d : UInt32, c.toNat ≤ d.toNat → s.2 (last (input k.S m d)) = none

def project (z : Option Note × State) : Option Prepared.Point × OCache :=
  (z.1.map (Receipt.forget profile),z.2.1)

def judge (z : Prepared.Point × OCache) : Option Prepared.Point × OCache :=
  (if Prepared.accept k z.1 then some z.1 else none, z.2)

variable {s : State} {c : UInt32}

theorem next {z : Option Note × State} (h : New k m s c) (hn : c.toNat + 1 < 2 ^ 32)
    (hz : z ∈ support (run (attempt k m c) s)) : New k m z.2 (c + 1) := by
  intro d hd
  have hc : (c+1).toNat = c.toNat + 1 := by rw [UInt32.toNat_add]; exact Nat.mod_eq_of_lt hn
  have he : input k.S m d ≠ input k.S m c := fun e => by
    have hd' : c.toNat + 1 ≤ d.toNat := hc ▸ hd
    rw [(inj e).2] at hd'
    omega
  rw [unchanged _ _ (other k m _ c he) hz]
  exact h d (by omega)

theorem one (h : New k m s c) :
    project <$> run (attempt k m c) s =ᵈ judge k <$> Prepared.trial k m s.1 := by
  let finish := fun r : Node18 => (fun z : Note × OCache =>
    ((keep k z.1).map (Receipt.forget profile),z.2)) <$> runT (probe k m r) s.1
  have he := (fresh s k.S m c (h c le_rfl)).bind (f := finish) (g := finish) fun _ => EvalDistEq.rfl
  rw [bind_map_left] at he
  erw [attempt_eq,seq,map_bind]
  refine EvalDistEq.trans (EvalDistEq.bind_congr_of_support _ fun z hz => ?_) (he.trans ?_)
  · have hs : z.2.1 = s.1 := by
      erw [random, support_map] at hz
      obtain ⟨_,_,rfl⟩ := hz
      rfl
    erw [map,run_lift]
    simp only [Functor.map_map,runT,hs]
    exact EvalDistEq.rfl
  · simp only [finish,probe,runT,tagged,simulateQ_bind,simulateQ_pure,StateT.run_bind,
      StateT.run_pure,Prepared.trial,map_bind,map_pure]
    refine EvalDistEq.bind_right _ fun R => EvalDistEq.bind_right _ fun I =>
      EvalDistEq.bind_right _ fun u => ?_
    simp only [keep,judge,Prepared.accept]
    split <;> rename_i hacc <;> simp only [hacc, ↓reduceIte, Bool.false_eq_true] <;> exact EvalDistEq.rfl

def chosen (z : Option (UInt32 × Note) × State) : Option Prepared.Point :=
  z.1.map fun x => Receipt.forget profile x.2

theorem search (n : ℕ) (h : New k m s c) (hn : c.toNat + n ≤ 2 ^ 32) :
    chosen <$> run (searchFrom (attempt k m) n c) s =ᵈ
      Stopped.search (Prepared.trial k m) (Prepared.accept k) n s.1 := by
  induction n generalizing s c with
  | zero =>
    rw [searchFrom,ret,map_pure,Stopped.search]
    exact EvalDistEq.rfl
  | succ n ih =>
    let f : Option Prepared.Point × OCache → ProbComp (Option Prepared.Point) := fun z : Option Prepared.Point × OCache =>
      match z.1 with
      | some x => (pure (some x) : ProbComp (Option Prepared.Point))
      | none => Stopped.search (Prepared.trial k m) (Prepared.accept k) n z.2
    have he := (one k m h).bind (f := f) (g := f) fun _ => EvalDistEq.rfl
    rw [bind_map_left,bind_map_left] at he
    rw [searchFrom,seq,map_bind,Stopped.search]
    refine EvalDistEq.trans (EvalDistEq.bind_congr_of_support _ fun z hz => ?_) (he.trans ?_)
    · rcases z with ⟨_|e,t⟩
      · cases n with
        | zero => rw [searchFrom,ret,map_pure]; exact EvalDistEq.rfl
        | succ n =>
          have hc := next k m h (by omega) hz
          apply ih hc
          rw [UInt32.toNat_add]
          change (c.toNat + 1) % (2 ^ 32) + _ ≤ _
          omega
      · rw [ret,map_pure]
        exact EvalDistEq.rfl
    · refine EvalDistEq.bind_right _ fun z => ?_
      cases h : Prepared.accept k z.1 <;> simp only [judge,h,↓reduceIte,Bool.false_eq_true] <;> exact EvalDistEq.rfl


noncomputable abbrev runSearch (s : State) := run (smallestCounter (attempt k m)) s

noncomputable def weight (mode : Mode) := (2 * (1 / 2 ^ 144 : ℝ≥0∞)) / (1 / 2 ^ costBits mode)

theorem first (hm : m.size < 2 ^ 64) (r : Node18) (h : New k m s 0)
    (hg : Prepared.Good (2 ^ 32) s.1) :
    Pr{let z ← runSearch k m s}[∃ c e, z.1 = some (c,e) ∧ e.R = r] ≤ weight k.mode := by
  have he := (search k m (2^32) h (by simp)).prEvent_eq
    (fun v => ∃ x, v = some x ∧ x.1 = r)
  rw [prEvent_map] at he
  refine le_trans ?_ (he.le.trans (Prepared.selected_le k m hm r hg))
  refine prEvent_mono _ _ _ ?_
  rintro z ⟨c,e,hz,hr⟩
  exact ⟨Receipt.forget profile e,by rw [chosen,hz]; rfl,hr⟩

theorem other_message {m' : Bytes} (hne : m' ≠ m) (d : UInt32) :
    AllQueriesSatisfy (smallestCounter (attempt k m)) (Avoid (input k.S m' d)) := by
  refine OutsideDigest.counter_all fun c => other k m _ c ?_
  exact fun he => hne (inj he).1

end BonsaiProof.Compression.Lite.Candidate
