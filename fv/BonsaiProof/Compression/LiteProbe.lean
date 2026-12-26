import BonsaiProof.Compression.LiteWeights

/-!
# A single guess per paid input

The role distinguishes tests of the seed from tests of a hidden start.
For the latter, resample just the addressed coordinate while preserving
the weight of the history.
-/

open OracleSpec OracleComp ENNReal

namespace BonsaiProof.Compression.Lite.Disclosure

open BonsaiSpec.Scheme BonsaiSpec.Lite BonsaiSpec.Security.Compression
  BonsaiSpec.Security.Notions BonsaiSpec.Security.Lite SchemeGame
  Scheme.ProfileExtraction ProfileTables ROM ProfileB

variable {α β : Type}

variable (S : Node18) (g : Table) (w : Bank) (H : Endpoint → Prop) (x : CQ)

noncomputable def table (z : World) := plant S z.1 g z.2 w

def target (z : World) (i : Endpoint) : CQ :=
  .blake2s (endpointInput (cv S g) i (outS (z.2 i)))

def exposed (z : World) :=
  SeedHit (cv S g) z.1 x ∨ ∃ i, H i ∧ target S g z i = x

theorem clean {z : World} (h : ¬ exposed S g H x z)
    (hn : ∀ i, target S g z i ≠ x) : table S g w z x = g x := by
  cases x with
  | blake2b => rfl
  | blake2s x =>
    unfold table plant
    rw [outside, outside]
    · exact fun i e => h (.inl ⟨i,congrArg Query.blake2s e.symm⟩)
    · intro i
      rw [site]
      exact fun e => hn i (congrArg Query.blake2s e)

theorem consistent {a b : World} (he : Agree H a b)
    (ha : ¬ exposed S g H x a) (hb : ¬ exposed S g H x b) :
    table S g w a x = table S g w b x := by
  have h (i : Endpoint) (h : ¬ H i) : target S g a i = target S g b i := by
    unfold target
    rw [he i h]
  by_cases hh : ∃ i, target S g a i = x
  · obtain ⟨i,rfl⟩ := hh
    have hi : ¬ H i := fun hi => ha (.inr ⟨i,hi,rfl⟩)
    have l := end_value S a.1 g a.2 w i
    have r := end_value S b.1 g b.2 w i
    rw [← he i hi] at r
    exact l.trans r.symm
  · push Not at hh
    rw [clean S g w H x ha hh, clean S g w H x hb]
    intro i e
    exact hh i ((h i (fun hi => hb (.inr ⟨i,hi,e⟩))).trans e)

open Classical in
noncomputable def flag (p : Prop) : ℝ≥0∞ := if p then 1 else 0

theorem prob [SampleableType α] (p : α → Prop) :
    mean (fun x => flag (p x)) = Pr{let x ← ($ᵗ α : ProbComp _)}[p x] := by
  classical
  rw [← draw,prEvent_eq_tsum_ite]
  exact tsum_congr fun x => by by_cases h : p x <;> simp [flag,h]

theorem flag_le {p q : Prop} (h : p → q) : flag p ≤ flag q := by
  by_cases hp : p
  · simp [flag,hp,h hp]
  · simp [flag,hp]

variable {H} {p : World → ℝ≥0∞}

theorem one_seed (hp : Visible H p) :
    expect (fun z => p z * flag (SeedHit (cv S g) z.1 x)) ≤ expect p * (1 / 2^144) := by
  unfold expect
  rw [commute,commute (fun r v => p (r,v)),← mul]
  refine mono fun v => ?_
  have he (r) : p (r,v) = p ((Vector.replicate 18 0), v) := hp _ _ fun _ _ => rfl
  simp only [he,const,scale]
  rw [prob]
  exact mul_le_mul_right (seed_guess _ _) _

theorem one_start (hp : Visible H p) (i : Endpoint) (hi : H i) (r : Node18) :
    (mean fun v => p (r,v) * flag (target S g (r,v) i = x)) ≤
      (mean fun v => p (r,v)) * (1 / 2^144) := by
  classical
  rw [swap_coordinate i,← mul]
  refine mono fun v => ?_
  have he (u) : p (r,Function.update v i u) = p (r,v) :=
    hp _ _ fun j hj => Function.update_of_ne (fun (e : j = i) => hj (e.symm ▸ hi)) _ _
  simp only [he,target,Function.update_self,scale]
  refine mul_le_mul_right ?_ _
  rw [prob]
  have h := outS_uniform.prEvent_eq (fun u => x = .blake2s (endpointInput (cv S g) i u))
  rw [prEvent_map] at h
  exact le_trans (prEvent_mono _ _ _ fun _ e => e.symm) (h.le.trans (endpoint_guess _ _ _))

theorem charge (hp : Visible H p) :
    expect (fun z => p z * flag (exposed S g H x z)) ≤ expect p * (1 / 2^144) := by
  by_cases h : ∃ z i, H i ∧ target S g z i = x
  · obtain ⟨z,i,hi,rfl⟩ := h
    refine le_trans (emono (h := fun y => p y * flag (target S g y i = target S g z i))
      fun y => mul_le_mul_right (flag_le ?_) _) ?_
    · rintro (⟨j,e⟩|⟨j,_,e⟩)
      · exact (separate S g i j _ _ (Query.blake2s.inj e)).elim
      have he : j = i := (endpoint_inj (Query.blake2s.inj e)).1
      subst j; exact e
    · unfold expect
      rw [← mul]
      exact mono fun r => one_start S g _ hp i hi r
  · refine le_trans (emono (h := fun z => p z * flag (SeedHit (cv S g) z.1 x))
      fun y => mul_le_mul_right (flag_le ?_) _) (one_seed S g x hp)
    exact fun he => he.resolve_right fun hh => h ⟨y,hh⟩

end BonsaiProof.Compression.Lite.Disclosure
