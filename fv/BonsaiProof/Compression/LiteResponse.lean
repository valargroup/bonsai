import BonsaiProof.Compression.LiteProbe

/-!
# Extending replies on misses and averaging over public coins
-/

open OracleSpec OracleComp ENNReal

namespace BonsaiProof.Compression.Lite.Disclosure

open BonsaiSpec.Scheme BonsaiSpec.Lite BonsaiSpec.Security.Compression
  BonsaiSpec.Security.Notions BonsaiSpec.Security.Lite SchemeGame
  Scheme.ProfileExtraction ProfileTables ROM ProfileB

variable {α β : Type}

variable {H : Endpoint → Prop} {p : World → ℝ≥0∞}

/-- A reply determined by disclosed values whenever the query misses
can be extended to all worlds. Values on a hit are never used. -/
theorem complete (bad : World → Prop) (answer : World → α)
    (hc : ∀ a b, Agree H a b → ¬ bad a → ¬ bad b → answer a = answer b) :
    ∃ f, Visible H f ∧ ∀ a, ¬ bad a → f a = answer a := by
  classical
  let candidates := fun a b => Agree H a b ∧ ¬ bad b
  let d : World := (Vector.replicate 18 0,fun _ => Vector.replicate 8 0)
  let pick := fun P : World → Prop => if h : ∃ b, P b then h.choose else d
  refine ⟨fun a => answer (pick (candidates a)),?_,?_⟩
  · intro a b h
    have e : candidates a = candidates b := by
      funext c
      have e : Agree H a c ↔ Agree H b c := by
        exact ⟨fun he i hi => (h _ hi).symm.trans (he _ hi),
          fun he i hi => (h _ hi).trans (he _ hi)⟩
      simp only [candidates,e]
    exact congrArg (fun P => answer (pick P)) e
  · intro a ha
    have h : ∃ b, candidates a b := ⟨a,fun _ _ => rfl,ha⟩
    simp only [pick,dite_eq_left h]
    exact (hc _ _ h.choose_spec.1 ha h.choose_spec.2).symm

theorem answer_bound (bad : World → Prop) (answer : World → α)
    (hc : ∀ a b, Agree H a b → ¬ bad a → ¬ bad b → answer a = answer b)
    (hp : Visible H p) {B C : ℝ≥0∞}
    (hb : expect (fun z => p z * flag (bad z)) ≤ expect p * C)
    (f : α → World → ℝ≥0∞) (P : World → ℝ≥0∞)
    (hs : ∀ z, P z ≤ 1)
    (hm : ∀ z, ¬ bad z → P z ≤ f (answer z) z)
    (hf : ∀ a (p : World → ℝ≥0∞), Visible H p →
      expect (fun z => p z * f a z) ≤ expect p * B) :
    expect (fun z => p z * P z) ≤ expect p * (C + B) := by
  obtain ⟨r,hr,he⟩ := complete bad answer hc
  rw [mul_add]
  refine le_trans ?_ (add_le_add hb (conditioning hp hr f B hf))
  rw [← eadd]
  refine emono fun z => ?_
  rw [← mul_add]
  refine mul_le_mul_right ?_ _
  by_cases h : bad z
  · exact (hs z).trans (le_add_right (by simp [flag,h]))
  rw [he z h]
  exact le_add_left (hm z h)

theorem coins (a : ProbComp α) (p : World → ℝ≥0∞) (P : World → α → ℝ≥0∞)
    (B : ℝ≥0∞) (h : ∀ x, expect (fun z => p z * P z x) ≤ B) :
    expect (fun z => p z * ∑' x, Pr{let u ← a}[u = x] * P z x) ≤ B := by
  simp only [← ENNReal.tsum_mul_left]
  rw [esum]
  have he (x : α) :
      expect (fun z => p z * (Pr{let u ← a}[u = x] * P z x)) =
        Pr{let u ← a}[u = x] * expect (fun z => p z * P z x) := by
    rw [← escale]
    exact congrArg expect (funext fun z => mul_left_comm _ _ _)
  simp only [he]
  exact tsum_prEvent_mul_le_of_forall_mem_support _ fun x _ => h x

end BonsaiProof.Compression.Lite.Disclosure
