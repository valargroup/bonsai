import BonsaiProof.Compression.LiteProgram

/-!
# Reweight by observed answers without conditioning on a rare history
-/

open OracleSpec OracleComp ENNReal

namespace BonsaiProof.Compression.Lite.Disclosure

open BonsaiSpec.Scheme BonsaiSpec.Lite BonsaiSpec.Security.Compression
  BonsaiSpec.Security.Notions BonsaiSpec.Security.Lite SchemeGame
  Scheme.ProfileExtraction ProfileTables ROM ProfileB

variable {α β : Type}

theorem mean_sum (f : α → β → ℝ≥0∞) :
    (mean fun x => ∑' y, f x y) = ∑' y, mean fun x => f x y := by
  simp only [mean,← ENNReal.tsum_mul_left]
  rw [tsum_comm]

theorem add (f h : α → ℝ≥0∞) :
    mean (fun x => f x + h x) = mean f + mean h := by
  simp only [mean,mul_add,tsum_add]

theorem mul (f : α → ℝ≥0∞) (c : ℝ≥0∞) :
    mean (fun x => f x * c) = mean f * c := by
  simp only [mean,← mul_assoc,ENNReal.tsum_mul_right]

theorem scale (c : ℝ≥0∞) (f : α → ℝ≥0∞) :
    mean (fun x => c * f x) = c * mean f := by
  rw [show (fun x => c * f x) = (fun x => f x * c) by funext; rw [mul_comm], mul, mul_comm]

abbrev World := Node18 × Bank

noncomputable def expect (f : World → ℝ≥0∞) :=
  mean fun r => mean fun v => f (r,v)

theorem emono {f h : World → ℝ≥0∞} (he : ∀ x, f x ≤ h x) : expect f ≤ expect h :=
  mono fun _ => mono fun _ => he _

theorem eadd (f h : World → ℝ≥0∞) :
    expect (fun x => f x + h x) = expect f + expect h := by
  simp only [expect,add]

theorem emul (f : World → ℝ≥0∞) (c : ℝ≥0∞) :
    expect (fun x => f x * c) = expect f * c := by
  simp only [expect,mul]

theorem escale (c : ℝ≥0∞) (f : World → ℝ≥0∞) :
    expect (fun x => c * f x) = c * expect f := by
  simp only [expect,scale]

theorem esum (f : World → β → ℝ≥0∞) :
    (expect fun x => ∑' y, f x y) = ∑' y, expect fun x => f x y := by
  simp only [expect,mean_sum]

def Agree (hidden : Endpoint → Prop) (a b : World) :=
  ∀ i, ¬ hidden i → a.2 i = b.2 i

def Visible (hidden : Endpoint → Prop) (f : World → α) :=
  ∀ a b, Agree hidden a b → f a = f b

variable {H : Endpoint → Prop} {w : World → ℝ≥0∞}

theorem conditioning (hw : Visible H w) {choose : World → α} (hc : Visible H choose)
    (f : α → World → ℝ≥0∞) (B : ℝ≥0∞)
    (hf : ∀ a (p : World → ℝ≥0∞), Visible H p →
      expect (fun z => p z * f a z) ≤ expect p * B) :
    expect (fun z => w z * f (choose z) z) ≤ expect w * B := by
  classical
  let p := fun a z => if choose z = a then w z else 0
  have hp (a) : Visible H (p a) := by
    intro x y h
    simp only [p,hc x y h,hw x y h]
  have h1 (z) : (∑' a, p a z * f a z) = w z * f (choose z) z := by
    rw [tsum_eq_single (choose z)]
    · simp [p]
    · intro a h
      simp [p,Ne.symm h]
  have h2 (z) : (∑' a, p a z) = w z := by
    rw [tsum_eq_single (choose z)]
    · simp [p]
    · intro a h
      simp [p,Ne.symm h]
  have he := tsum_le_tsum fun a => hf a _ (hp a)
  rw [ENNReal.tsum_mul_right, ← esum, ← esum] at he
  have hw' : (fun z => ∑' a, p a z) = w := funext h2
  simp only [h1] at he
  refine he.trans_eq ?_
  exact congrArg (fun v => expect v * B) hw'

theorem swap_coordinate (i : Endpoint) (f : Bank → ℝ≥0∞) :
    mean f = mean fun v => mean fun u => f (Function.update v i u) := by
  classical
  let s : Bank × Word → Bank × Word := fun z => (Function.update z.1 i z.2,z.1 i)
  have h : Function.Involutive s := fun ⟨v,u⟩ => by simp [s]
  have e := swap_mean h.toPerm (fun z => f z.1)
  simp only [const] at e
  exact e

end BonsaiProof.Compression.Lite.Disclosure
