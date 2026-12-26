import BonsaiProof.Compression.LiteBlocks

/-!
# Uniform averages over finite tables and auxiliary values
-/

open OracleSpec OracleComp ENNReal

namespace BonsaiProof.Compression.Lite.Disclosure

open BonsaiSpec.Scheme BonsaiSpec.Lite BonsaiSpec.Security.Compression
  BonsaiSpec.Security.Notions BonsaiSpec.Security.Lite SchemeGame
  ROM

variable {α β : Type}

noncomputable def mean (f : α → ℝ≥0∞) := ∑' x, (1 / (Nat.card α : ℝ≥0∞)) * f x

theorem draw [SampleableType α] (f : α → ℝ≥0∞) :
    (∑' x, Pr{let u ← ($ᵗ α : ProbComp _)}[u = x] * f x) = mean f := by
  simp only [mean,SampleableType.prEvent_uniformSample_eq_singleton_natCard,one_div]

theorem tables (f : Table → ℝ≥0∞) : avg f = mean f := draw f

theorem mono {f g : α → ℝ≥0∞} (h : ∀ x, f x ≤ g x) : mean f ≤ mean g :=
  tsum_le_tsum fun x => mul_le_mul_right (h x) _

theorem const [Finite α] [Nonempty α] (c : ℝ≥0∞) : mean (fun _ : α => c) = c := by
  let := Fintype.ofFinite α
  rw [mean,tsum_fintype,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.card_eq_fintype_card,
    ← mul_assoc,one_div,ENNReal.mul_inv_cancel (by positivity) (by simp),one_mul]

theorem commute (f : α → β → ℝ≥0∞) :
    mean (fun x => mean (f x)) = mean fun y => mean fun x => f x y := by
  simp only [mean,← ENNReal.tsum_mul_left]
  rw [tsum_comm]
  exact tsum_congr fun _ => tsum_congr fun _ => mul_left_comm _ _ _

theorem swap_mean (e : α × β ≃ α × β) (f : α × β → ℝ≥0∞) :
    mean (fun x => mean fun y => f (x,y)) = mean fun x => mean fun y => f (e (x,y)) := by
  simp only [mean,← ENNReal.tsum_mul_left]
  have h := e.tsum_eq (fun z => 1 / (Nat.card α : ℝ≥0∞) * (1 / (Nat.card β : ℝ≥0∞) * f z))
  rw [← tsum_prod, ← tsum_prod]
  exact h.symm

end BonsaiProof.Compression.Lite.Disclosure
