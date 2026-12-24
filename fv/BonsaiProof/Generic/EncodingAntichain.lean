import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Antichain

/-!
# Encoding antichain (L1)

Distinct encoded messages have a strictly smaller digit somewhere (parametric).

Source: lemma L1 of `fv/sphincs-roadmap.typ`: for `M ≠ M'` with encodings `B, B'` there is an `i`
with `b'_i < b_i`.

The parametric form (`l1_of_antichain`, `l1_iff`) holds for any encoding whose image is an
antichain for the componentwise order and which is injective. The fixed-sum form
(`exists_lt_of_sum_eq` and its variants) is the property that WOTS+C uses in place of a checksum:
digit vectors with one digit sum are pairwise incomparable. It is stated for vectors
`ι → ℕ`, for vectors `ι → Fin w`, and for lists of digits.
-/

namespace BonsaiProof.Generic.EncodingAntichain

open Finset

/-! ## The parametric lemma -/

section Parametric

variable {M ι α : Type*} [LinearOrder α]

/-- The property of L1: for distinct messages `m ≠ m'`, the encoding of `m'` has a strictly
smaller digit than the encoding of `m` at some position. -/
def L1Property (enc : M → ι → α) : Prop :=
  ∀ m m', m ≠ m' → ∃ i, enc m' i < enc m i

/-- L1 (parametric): an injective encoding whose image is an antichain for the componentwise
order has the property of L1. -/
theorem l1_of_antichain (enc : M → ι → α) (hinj : Function.Injective enc)
    (hanti : IsAntichain (· ≤ ·) (Set.range enc)) : L1Property enc := by
  intro m m' hne
  have hle : ¬ enc m ≤ enc m' :=
    hanti (Set.mem_range_self m) (Set.mem_range_self m') (fun h => hne (hinj h))
  simp only [Pi.le_def, not_forall, not_le] at hle
  exact hle

/-- L1 (parametric), converse: the property of L1 holds exactly when the encoding is injective
and its image is an antichain for the componentwise order. -/
theorem l1_iff (enc : M → ι → α) :
    L1Property enc ↔ Function.Injective enc ∧ IsAntichain (· ≤ ·) (Set.range enc) := by
  refine ⟨fun h => ⟨?_, ?_⟩, fun h => l1_of_antichain enc h.1 h.2⟩
  · intro m m' heq
    by_contra hne
    obtain ⟨i, hi⟩ := h m m' hne
    rw [heq] at hi
    exact lt_irrefl _ hi
  · rintro _ ⟨m, rfl⟩ _ ⟨m', rfl⟩ hne hle
    obtain ⟨i, hi⟩ := h m m' (fun h' => hne (h' ▸ rfl))
    exact not_le.mpr hi (hle i)

end Parametric

/-! ## Fixed digit sum -/

section FixedSum

variable {ι : Type*} [Fintype ι]

/-- Two digit vectors with the same digit sum that are componentwise `≤` are equal. -/
theorem eq_of_le_of_sum_eq {x y : ι → ℕ} (hle : x ≤ y) (hsum : ∑ i, x i = ∑ i, y i) :
    x = y := by
  funext i
  exact (Finset.sum_eq_sum_iff_of_le (fun j _ => hle j)).mp hsum i (Finset.mem_univ i)

/-- The digit vectors with digit sum `s` form an antichain for the componentwise order. -/
theorem isAntichain_sum_eq (s : ℕ) : IsAntichain (· ≤ ·) {x : ι → ℕ | ∑ i, x i = s} := by
  intro x hx y hy hne hle
  exact hne (eq_of_le_of_sum_eq hle (hx.trans hy.symm))

/-- Distinct digit vectors with the same digit sum: the second has a strictly smaller digit
than the first somewhere. -/
theorem exists_lt_of_sum_eq {x y : ι → ℕ} (hne : x ≠ y) (hsum : ∑ i, x i = ∑ i, y i) :
    ∃ i, y i < x i := by
  by_contra h
  simp only [not_exists, not_lt] at h
  exact hne (eq_of_le_of_sum_eq h hsum)

/-- `exists_lt_of_sum_eq` for digits in `Fin w`, with the digit sum taken in `ℕ`. -/
theorem exists_lt_of_sum_eq_fin {w : ℕ} {x y : ι → Fin w} (hne : x ≠ y)
    (hsum : ∑ i, (x i : ℕ) = ∑ i, (y i : ℕ)) : ∃ i, y i < x i := by
  have hne' : (fun i => (x i : ℕ)) ≠ (fun i => (y i : ℕ)) := by
    intro h
    exact hne (funext fun i => Fin.ext (congrFun h i))
  obtain ⟨i, hi⟩ := exists_lt_of_sum_eq hne' hsum
  exact ⟨i, hi⟩

/-- L1 for a fixed-sum encoding into `ι → ℕ`: an injective encoding whose every value has digit
sum `s` has the property of L1. -/
theorem l1_of_sum_eq {M : Type*} (enc : M → ι → ℕ) (hinj : Function.Injective enc) (s : ℕ)
    (hsum : ∀ m, ∑ i, enc m i = s) : L1Property enc := fun m m' hne =>
  exists_lt_of_sum_eq (fun h => hne (hinj h)) ((hsum m).trans (hsum m').symm)

/-- L1 for a fixed-sum encoding into `ι → Fin w`, with the digit sum taken in `ℕ`. -/
theorem l1_of_sum_eq_fin {M : Type*} {w : ℕ} (enc : M → ι → Fin w)
    (hinj : Function.Injective enc) (s : ℕ) (hsum : ∀ m, ∑ i, (enc m i : ℕ) = s) :
    L1Property enc := fun m m' hne =>
  exists_lt_of_sum_eq_fin (fun h => hne (hinj h)) ((hsum m).trans (hsum m').symm)

end FixedSum

/-! ## Lists of digits -/

/-- Digit lists of one length, where the second has digit sum at most that of the first: if they
differ, the second has a strictly smaller digit somewhere. -/
theorem List.exists_lt_of_sum_le :
    ∀ {l l' : List ℕ}, l.length = l'.length → l'.sum ≤ l.sum → l ≠ l' →
      ∃ (i : ℕ) (hi : i < l.length) (hi' : i < l'.length), l'[i] < l[i]
  | [], [], _, _, hne => absurd rfl hne
  | a :: t, b :: t', hlen, hsum, hne => by
    simp only [List.sum_cons] at hsum
    by_cases hba : b < a
    · exact ⟨0, by simp, by simp, by simpa using hba⟩
    · have ht : t ≠ t' := by
        rintro rfl
        have hab : a ≠ b := fun h => hne (h ▸ rfl)
        omega
      obtain ⟨i, hi, hi', hlt⟩ :=
        List.exists_lt_of_sum_le (by simpa using hlen) (by omega) ht
      exact ⟨i + 1, by simpa using hi, by simpa using hi', by simpa using hlt⟩

/-- Distinct digit lists of one length and one digit sum: the second has a strictly smaller digit
than the first somewhere. -/
theorem List.exists_lt_of_sum_eq {l l' : List ℕ} (hlen : l.length = l'.length)
    (hsum : l.sum = l'.sum) (hne : l ≠ l') :
    ∃ (i : ℕ) (hi : i < l.length) (hi' : i < l'.length), l'[i] < l[i] :=
  List.exists_lt_of_sum_le hlen hsum.ge hne

/-- Distinct digit vectors (`Vector ℕ n`) with one digit sum: the second has a strictly smaller
digit than the first somewhere. -/
theorem Vector.exists_lt_of_sum_eq {n : ℕ} {v v' : Vector ℕ n}
    (hsum : v.toList.sum = v'.toList.sum) (hne : v ≠ v') : ∃ i : Fin n, v'[i] < v[i] := by
  have hne' : v.toList ≠ v'.toList := fun h => hne (Vector.toList_inj.mp h)
  obtain ⟨i, hi, hi', hlt⟩ :=
    List.exists_lt_of_sum_eq (by simp) hsum hne'
  refine ⟨⟨i, by simpa using hi⟩, ?_⟩
  simpa using hlt

end BonsaiProof.Generic.EncodingAntichain
