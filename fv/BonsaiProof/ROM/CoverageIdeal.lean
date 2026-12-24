import BonsaiProof.ROM.AdaptiveCoverage
import BonsaiProof.Scheme.Revealed
import VCVio.OracleComp.Constructions.SampleableType.Measure

/-!
# The ideal coverage under uniform laws is the average of NUM2

The coverage of the ideal experiment of `BonsaiProof/ROM/AdaptiveCoverage.lean` (`avgCov₂`), for
candidates uniform on the signatures of NUM2 and a history uniform on the signatures at live
positions, is the expected covered fraction of `Numerics/ForsCoverage.lean`
(`BonsaiProof.Numerics.ForsCoverage.avgCoveredFraction`).

The declarations of this file are in the namespace `BonsaiProof.ROM.Coverage`.

- `expDraw_uniform`: the expectation under a uniform law on a finite type is the sum over the
  type divided by its cardinality.
- `embDraw emb` is the uniform law on a nonempty finite type, pushed forward along `emb`.
  `expDraw_embDraw` and `prEvent_embDraw` give its expectations and point probabilities, and
  `covProb_embDraw` says that `covProb (embDraw emb) covered r h a` is the number of tuples of
  `r` elements whose extension of the history `h` covers `a`, over the number of tuples.
- `avgCov₂_le_of_live`: for candidates uniform on the signatures of NUM2 and a history uniform on
  the signatures at the positions of an embedding `e` (`liveSig e`), a rational bound on
  `avgCoveredFraction e` is a bound on `avgCov₂`. Regular keys use it with the live positions.
- `digestDraw` is the law of the position and FORS indices of a uniform 64-byte digest, and
  `avgCov_digestDraw_le` is the bound `2^-163` of NUM2 for custody keys in the form of
  `avgCov`, given that this law is uniform: the case of `avgCov₂_le_of_live` in which every
  position is live.
-/

open OracleSpec OracleComp ENNReal BonsaiProof.Scheme BonsaiProof.Numerics.ForsCoverage

namespace BonsaiProof.ROM.Coverage

/-! ## A uniform law on a finite type -/

section Uniform

variable {S : Type} [Fintype S]

/-- The expectation under a law that gives every element of a finite type the same probability is
the sum over the type divided by its cardinality. -/
theorem expDraw_uniform (draw : ProbComp S)
    (hdraw : ∀ a, Pr{let b ← draw}[b = a] = 1 / (Fintype.card S : ℝ≥0∞)) (φ : S → ℝ≥0∞) :
    expDraw draw φ = (∑ a, φ a) / (Fintype.card S : ℝ≥0∞) := by
  rw [expDraw, tsum_fintype]
  simp_rw [hdraw]
  rw [← Finset.mul_sum, one_div, ENNReal.div_eq_inv_mul]

/-- The tuples of `r + 1` elements whose extension of the list `h` satisfies `P`, counted by
their last element. -/
theorem card_filter_ofFn_succ (P : List S → Prop) [DecidablePred P] (r : ℕ) (h : List S) :
    (Finset.univ.filter fun ω : Fin (r + 1) → S => P (List.ofFn ω ++ h)).card =
      ∑ b, (Finset.univ.filter fun ω : Fin r → S => P (List.ofFn ω ++ b :: h)).card := by
  simp only [Finset.card_filter]
  rw [← Fintype.sum_prod_type
    (f := fun p : S × (Fin r → S) => if P (List.ofFn p.2 ++ p.1 :: h) then 1 else 0)]
  refine (Fintype.sum_equiv (Fin.snocEquiv fun _ => S) _ _ fun p => ?_).symm
  have key : List.ofFn (Fin.snocEquiv (fun _ => S) p) ++ h = List.ofFn p.2 ++ p.1 :: h := by
    rw [List.ofFn_succ']
    simp [Fin.snocEquiv]
  simp only [key]

end Uniform

/-! ## The uniform law on the image of a finite type -/

section Live

variable {S Λ : Type} [Fintype Λ]

/-- The uniform law on a nonempty finite type, pushed forward along `emb`. -/
noncomputable def embDraw [Nonempty Λ] (emb : Λ → S) : ProbComp S :=
  have : NeZero (Fintype.card Λ) := ⟨Fintype.card_ne_zero⟩
  (fun i => emb ((Fintype.equivFin Λ).symm i)) <$>
    ($ᵗ Fin (Fintype.card Λ) : ProbComp (Fin (Fintype.card Λ)))

/-- The expectation under `embDraw emb` is the average over the finite type. -/
theorem expDraw_embDraw [Nonempty Λ] (emb : Λ → S) (φ : S → ℝ≥0∞) :
    expDraw (embDraw emb) φ = (∑ b, φ (emb b)) / (Fintype.card Λ : ℝ≥0∞) := by
  have : NeZero (Fintype.card Λ) := ⟨Fintype.card_ne_zero⟩
  rw [expDraw, embDraw, tsum_prEvent_map_mul, tsum_fintype]
  have h : ∀ i : Fin (Fintype.card Λ),
      Pr{let y ← ($ᵗ Fin (Fintype.card Λ) : ProbComp (Fin (Fintype.card Λ)))}[y = i] =
        (Fintype.card Λ : ℝ≥0∞)⁻¹ := fun i => by
    rw [SampleableType.prEvent_uniformSample]
    simp [Finset.filter_eq']
  simp_rw [h]
  rw [← Finset.mul_sum, ENNReal.div_eq_inv_mul]
  congr 1
  exact Fintype.sum_equiv (Fintype.equivFin Λ).symm _ _ fun _ => rfl

/-- The probability of one value under `embDraw emb`, for an injective `emb`. -/
theorem prEvent_embDraw [Nonempty Λ] {emb : Λ → S} (hemb : Function.Injective emb) (b : Λ) :
    Pr{let y ← embDraw emb}[y = emb b] = 1 / (Fintype.card Λ : ℝ≥0∞) := by
  classical
  have h := expDraw_embDraw emb fun a => if a = emb b then 1 else 0
  rw [expDraw, tsum_eq_single (emb b) fun a ha => by simp [ha]] at h
  simpa [hemb.eq_iff] using h

/-- A value outside the range of `emb` has probability zero under `embDraw emb`. -/
theorem prEvent_embDraw_of_not_mem [Nonempty Λ] {emb : Λ → S} {a : S} (ha : ∀ b, emb b ≠ a) :
    Pr{let y ← embDraw emb}[y = a] = 0 := by
  classical
  have h := expDraw_embDraw emb fun a' => if a' = a then 1 else 0
  rw [expDraw, tsum_eq_single a fun a' ha' => by simp [ha']] at h
  simpa [ha] using h

variable (covered : List S → S → Prop) [∀ h, DecidablePred (covered h)]

theorem covProb_embDraw [Nonempty Λ] (emb : Λ → S) (r : ℕ) (h : List Λ) (a : S) :
    covProb (embDraw emb) covered r (h.map emb) a =
      ((Finset.univ.filter fun ω : Fin r → Λ =>
          covered ((List.ofFn ω ++ h).map emb) a).card : ℝ≥0∞) /
        (Fintype.card Λ : ℝ≥0∞) ^ r := by
  induction r generalizing h with
  | zero =>
    rw [covProb_zero]
    by_cases hc : covered (h.map emb) a <;> simp [hc]
  | succ r ih =>
    rw [covProb_succ, expDraw_embDraw]
    simp_rw [← List.map_cons, ih]
    rw [card_filter_ofFn_succ (fun l => covered (l.map emb) a), Nat.cast_sum]
    simp_rw [div_eq_mul_inv]
    rw [← Finset.sum_mul, mul_assoc, pow_succ,
      ENNReal.mul_inv (Or.inr (ENNReal.natCast_ne_top _)) (Or.inl (by finiteness))]

end Live

/-! ## The signatures of NUM2 -/

section Num2

variable {Pos Live : Type} {k m : ℕ}

/-- A bound by a ratio of natural numbers on a ratio of natural numbers with a positive
denominator, moved from the rationals to the extended nonnegative reals. -/
theorem natCast_div_le_of_rat {A B N D : ℕ} (hB : 0 < B) (hD : 0 < D)
    (h : (A : ℚ) / B ≤ (N : ℚ) / D) : (A : ℝ≥0∞) / B ≤ (N : ℝ≥0∞) / D := by
  have hnat : A * D ≤ N * B := by
    rw [div_le_div_iff₀ (by exact_mod_cast hB) (by exact_mod_cast hD)] at h
    exact_mod_cast h
  rw [ENNReal.div_le_iff (by exact_mod_cast hB.ne') (ENNReal.natCast_ne_top _), mul_comm,
    ← mul_div_assoc, ENNReal.le_div_iff_mul_le (Or.inl (by exact_mod_cast hD.ne'))
      (Or.inl (ENNReal.natCast_ne_top _))]
  rw [mul_comm N B] at hnat
  exact_mod_cast hnat

/-- A signature at a live position, as a signature. -/
def liveSig (e : Live ↪ Pos) (b : Live × (Fin k → Fin m)) : Sig Pos k m := (e b.1, b.2)

/-- With every position live, a signature is itself. -/
theorem liveSig_refl (b : Sig Pos k m) : liveSig (Function.Embedding.refl Pos) b = b := rfl

theorem liveSig_injective (e : Live ↪ Pos) :
    Function.Injective (liveSig e : Live × (Fin k → Fin m) → Sig Pos k m) := by
  rintro ⟨a, b⟩ ⟨a', b'⟩ h
  obtain ⟨h1, h2⟩ := Prod.mk.inj h
  exact Prod.ext (e.injective h1) h2

/-- **NUM2 with live positions as the ideal coverage.** For candidates uniform on all signatures
and a history uniform on the signatures at live positions, a rational bound on
`avgCoveredFraction` is a bound on the ideal coverage. -/
theorem avgCov₂_le_of_live [Fintype Pos] [DecidableEq Pos] [Fintype Live]
    [Nonempty (Live × (Fin k → Fin m))] (e : Live ↪ Pos)
    (drawC : ProbComp (Sig Pos k m))
    (hdraw : ∀ a, Pr{let b ← drawC}[b = a] = 1 / (Fintype.card (Sig Pos k m) : ℝ≥0∞))
    (n : ℕ) {N D : ℕ} (hD : 0 < D) (hle : avgCoveredFraction e k m n ≤ (N : ℚ) / D) :
    avgCov₂ drawC (embDraw (liveSig e)) Covered n [] ≤ (N : ℝ≥0∞) / D := by
  have hΛ : 0 < Fintype.card (Live × (Fin k → Fin m)) := Fintype.card_pos
  have hS : 0 < Fintype.card (Sig Pos k m) :=
    Fintype.card_pos_iff.mpr ⟨liveSig e (Classical.arbitrary _)⟩
  have hcomm : ∑ a : Sig Pos k m, (Finset.univ.filter fun ω : Fin n → Live × (Fin k → Fin m) =>
        Covered ((List.ofFn ω).map (liveSig e)) a).card =
      ∑ ω : Fin n → Live × (Fin k → Fin m), (Finset.univ.filter fun a : Sig Pos k m =>
        Covered ((List.ofFn ω).map (liveSig e)) a).card := by
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  have hcov : ∀ a : Sig Pos k m, covProb (embDraw (liveSig e)) Covered n [] a =
      ((Finset.univ.filter fun ω : Fin n → Live × (Fin k → Fin m) =>
        Covered ((List.ofFn ω).map (liveSig e)) a).card : ℝ≥0∞) /
        (Fintype.card (Live × (Fin k → Fin m)) : ℝ≥0∞) ^ n := fun a => by
    simpa using covProb_embDraw Covered (liveSig e) n [] a
  have hleft : avgCov₂ drawC (embDraw (liveSig e)) Covered n [] =
      ((∑ ω : Fin n → Live × (Fin k → Fin m), (Finset.univ.filter fun a : Sig Pos k m =>
        Covered ((List.ofFn ω).map (liveSig e)) a).card : ℕ) : ℝ≥0∞) /
        ((Fintype.card (Live × (Fin k → Fin m)) ^ n * Fintype.card (Sig Pos k m) : ℕ) :
          ℝ≥0∞) := by
    rw [avgCov₂, expDraw_uniform drawC hdraw]
    simp_rw [hcov]
    rw [← hcomm, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow]
    simp_rw [div_eq_mul_inv]
    rw [← Finset.sum_mul, mul_assoc,
      ENNReal.mul_inv (Or.inr (ENNReal.natCast_ne_top _)) (Or.inl (by finiteness))]
  have hH : ∀ ω : Fin n → Live × (Fin k → Fin m),
      toHistory e ω = (List.ofFn ω).map (liveSig e) := fun ω => by
    rw [List.map_ofFn]
    rfl
  have hright : avgCoveredFraction e k m n =
      ((∑ ω : Fin n → Live × (Fin k → Fin m), (Finset.univ.filter fun a : Sig Pos k m =>
        Covered ((List.ofFn ω).map (liveSig e)) a).card : ℕ) : ℚ) /
        ((Fintype.card (Live × (Fin k → Fin m)) ^ n * Fintype.card (Sig Pos k m) : ℕ) : ℚ) := by
    rw [avgCoveredFraction]
    simp_rw [hH, coveredFraction]
    rw [← Finset.sum_div, div_div, Fintype.card_fun, Fintype.card_fin]
    push_cast
    rw [mul_comm]
  rw [hleft]
  rw [hright] at hle
  exact natCast_div_le_of_rat (Nat.mul_pos (Nat.pow_pos hΛ) hS) hD hle

end Num2

/-! ## The digests of Bonsai -/

/-- The law of the position and FORS indices of a uniform 64-byte digest. -/
noncomputable def digestDraw :
    ProbComp (Sig (Fin (2 ^ 32)) 18 (2 ^ BonsaiSpec.Scheme.forsHeight)) :=
  digestSig <$> ($ᵗ Vector UInt8 64 : ProbComp (Vector UInt8 64))

/-- There are `2^212` pairs of a position among `2^32` and eighteen FORS indices below `2^10`. -/
theorem card_sig_digest :
    Fintype.card (Sig (Fin (2 ^ 32)) 18 (2 ^ BonsaiSpec.Scheme.forsHeight)) = 2 ^ 212 := by
  rw [card_sig, Fintype.card_fin]
  norm_num [BonsaiSpec.Scheme.forsHeight]

/-- A finer dyadic bound from the exact NUM2 fraction for custody keys. -/
theorem avgCov_digestDraw_le_fine
    (hunif : ∀ a : Sig (Fin (2 ^ 32)) 18 (2 ^ BonsaiSpec.Scheme.forsHeight),
      Pr{let D ← ($ᵗ Vector UInt8 64 : ProbComp (Vector UInt8 64))}[digestSig D = a] =
        1 / 2 ^ 212)
    {n : ℕ} (hn : n ≤ 2 ^ 28) :
    avgCov digestDraw Covered n [] ≤ 3 / 2 ^ 165 := by
  have hdraw : ∀ a, Pr{let b ← digestDraw}[b = a] =
      1 / (Fintype.card (Sig (Fin (2 ^ 32)) 18 (2 ^ BonsaiSpec.Scheme.forsHeight)) : ℝ≥0∞) := by
    intro a
    rw [card_sig_digest, Nat.cast_pow, Nat.cast_ofNat, ← hunif a, digestDraw, prEvent_map]
  -- every position is live: the history has the law of the candidates
  have hsame : ∀ a, Pr{let b ← digestDraw}[b = a] =
      Pr{let b ← embDraw (liveSig (Function.Embedding.refl (Fin (2 ^ 32)))
        (k := 18) (m := 2 ^ BonsaiSpec.Scheme.forsHeight))}[b = a] := fun a => by
    have h := prEvent_embDraw (liveSig_injective (Function.Embedding.refl (Fin (2 ^ 32)))
      (k := 18) (m := 2 ^ BonsaiSpec.Scheme.forsHeight)) a
    rw [liveSig_refl] at h
    rw [hdraw a, h]
  have hnum : avgCoveredFraction (Function.Embedding.refl (Fin (2 ^ 32))) 18
      (2 ^ BonsaiSpec.Scheme.forsHeight) n ≤ ((3 : ℕ) : ℚ) / ((2 ^ 165 : ℕ) : ℚ) := by
    rw [Nat.cast_ofNat, Nat.cast_pow, Nat.cast_ofNat]
    refine (avgCoveredFraction_le _ n (by norm_num) (by norm_num)
      (by rw [Fintype.card_fin _]; norm_num)).trans ?_
    rw [Fintype.card_fin]
    refine (coverageBound_mono _ _ _ _ hn).trans ?_
    change coverageBound 18 (2 ^ 10) _ _ _ ≤ _
    rw [coverageBound_custody_eq]
    norm_num
  have h := avgCov₂_le_of_live (Function.Embedding.refl (Fin (2 ^ 32))) digestDraw hdraw n
    (Nat.pow_pos (by norm_num)) hnum
  rw [Nat.cast_ofNat, Nat.cast_pow, Nat.cast_ofNat] at h
  refine le_of_eq_of_le (expDraw_congr fun a => covProb_congr hsame n [] a) h

/-- NUM2 in the form of `avgCov`, custody keys: given that the position and indices of a uniform
digest are uniform, the ideal coverage with `n ≤ 2^28` signatures is at most `2^-163`. -/
theorem avgCov_digestDraw_le
    (hunif : ∀ a : Sig (Fin (2 ^ 32)) 18 (2 ^ BonsaiSpec.Scheme.forsHeight),
      Pr{let D ← ($ᵗ Vector UInt8 64 : ProbComp (Vector UInt8 64))}[digestSig D = a] =
        1 / 2 ^ 212)
    {n : ℕ} (hn : n ≤ 2 ^ 28) :
    avgCov digestDraw Covered n [] ≤ 1 / 2 ^ 163 := by
  refine (avgCov_digestDraw_le_fine hunif hn).trans ?_
  rw [ENNReal.div_le_iff (by norm_num) (by simp), mul_comm, mul_one_div,
    ENNReal.le_div_iff_mul_le (.inl (by positivity)) (.inl (by simp))]
  norm_num

end BonsaiProof.ROM.Coverage
