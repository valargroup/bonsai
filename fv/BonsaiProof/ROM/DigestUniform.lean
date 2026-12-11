import BonsaiProof.Scheme.Revealed
import BonsaiProof.ROM.AcceptanceProbability

/-!
# The position and FORS indices of a uniform digest

A uniform 64-byte digest has a uniform position among `2^32` and eighteen uniform FORS indices
below `2^10`.

The position and the FORS indices are the first 212 bits of the digest: bytes 0 to 25 and the high
four bits of byte 26.

- `digestSig_eq_iff`: two digests have the same value of `digestSig` exactly when they agree on
  bytes 0 to 25 and on the high four bits of byte 26.
- `digestSig_surjective`: every position and every eighteen FORS indices are those of some digest.
- `card_filter_digestSig_eq`: each value of `digestSig` has exactly `2^300` digests.
- `prEvent_digestSig_eq`: a uniform digest has each value of `digestSig` with probability
  `2^(-212)`.
-/

open OracleComp ENNReal

namespace BonsaiProof.ROM

open BonsaiSpec.Scheme BonsaiProof.Scheme BonsaiProof.Numerics.ForsCoverage

/-! ## Equal bit fields -/

/-- Two byte strings have the same bits `[s, s + n)` as a number exactly when they have the same
bit at each of these indices. -/
theorem bits_eq_bits_iff (d d' : Bytes) (s n : ℕ) :
    bits d s n = bits d' s n ↔ ∀ i < n, bit d (s + i) = bit d' (s + i) := by
  induction n with
  | zero => simp [bits_zero]
  | succ n ih =>
    rw [bits_succ, bits_succ]
    have h1 := bit_lt d (s + n)
    have h2 := bit_lt d' (s + n)
    constructor
    · intro h i hi
      have ha : bits d s n = bits d' s n := by omega
      have hb : bit d (s + n) = bit d' (s + n) := by omega
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
      · exact ih.mp ha i hi
      · exact hb
    · intro h
      rw [ih.mpr fun i hi => h i (Nat.lt_succ_of_lt hi), h n (Nat.lt_succ_self n)]

/-- Two digests have the same position and FORS indices exactly when their first 212 bits are
equal. -/
theorem digestSig_eq_iff_bit (D D' : Vector UInt8 64) :
    digestSig D = digestSig D' ↔ ∀ i < 212, bit D.toArray i = bit D'.toArray i := by
  have hJ : (positionJ D).toNat = (positionJ D').toNat ↔
      ∀ i < 32, bit D.toArray (180 + i) = bit D'.toArray (180 + i) := by
    rw [AcceptanceProbability.positionJ_toNat, AcceptanceProbability.positionJ_toNat,
      bits_eq_bits_iff]
  have hI : ∀ t : Fin 18, (forsIndices D)[t] = (forsIndices D')[t] ↔
      ∀ i < 10, bit D.toArray (10 * t.val + i) = bit D'.toArray (10 * t.val + i) := by
    intro t
    simp only [forsIndices, forsHeight, Fin.getElem_fin, Vector.getElem_ofFn]
    exact bits_eq_bits_iff _ _ _ _
  unfold digestSig
  rw [Prod.mk.injEq, Fin.mk.injEq, hJ, funext_iff]
  simp only [Fin.mk.injEq, hI]
  constructor
  · rintro ⟨h1, h2⟩ i hi
    by_cases h : i < 180
    · have h3 := h2 ⟨i / 10, by omega⟩ (i % 10) (Nat.mod_lt _ (by decide))
      rwa [Nat.div_add_mod] at h3
    · have h3 := h1 (i - 180) (by omega)
      rwa [show 180 + (i - 180) = i by omega] at h3
  · intro h
    exact ⟨fun i hi => h _ (by omega), fun t i hi => h _ (by omega)⟩

/-- Two numbers below 256 with the same eight bits are equal. -/
private theorem eq_of_bits_eq {x y : ℕ} (hx : x < 256) (hy : y < 256)
    (h : ∀ b < 8, x / 2 ^ (7 - b) % 2 = y / 2 ^ (7 - b) % 2) : x = y := by
  have h0 := h 0 (by decide)
  have h1 := h 1 (by decide)
  have h2 := h 2 (by decide)
  have h3 := h 3 (by decide)
  have h4 := h 4 (by decide)
  have h5 := h 5 (by decide)
  have h6 := h 6 (by decide)
  have h7 := h 7 (by decide)
  simp only [Nat.reduceSub, Nat.reducePow, Nat.div_one] at h0 h1 h2 h3 h4 h5 h6 h7
  omega

/-- Two numbers below 256 have the same high four bits exactly when their quotients by 16 are
equal. -/
private theorem high4_eq_iff {x y : ℕ} (hx : x < 256) (hy : y < 256) :
    (∀ b < 4, x / 2 ^ (7 - b) % 2 = y / 2 ^ (7 - b) % 2) ↔ x / 16 = y / 16 := by
  constructor
  · intro h
    have h0 := h 0 (by decide)
    have h1 := h 1 (by decide)
    have h2 := h 2 (by decide)
    have h3 := h 3 (by decide)
    simp only [Nat.reduceSub, Nat.reducePow] at h0 h1 h2 h3
    omega
  · intro h b hb
    interval_cases b <;> simp only [Nat.reduceSub, Nat.reducePow] <;> omega

/-- **The fibers of `digestSig`.** Two digests have the same position and FORS indices exactly
when they agree on bytes 0 to 25 and on the high four bits of byte 26. -/
theorem digestSig_eq_iff (D D' : Vector UInt8 64) :
    digestSig D = digestSig D' ↔
      (∀ j : Fin 64, j.val < 26 → D[j.val] = D'[j.val]) ∧
        D[26].toNat / 16 = D'[26].toNat / 16 := by
  rw [digestSig_eq_iff_bit]
  constructor
  · intro h
    refine ⟨fun j hj => ?_, ?_⟩
    · refine UInt8.toNat_inj.mp (eq_of_bits_eq D[j.val].toNat_lt D'[j.val].toNat_lt fun b hb => ?_)
      have hb' := h (8 * j.val + b) (by omega)
      rwa [AcceptanceProbability.bitAt D j.val b j.isLt hb,
        AcceptanceProbability.bitAt D' j.val b j.isLt hb] at hb'
    · refine (high4_eq_iff D[26].toNat_lt D'[26].toNat_lt).mp fun b hb => ?_
      have hb' := h (8 * 26 + b) (by omega)
      rwa [AcceptanceProbability.bitAt D 26 b (by decide) (by omega),
        AcceptanceProbability.bitAt D' 26 b (by decide) (by omega)] at hb'
  · rintro ⟨h1, h2⟩ i hi
    have hj : i / 8 < 64 := by omega
    have hb : i % 8 < 8 := Nat.mod_lt _ (by decide)
    rw [← Nat.div_add_mod i 8, AcceptanceProbability.bitAt D _ _ hj hb,
      AcceptanceProbability.bitAt D' _ _ hj hb]
    by_cases h : i / 8 < 26
    · rw [h1 ⟨i / 8, hj⟩ h]
    · have e : i / 8 = 26 := by omega
      simp only [e]
      exact (high4_eq_iff D[26].toNat_lt D'[26].toNat_lt).mpr h2 (i % 8) (by omega)

/-! ## The size of a fiber -/

/-- 16 bytes have given high four bits. -/
private theorem card_byte_high4 : ∀ c : Fin 16,
    (Finset.univ.filter fun b : UInt8 => b.toNat / 16 = c.val).card = 16 := by
  decide +kernel

/-- The bytes allowed at index `i` of a digest with the position and FORS indices of `D₀`: bytes
0 to 25 are those of `D₀`, byte 26 has the high four bits of that of `D₀`, and every other byte
is free. -/
def fiberSets (D₀ : Vector UInt8 64) (i : Fin 64) : Finset UInt8 :=
  if h : i.val < 26 then {D₀[i.val]}
  else if i.val = 26 then Finset.univ.filter fun b : UInt8 => b.toNat / 16 = D₀[26].toNat / 16
  else Finset.univ

/-- The number of bytes allowed at each index. -/
theorem card_fiberSets (D₀ : Vector UInt8 64) (i : Fin 64) : (fiberSets D₀ i).card =
    if i.val < 26 then 1 else if i.val = 26 then 16 else 256 := by
  unfold fiberSets
  split_ifs
  · exact Finset.card_singleton _
  · have h := D₀[26].toNat_lt
    exact card_byte_high4 ⟨D₀[26].toNat / 16, by omega⟩
  · rw [Finset.card_univ, ← FinEnum.card_eq_fintypeCard, FinEnum.card_UInt8]
    rfl

/-- The digests with the position and FORS indices of `D₀` are a product of sets of bytes. -/
theorem filter_digestSig_eq (D₀ : Vector UInt8 64) :
    (Finset.univ.filter fun D : Vector UInt8 64 => digestSig D = digestSig D₀) =
      (Fintype.piFinset (fiberSets D₀)).map (arrayVectorEquivFin UInt8 64).symm.toEmbedding := by
  ext D
  rw [Finset.mem_map_equiv, Equiv.symm_symm, Fintype.mem_piFinset]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [digestSig_eq_iff]
  have e : ∀ i : Fin 64, arrayVectorEquivFin UInt8 64 D i = D[i.val] := fun _ => rfl
  constructor
  · rintro ⟨h1, h2⟩ i
    rw [e]
    unfold fiberSets
    split_ifs with e1 e2
    · exact Finset.mem_singleton.mpr (h1 i e1)
    · obtain rfl : i = 26 := Fin.ext e2
      simpa using h2
    · exact Finset.mem_univ _
  · intro hf
    refine ⟨fun j hj => ?_, ?_⟩
    · have h := hf j
      rw [e] at h
      simpa only [fiberSets, hj, ↓reduceDIte, Finset.mem_singleton] using h
    · have h := hf 26
      rw [e] at h
      simpa [fiberSets] using h

/-- The digests with the position and FORS indices of `D₀` number `2^300`. -/
theorem card_filter_digestSig_digestSig (D₀ : Vector UInt8 64) :
    (Finset.univ.filter fun D : Vector UInt8 64 => digestSig D = digestSig D₀).card = 2 ^ 300 := by
  rw [filter_digestSig_eq, Finset.card_map, Fintype.card_piFinset]
  simp only [card_fiberSets]
  decide +kernel

/-! ## Every value is taken -/

/-- A digest with the bytes 0 to 25 `x.1` and the high four bits `x.2` of byte 26. Its other bits
are zero. -/
def digestOfPrefix (x : (Fin 26 → UInt8) × Fin 16) : Vector UInt8 64 :=
  Vector.ofFn fun i : Fin 64 =>
    if h : i.val < 26 then x.1 ⟨i.val, h⟩
    else if i.val = 26 then UInt8.ofNat (16 * x.2.val) else 0

/-- Bytes 0 to 25 of `digestOfPrefix x` are `x.1`. -/
theorem getElem_digestOfPrefix (x : (Fin 26 → UInt8) × Fin 16) (j : ℕ) (hj : j < 26) :
    (digestOfPrefix x)[j] = x.1 ⟨j, hj⟩ := by
  simp [digestOfPrefix, hj]

/-- The high four bits of byte 26 of `digestOfPrefix x` are `x.2`. -/
theorem getElem_digestOfPrefix_high4 (x : (Fin 26 → UInt8) × Fin 16) :
    (digestOfPrefix x)[26].toNat / 16 = x.2.val := by
  have h := x.2.isLt
  simp only [digestOfPrefix, Vector.getElem_ofFn, Nat.lt_irrefl, ↓reduceDIte, ↓reduceIte,
    UInt8.toNat_ofNat']
  omega

/-- Distinct first 212 bits give distinct positions or FORS indices. -/
theorem digestSig_digestOfPrefix_injective :
    Function.Injective fun x : (Fin 26 → UInt8) × Fin 16 => digestSig (digestOfPrefix x) := by
  intro x y h
  obtain ⟨h1, h2⟩ := (digestSig_eq_iff _ _).mp h
  refine Prod.ext (funext fun j => ?_) (Fin.ext ?_)
  · have h3 := h1 ⟨j.val, by omega⟩ j.isLt
    rwa [getElem_digestOfPrefix x j.val j.isLt, getElem_digestOfPrefix y j.val j.isLt] at h3
  · rwa [getElem_digestOfPrefix_high4, getElem_digestOfPrefix_high4] at h2

/-- There are `2^512` digests. -/
theorem card_digest : Fintype.card (Vector UInt8 64) = 2 ^ 300 * 2 ^ 212 := by
  rw [Fintype.card_arrayVector, ← FinEnum.card_eq_fintypeCard, FinEnum.card_UInt8, ← pow_mul,
    ← pow_add]

/-- There are `2^212` values of `digestSig`. -/
theorem card_digestSig :
    Fintype.card (Sig (Fin (2 ^ 32)) 18 (2 ^ forsHeight)) = 2 ^ 212 := by
  rw [card_sig, Fintype.card_fin, forsHeight, ← pow_mul, ← pow_add]

/-- **Every position and every eighteen FORS indices are those of some digest.** The `2^212`
choices of the first 212 bits give distinct values, and there are `2^212` values. -/
theorem digestSig_surjective : Function.Surjective digestSig := by
  have hcard : Fintype.card ((Fin 26 → UInt8) × Fin 16) =
      Fintype.card (Sig (Fin (2 ^ 32)) 18 (2 ^ forsHeight)) := by
    rw [card_digestSig, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
      ← FinEnum.card_eq_fintypeCard, FinEnum.card_UInt8, ← pow_mul, show (16 : ℕ) = 2 ^ 4 from rfl,
      ← pow_add]
  have hbij := (Fintype.bijective_iff_injective_and_card _).mpr
    ⟨digestSig_digestOfPrefix_injective, hcard⟩
  intro a
  obtain ⟨x, hx⟩ := hbij.2 a
  exact ⟨digestOfPrefix x, hx⟩

/-- **Each value of `digestSig` has exactly `2^300` digests.** -/
theorem card_filter_digestSig_eq (a : Sig (Fin (2 ^ 32)) 18 (2 ^ forsHeight)) :
    (Finset.univ.filter fun D : Vector UInt8 64 => digestSig D = a).card = 2 ^ 300 := by
  obtain ⟨D₀, rfl⟩ := digestSig_surjective a
  exact card_filter_digestSig_digestSig D₀

/-! ## The probability -/

/-- **The position and FORS indices of a uniform digest are uniform.** A uniform 64-byte digest
has each value of `digestSig` (a position among `2^32` and eighteen indices below `2^10`: the
first 212 bits) with probability `2^-212`. -/
theorem prEvent_digestSig_eq (a : Sig (Fin (2 ^ 32)) 18 (2 ^ forsHeight)) :
    Pr{let D ← ($ᵗ Vector UInt8 64 : ProbComp (Vector UInt8 64))}[digestSig D = a] =
      1 / 2 ^ 212 := by
  rw [SampleableType.prEvent_uniformSample, card_filter_digestSig_eq, card_digest,
    Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat]
  calc (2 ^ 300 : ℝ≥0∞) / (2 ^ 300 * 2 ^ 212) = 2 ^ 300 * 1 / (2 ^ 300 * 2 ^ 212) := by
        rw [mul_one]
    _ = 1 / 2 ^ 212 := ENNReal.mul_div_mul_left _ _ (by positivity) (by simp)

end BonsaiProof.ROM
