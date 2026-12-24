import BonsaiProof.Scheme.WotsCAntichain
import BonsaiProof.Scheme.Sizes
import BonsaiProof.Numerics.FinishConstants
import BonsaiSpec.Scheme.Digest
import VCVio.OracleComp.Constructions.SampleableType.Measure

/-!
# The acceptance probabilities of the counter searches

The probability lemmas PROB4 and PROB2 for uniform samples: a uniform digit hash qualifies with
the probability of NUM1, and a search of `2^32` independent uniform candidates is exhausted with
the probabilities of NUM3.

The statements are about uniform samples (`$ᵗ α` of VCVio) and their arithmetic in `ℝ≥0∞`. They
mention no oracle. PROB4 is the acceptance probability of one counter of a one-time key, and
PROB2 is the probability that a counter search rejects all of its `2^32` candidates.

* **PROB4** (`prEvent_qualifies`): a uniform 20-byte digit hash qualifies (leading bit zero and
  digit sum 232) with probability exactly `|S_{53,8,232}| / 2^160`, the number
  `BonsaiProof.Numerics.WotsCAcceptance.acceptProb 53 8 232` (`prEvent_qualifies_eq_ofReal`).
  `otsMiss` is the probability that it does not qualify, `1 - acceptProb 53 8 232`
  (`prEvent_not_qualifies`).
* **PROB2, in the abstract** (`prEvent_forall_uniformSample`): `n` independent uniform draws all
  miss a set with probability `m^n`, where `m` is the probability that one draw misses it.
* **PROB2, the constants** (`otsMiss_pow_le`, `randomizerMiss_pow_le`): the bounds of
  `BonsaiProof.Numerics.FinishConstants` in `ℝ≥0∞`, `otsMiss^(2^32) ≤ 1 / 2^1496504` and
  `randomizerMiss^(2^32) ≤ 1 / 2^12098499`, with the union bounds `card_mul_otsMiss_pow_le` and
  `card_mul_randomizerMiss_pow_le`.
* **The randomizer candidates of a regular key** (`prEvent_isLive_positionJ`): the position of a
  uniform 64-byte digest is live with probability exactly `2^(-9)`, so a candidate is rejected
  with probability `randomizerMiss = 1 - 2^(-9)` (`prEvent_not_acceptsPosition_regular`). A
  custody key accepts every position (`acceptsPosition_custody`).

The file does not import the oracle declaration: the samples are VCVio's `ProbComp`.
-/

open OracleComp ENNReal

namespace BonsaiProof.ROM.AcceptanceProbability

open BonsaiSpec.Scheme BonsaiProof.Scheme BonsaiProof.Numerics

/-! ## Uniform samples -/

/-- A decidable event of a uniform sample has probability the number of elements that satisfy it
over the number of elements, with `Nat.card` on both sides. -/
theorem prEvent_uniformSample_natCard {α : Type} [SampleableType α] (p : α → Prop)
    [DecidablePred p] :
    Pr{let x ← ($ᵗ α : ProbComp α)}[p x] = (Nat.card {x // p x} : ℝ≥0∞) / Nat.card α := by
  let _ : Fintype α := Fintype.ofFinite α
  rw [SampleableType.prEvent_uniformSample, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Fintype.card_subtype]

/-! ## PROB4: the acceptance probability of WOTS+C -/

/-- **PROB4.** A uniform digit hash qualifies with probability `|S_{53,8,232}| / 2^160`. -/
theorem prEvent_qualifies :
    Pr{let G ← ($ᵗ Node : ProbComp Node)}[qualifies G = true] =
      (352966617337546878494264511422461867248257216 : ℝ≥0∞) / 2 ^ 160 := by
  rw [prEvent_uniformSample_natCard, WotsCAntichain.card_qualifies,
    WotsCAcceptance.card_slice_bonsai,
    WotsCAntichain.natCard_node]
  norm_cast

/-- **PROB4.** The probability that a uniform digit hash qualifies is the number
`BonsaiProof.Numerics.WotsCAcceptance.acceptProb 53 8 232` of NUM1. -/
theorem prEvent_qualifies_eq_ofReal :
    Pr{let G ← ($ᵗ Node : ProbComp Node)}[qualifies G = true] =
      ENNReal.ofReal ((WotsCAcceptance.acceptProb 53 8 232 : ℚ) : ℝ) := by
  rw [prEvent_qualifies, WotsCAcceptance.acceptProb_bonsai]
  push_cast
  rw [ENNReal.ofReal_div_of_pos (by positivity)]
  norm_num

/-- The probability that one counter of a one-time search is rejected: `1 - p` for the acceptance
probability `p` of NUM1. -/
noncomputable def otsMiss : ℝ≥0∞ :=
  ENNReal.ofReal ((1 - WotsCAcceptance.acceptProb 53 8 232 : ℚ) : ℝ)

/-- **PROB4, complement.** A uniform digit hash does not qualify with probability `otsMiss`. -/
theorem prEvent_not_qualifies :
    Pr{let G ← ($ᵗ Node : ProbComp Node)}[qualifies G = false] = otsMiss := by
  have h : Pr{let G ← ($ᵗ Node : ProbComp Node)}[qualifies G = false] =
      Pr{let G ← ($ᵗ Node : ProbComp Node)}[¬ qualifies G = true] :=
    prEvent_congr _ _ _ fun G => by simp
  rw [h, prEvent_not_eq_one_sub, prEvent_qualifies_eq_ofReal, otsMiss]
  push_cast
  rw [ENNReal.ofReal_sub _ (by exact_mod_cast (WotsCAcceptance.acceptProb_bonsai ▸ by positivity :
    (0 : ℚ) ≤ WotsCAcceptance.acceptProb 53 8 232)), ENNReal.ofReal_one]

/-! ## PROB2 in the abstract: independent draws -/

/-- **PROB2, in the abstract.** `n` independent uniform draws all satisfy `A` with probability
`m^n`, where `m` is the probability that one draw satisfies `A`. With `A` the complement of an
accepting set of density `p`, all `n` draws miss the set with probability `(1 - p)^n`. -/
theorem prEvent_forall_uniformSample {α : Type} [SampleableType α] (n : ℕ) (A : α → Prop)
    [DecidablePred A] :
    Pr{let f ← ($ᵗ (Fin n → α) : ProbComp (Fin n → α))}[∀ i, A (f i)] =
      Pr{let x ← ($ᵗ α : ProbComp α)}[A x] ^ n := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  have hset : (Finset.univ.filter fun f : Fin n → α => ∀ i, A (f i)) =
      Fintype.piFinset fun _ => Finset.univ.filter A := by
    ext f
    simp [Fintype.mem_piFinset]
  rw [SampleableType.prEvent_uniformSample, SampleableType.prEvent_uniformSample, hset,
    Fintype.card_piFinset_const, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Nat.cast_pow,
    div_eq_mul_inv, div_eq_mul_inv, mul_pow, ENNReal.inv_pow]

/-! ## PROB2: the constants in `ℝ≥0∞` -/

/-- A bound `k · x^n ≤ (1/2)^M` on rationals, for the probability `x` of one miss, as a bound in
`ℝ≥0∞`. -/
theorem natCast_mul_ofReal_pow_le {x : ℚ} (h0 : 0 ≤ x) {k n M : ℕ}
    (h : (k : ℚ) * x ^ n ≤ (1 / 2) ^ M) :
    (k : ℝ≥0∞) * ENNReal.ofReal (x : ℝ) ^ n ≤ 1 / 2 ^ M := by
  have h0' : (0 : ℝ) ≤ (x : ℝ) := by exact_mod_cast h0
  have hr : (k : ℝ) * (x : ℝ) ^ n ≤ (1 / 2 : ℝ) ^ M := by
    have h' := (Rat.cast_le (K := ℝ)).mpr h
    push_cast at h'
    exact h'
  calc (k : ℝ≥0∞) * ENNReal.ofReal (x : ℝ) ^ n = ENNReal.ofReal ((k : ℝ) * (x : ℝ) ^ n) := by
        rw [ENNReal.ofReal_mul (Nat.cast_nonneg k), ENNReal.ofReal_natCast,
          ENNReal.ofReal_pow h0']
    _ ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ M) := ENNReal.ofReal_le_ofReal hr
    _ = 1 / 2 ^ M := by
        rw [ENNReal.ofReal_pow (by norm_num), one_div, one_div,
          ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat, ENNReal.inv_pow]

/-- **PROB2 for a one-time counter search.** All `2^32` counters are rejected with probability at
most `2^(-1496504)`. -/
theorem otsMiss_pow_le : otsMiss ^ 2 ^ 32 ≤ 1 / 2 ^ FinishConstants.otsExhaustionBits := by
  have h := natCast_mul_ofReal_pow_le (k := 1) FinishConstants.one_sub_acceptProb_bonsai_mem.1
    (by rw [Nat.cast_one, one_mul]; exact FinishConstants.otsMiss_pow_le)
  rwa [Nat.cast_one, one_mul] at h

/-- **PROB2 for `k ≤ 2^a` one-time counter searches.** Some search among them is exhausted with
probability at most `2^(-(1496504 - a))`. Bonsai has fewer than `2^33` one-time keys
(`bonsai_wots_lt` in `BonsaiProof/Generic/TargetCounts.lean`). -/
theorem card_mul_otsMiss_pow_le {k a : ℕ} (hk : k ≤ 2 ^ a)
    (ha : a ≤ FinishConstants.otsExhaustionBits) :
    (k : ℝ≥0∞) * otsMiss ^ 2 ^ 32 ≤ 1 / 2 ^ (FinishConstants.otsExhaustionBits - a) :=
  natCast_mul_ofReal_pow_le FinishConstants.one_sub_acceptProb_bonsai_mem.1
    (FinishConstants.ots_union_le (by exact_mod_cast hk) ha)

/-- The probability that one randomizer candidate of a regular key is rejected: `1 - 2^(-9)`. -/
noncomputable def randomizerMiss : ℝ≥0∞ := ENNReal.ofReal ((1 - 1 / 2 ^ 9 : ℚ) : ℝ)

/-- **PROB2 for the randomizer search of a regular key.** All `2^32` candidates are rejected with
probability at most `2^(-12098499)`. -/
theorem randomizerMiss_pow_le :
    randomizerMiss ^ 2 ^ 32 ≤ 1 / 2 ^ FinishConstants.randomizerExhaustionBits := by
  have h := natCast_mul_ofReal_pow_le (k := 1) (x := 1 - 1 / 2 ^ 9) (by norm_num)
    (by rw [Nat.cast_one, one_mul]; exact FinishConstants.randomizerMiss_pow_le)
  rwa [Nat.cast_one, one_mul] at h

/-- **PROB2 for `k ≤ 2^a` randomizer searches.** Some search among them is exhausted with
probability at most `2^(-(12098499 - a))`. -/
theorem card_mul_randomizerMiss_pow_le {k a : ℕ} (hk : k ≤ 2 ^ a)
    (ha : a ≤ FinishConstants.randomizerExhaustionBits) :
    (k : ℝ≥0∞) * randomizerMiss ^ 2 ^ 32 ≤ 1 / 2 ^ (FinishConstants.randomizerExhaustionBits - a) :=
  natCast_mul_ofReal_pow_le (x := 1 - 1 / 2 ^ 9) (by norm_num)
    (FinishConstants.randomizer_union_le (by exact_mod_cast hk) ha)

/-! ## The acceptance probability of a randomizer candidate -/

/-- Reading a byte of a vector through its array. -/
theorem getD_toArray {n : ℕ} (D : Vector UInt8 n) (j : ℕ) (hj : j < n) :
    D.toArray.getD j 0 = D[j] := by
  simp [Array.getD, hj]

/-- The position `J` of a digest is its bits `[180, 212)`. -/
theorem positionJ_toNat (D : Vector UInt8 64) : (positionJ D).toNat = bits D.toArray 180 32 := by
  simp only [positionJ, forsTrees, forsHeight, Nat.toUInt32_eq, UInt32.toNat_ofNat']
  exact Nat.mod_eq_of_lt (bits_lt _ _ _)

/-- Bit `b` of byte `j` of a 64-byte string. -/
theorem bitAt (D : Vector UInt8 64) (j b : ℕ) (hj : j < 64) (hb : b < 8) :
    bit D.toArray (8 * j + b) = D[j].toNat / 2 ^ (7 - b) % 2 := by
  have e1 : (8 * j + b) / 8 = j := by omega
  have e2 : (8 * j + b) % 8 = b := by omega
  rw [bit, e1, e2, getD_toArray D j hj]

/-- **The position of a digest is live exactly when nine bits of the digest are zero**: the low
four bits of byte 22, the high three bits of byte 23, and bit 3 of bytes 24 and 25. These are
bits 31 to 25, 15 and 7 of the position. -/
theorem isLive_positionJ_iff (D : Vector UInt8 64) :
    isLive (positionJ D) = true ↔
      D[22].toNat % 16 = 0 ∧ D[23].toNat / 32 = 0 ∧ D[24].toNat / 8 % 2 = 0 ∧
        D[25].toNat / 8 % 2 = 0 := by
  rw [isLive_iff_toNat, and_prunedMask_eq_zero_iff, positionJ_toNat]
  -- the low four bits and the high three bits of a byte
  have low4 : ∀ n : ℕ, n % 16 = 8 * (n / 8 % 2) + 4 * (n / 4 % 2) + 2 * (n / 2 % 2) + n / 1 % 2 :=
    fun n => by omega
  have high3 : ∀ n : ℕ, n < 256 → n / 32 = 4 * (n / 128 % 2) + 2 * (n / 64 % 2) + n / 32 % 2 :=
    fun n h => by omega
  have hb : ∀ i, bit D.toArray i < 2 := fun i => bit_lt _ _
  have hl : ∀ s n, bits D.toArray s n < 2 ^ n := fun s n => bits_lt _ _ _
  refine Iff.trans
    (b := bits D.toArray 180 7 = 0 ∧ bit D.toArray 196 = 0 ∧ bit D.toArray 204 = 0) ?_ ?_
  · -- the position as three fields, the leaves of layers 2, 1 and 0, and the pruned bits of each
    have e : bits D.toArray 180 32 =
        65536 * bits D.toArray 180 16 + 256 * bits D.toArray 196 8 + bits D.toArray 204 8 := by
      rw [show (32 : ℕ) = 24 + 8 from rfl, bits_add, show (24 : ℕ) = 16 + 8 from rfl, bits_add]
      ring
    have e2 : bits D.toArray 180 16 = 512 * bits D.toArray 180 7 + bits D.toArray 187 9 := by
      rw [show (16 : ℕ) = 7 + 9 from rfl, bits_add, Nat.mul_comm]
      rfl
    have e1 : bits D.toArray 196 8 = 128 * bit D.toArray 196 + bits D.toArray 197 7 := by
      rw [show (8 : ℕ) = 1 + 7 from rfl, bits_add]
      simp [bits_succ, bits_zero, Nat.mul_comm]
    have e0 : bits D.toArray 204 8 = 128 * bit D.toArray 204 + bits D.toArray 205 7 := by
      rw [show (8 : ℕ) = 1 + 7 from rfl, bits_add]
      simp [bits_succ, bits_zero, Nat.mul_comm]
    have l0 := hl 180 7
    have l1 := hl 187 9
    have l2 := hl 197 7
    have l3 := hl 205 7
    have h16 := hb 196
    have h24 := hb 204
    simp only [Nat.reducePow] at l0 l1 l2 l3
    rw [e, e2, e1, e0]
    omega
  · -- the nine pruned bits in the bytes 22 to 25
    have e7 : bits D.toArray 180 7 =
        64 * bit D.toArray 180 + 32 * bit D.toArray 181 + 16 * bit D.toArray 182 +
          8 * bit D.toArray 183 + 4 * bit D.toArray 184 + 2 * bit D.toArray 185 +
          bit D.toArray 186 := by
      simp only [bits_succ, bits_zero, Nat.reduceAdd]
      ring
    have b0 := bitAt D 22 4 (by decide) (by decide)
    have b1 := bitAt D 22 5 (by decide) (by decide)
    have b2 := bitAt D 22 6 (by decide) (by decide)
    have b3 := bitAt D 22 7 (by decide) (by decide)
    have b4 := bitAt D 23 0 (by decide) (by decide)
    have b5 := bitAt D 23 1 (by decide) (by decide)
    have b6 := bitAt D 23 2 (by decide) (by decide)
    have b16 := bitAt D 24 4 (by decide) (by decide)
    have b24 := bitAt D 25 4 (by decide) (by decide)
    simp only [Nat.reduceMul, Nat.reduceAdd, Nat.reduceSub, Nat.reducePow] at b0 b1 b2 b3 b4 b5 b6
    simp only [Nat.reduceMul, Nat.reduceAdd, Nat.reduceSub, Nat.reducePow] at b16 b24
    rw [low4 D[22].toNat, high3 D[23].toNat D[23].toNat_lt, ← b0, ← b1, ← b2, ← b3, ← b4, ← b5,
      ← b6, ← b16, ← b24, e7]
    omega

/-- 16 bytes have their low four bits zero. -/
theorem card_byte_low4 : (Finset.univ.filter fun b : UInt8 => b.toNat % 16 = 0).card = 16 := by
  decide +kernel

/-- 32 bytes have their high three bits zero. -/
theorem card_byte_high3 : (Finset.univ.filter fun b : UInt8 => b.toNat / 32 = 0).card = 32 := by
  decide +kernel

/-- 128 bytes have bit 3 zero. -/
theorem card_byte_bit3 : (Finset.univ.filter fun b : UInt8 => b.toNat / 8 % 2 = 0).card = 128 := by
  decide +kernel

/-- The bytes allowed at index `i` of a digest with a live position: bytes 22 to 25 have their
pruned bits zero, and every other byte is free. -/
def liveSets (i : Fin 64) : Finset UInt8 :=
  if i.val = 22 then Finset.univ.filter fun b : UInt8 => b.toNat % 16 = 0
  else if i.val = 23 then Finset.univ.filter fun b : UInt8 => b.toNat / 32 = 0
  else if i.val = 24 ∨ i.val = 25 then Finset.univ.filter fun b : UInt8 => b.toNat / 8 % 2 = 0
  else Finset.univ

/-- The number of bytes allowed at each index. -/
theorem card_liveSets (i : Fin 64) : (liveSets i).card =
    if i.val = 22 then 16 else if i.val = 23 then 32 else if i.val = 24 ∨ i.val = 25 then 128
    else 256 := by
  unfold liveSets
  split_ifs
  · exact card_byte_low4
  · exact card_byte_high3
  · exact card_byte_bit3
  · rw [Finset.card_univ, ← FinEnum.card_eq_fintypeCard, FinEnum.card_UInt8]
    rfl

/-- A uniform 64-byte string has the nine pruned bits zero with probability `2^(-9)`. -/
theorem prEvent_bytes :
    Pr{let D ← ($ᵗ Vector UInt8 64 : ProbComp (Vector UInt8 64))}[
      D[22].toNat % 16 = 0 ∧ D[23].toNat / 32 = 0 ∧ D[24].toNat / 8 % 2 = 0 ∧
        D[25].toNat / 8 % 2 = 0] = 1 / 2 ^ 9 := by
  have h := SampleableType.prEvent_uniformSample_equiv (arrayVectorEquivFin UInt8 64)
    fun f => (f 22).toNat % 16 = 0 ∧ (f 23).toNat / 32 = 0 ∧ (f 24).toNat / 8 % 2 = 0 ∧
      (f 25).toNat / 8 % 2 = 0
  refine Eq.trans ?_ (h.trans ?_)
  · rfl
  have hset : (Finset.univ.filter fun f : Fin 64 → UInt8 =>
      (f 22).toNat % 16 = 0 ∧ (f 23).toNat / 32 = 0 ∧ (f 24).toNat / 8 % 2 = 0 ∧
        (f 25).toNat / 8 % 2 = 0) = Fintype.piFinset liveSets := by
    ext f
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset]
    constructor
    · rintro ⟨h22, h23, h24, h25⟩ i
      unfold liveSets
      split_ifs with e22 e23 e24
      · obtain rfl : i = 22 := Fin.ext e22
        simpa using h22
      · obtain rfl : i = 23 := Fin.ext e23
        simpa using h23
      · rcases e24 with e | e
        · obtain rfl : i = 24 := Fin.ext e
          simpa using h24
        · obtain rfl : i = 25 := Fin.ext e
          simpa using h25
      · exact Finset.mem_univ _
    · intro hf
      have h22 := hf 22
      have h23 := hf 23
      have h24 := hf 24
      have h25 := hf 25
      simp only [liveSets] at h22 h23 h24 h25
      simpa using And.intro h22 (And.intro h23 (And.intro h24 h25))
  have hprod : (∏ i : Fin 64, (liveSets i).card) = 2 ^ 503 := by
    simp only [card_liveSets]
    decide +kernel
  have hcard : Fintype.card (Fin 64 → UInt8) = 2 ^ 503 * 2 ^ 9 := by
    rw [Fintype.card_fun, Fintype.card_fin, ← FinEnum.card_eq_fintypeCard, FinEnum.card_UInt8,
      ← pow_mul, ← pow_add]
  rw [SampleableType.prEvent_uniformSample, hset, Fintype.card_piFinset, hprod, hcard,
    Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat]
  calc (2 ^ 503 : ℝ≥0∞) / (2 ^ 503 * 2 ^ 9) = 2 ^ 503 * 1 / (2 ^ 503 * 2 ^ 9) := by rw [mul_one]
    _ = 1 / 2 ^ 9 := ENNReal.mul_div_mul_left _ _ (by positivity) (by simp)

/-- **A uniform digest lands on a live position with probability `2^(-9)`.** The position `J` is
bits `[180, 212)` of the digest, and a regular key accepts it when nine of its bits are zero. -/
theorem prEvent_isLive_positionJ :
    Pr{let D ← ($ᵗ Vector UInt8 64 : ProbComp (Vector UInt8 64))}[
      isLive (positionJ D) = true] = 1 / 2 ^ 9 :=
  (prEvent_congr _ _ _ fun D => isLive_positionJ_iff D).trans prEvent_bytes

/-- A regular key rejects the position of a uniform digest with probability `randomizerMiss`. -/
theorem prEvent_not_acceptsPosition_regular :
    Pr{let D ← ($ᵗ Vector UInt8 64 : ProbComp (Vector UInt8 64))}[
      acceptsPosition .regular (positionJ D) = false] = randomizerMiss := by
  have h : Pr{let D ← ($ᵗ Vector UInt8 64 : ProbComp (Vector UInt8 64))}[
        acceptsPosition .regular (positionJ D) = false] =
      Pr{let D ← ($ᵗ Vector UInt8 64 : ProbComp (Vector UInt8 64))}[
        ¬ isLive (positionJ D) = true] :=
    prEvent_congr _ _ _ fun D => by simp [acceptsPosition]
  rw [h, prEvent_not_eq_one_sub, prEvent_isLive_positionJ, randomizerMiss]
  push_cast
  rw [ENNReal.ofReal_sub _ (by positivity), ENNReal.ofReal_one,
    ENNReal.ofReal_div_of_pos (by positivity)]
  norm_num

/-- A custody key accepts every position, so its randomizer search ends at the first
candidate. -/
theorem acceptsPosition_custody (J : UInt32) : acceptsPosition .custody J = true := rfl

end BonsaiProof.ROM.AcceptanceProbability
