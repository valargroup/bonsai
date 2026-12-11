import BonsaiProof.Compression.Transfer

/-!
# The release statements of the compression model

- `custodyBoundC`, `regularBoundC`: the statements `CustodyBoundC` and `RegularBoundC` of
  `BonsaiSpec/Security/Compression.lean` at the constants of `custody_release_shared_prf` and
  `regular_release_shared_prf` plus `2^32`, with `c₀ = 0` and with `lossB` added to `η`.

The summand `2^32` is the term of BLAKE2s of the loss
(`BonsaiProof/Compression/Transfer.lean`): two chains of BLAKE2s with one chaining value. The
first block of the digit hash G holds the signed node, so the adversary reaches `2^128` first
blocks, and the simulation bound charges every pair of them.
-/

open OracleSpec OracleComp ENNReal NNReal

namespace BonsaiProof.Compression

open BonsaiSpec BonsaiSpec.Scheme BonsaiSpec.Security BonsaiProof.ROM

/-- **Custody keys in the compression model.** -/
theorem custodyBoundC :
    Security.Compression.CustodyBoundC (17 / 8 + 2 / 2 ^ 160 + 2 ^ 32) 0 fun q qs =>
      2 / 2 ^ exhaustionBits + (q * qs : ℕ) / 2 ^ 512 + ((q + qs) ^ 2 : ℕ) / 2 ^ 513 +
        lossB q qs := by
  refine ⟨?_, fun q qs hq hs => custody_eta_lossB_le hq hs le_exhaustionBits⟩
  have hB : Statements.Bound .custody ((17 / 8 + 2 / 2 ^ 160 : ℝ≥0) : ℝ≥0∞) 0 fun q qs =>
      2 / 2 ^ exhaustionBits + (q * qs : ℕ) / 2 ^ 512 + ((q + qs) ^ 2 : ℕ) / 2 ^ 513 := by
    have h := custodyBoundPrf.1
    rwa [ENNReal.coe_zero] at h
  have h := boundC_of_bound hB (le_refl _)
  have hc : ((17 / 8 + 2 / 2 ^ 160 + 2 ^ 32 : ℝ≥0) : ℝ≥0∞) =
      ((17 / 8 + 2 / 2 ^ 160 : ℝ≥0) : ℝ≥0∞) + 2 ^ 32 := by
    rw [ENNReal.coe_add, ENNReal.coe_pow, ENNReal.coe_ofNat]
  rw [hc, ENNReal.coe_zero]
  exact h

/-- **Regular keys in the compression model.** -/
theorem regularBoundC :
    Security.Compression.RegularBoundC (45 / 16 + 2 / 2 ^ 160 + 2 ^ 32) 0 fun q qs =>
      2 / 2 ^ exhaustionBits + ((q + qs * 2 ^ 32) ^ 2 : ℕ) / 2 ^ 512 +
        ((q + qs * 2 ^ 32) ^ 2 : ℕ) / 2 ^ 513 + lossB q qs := by
  refine ⟨?_, fun q qs hq hs => ?_⟩
  · have hB : Statements.Bound .regular ((45 / 16 + 2 / 2 ^ 160 : ℝ≥0) : ℝ≥0∞) 0 fun q qs =>
        2 / 2 ^ exhaustionBits + ((q + qs * 2 ^ 32) ^ 2 : ℕ) / 2 ^ 512 +
          ((q + qs * 2 ^ 32) ^ 2 : ℕ) / 2 ^ 513 := by
      have h := regularBoundPrf.1
      rwa [ENNReal.coe_zero] at h
    have h := boundC_of_bound hB (by decide)
    have hc : ((45 / 16 + 2 / 2 ^ 160 + 2 ^ 32 : ℝ≥0) : ℝ≥0∞) =
        ((45 / 16 + 2 / 2 ^ 160 : ℝ≥0) : ℝ≥0∞) + 2 ^ 32 := by
      rw [ENNReal.coe_add, ENNReal.coe_pow, ENNReal.coe_ofNat]
    rw [hc, ENNReal.coe_zero]
    exact h
  · beta_reduce
    rw [add_assoc (2 / 2 ^ exhaustionBits)]
    exact regular_eta_lossB_le hq hs le_exhaustionBits (Coverage.regularCoverEta_le hq hs)

end BonsaiProof.Compression
