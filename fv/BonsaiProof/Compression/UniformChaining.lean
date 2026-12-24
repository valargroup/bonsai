import BonsaiProof.Compression.ProofGames
import VCVio.OracleComp.Constructions.SampleableType.Measure

/-!
# Uniform chaining values and their bytes

- `splitS`, `joinS_bijective`: a BLAKE2s chaining value is its first 20 and its last 12 digest
  bytes.
- `wordsOf_bytes_evalDistEq`: the words of 64 uniform bytes are a uniform chaining value of
  BLAKE2b.
- `joinS_evalDistEq`: a uniform node completed with 12 independent uniform bytes is a uniform
  chaining value of BLAKE2s, with the node as its first 20 digest bytes.
- `prEvent_cvS_eq`: a uniform chaining value of BLAKE2s takes each value with probability
  `2^-256`.
-/

open OracleSpec OracleComp ENNReal

namespace BonsaiProof.Compression

open BonsaiSpec BonsaiSpec.Scheme BonsaiSpec.Concrete.Blake2 BonsaiSpec.Security
  BonsaiSpec.Security.Compression
open BonsaiSpec.Concrete.Blake2.Word (w ofNat toUInt8 wordLE)

section E

/-- An injection between finite types of equal size is a bijection. -/
private theorem bijective_of_card {α β : Type} [Finite β] {f : α → β}
    (hf : Function.Injective f) (hc : Nat.card α = Nat.card β) : Function.Bijective f :=
  hf.bijective_of_nat_card_le hc.ge

/-- The first 20 and the last 12 digest bytes of a BLAKE2s chaining value. -/
def splitS (u : Vector UInt32 8) : Node × Vector UInt8 12 :=
  (first20s u, Vector.ofFn fun i : Fin 12 => (digest 32 u)[20 + i.val])

/-- The first part of the split is the first 20 digest bytes. -/
theorem splitS_fst (u : Vector UInt32 8) : (splitS u).1 = first20s u := rfl

/-- The second part of the split is the last 12 digest bytes. -/
theorem splitS_snd (u : Vector UInt32 8) :
    (splitS u).2 = Vector.ofFn fun i : Fin 12 => (digest 32 u)[20 + i.val] := rfl

/-- Splitting the chaining value of 32 bytes gives back the bytes. -/
theorem splitS_joinS (p : Node × Vector UInt8 12) : splitS (joinS p) = p := by
  obtain ⟨r, c⟩ := p
  have h := digest_wordsOf (W := UInt32) (nn := 32) (by decide)
    ⟨r.toArray ++ c.toArray, by simp⟩
  have hd : ∀ i (hi : i < 32), (digest 32 (joinS (r, c)))[i] =
      (r.toArray ++ c.toArray)[i]'(by simpa using hi) := fun i hi => by
    have := congrArg (fun v : Vector UInt8 32 => v[i]) h
    simpa [joinS] using this
  refine Prod.ext (Vector.ext fun i hi => ?_) (Vector.ext fun i hi => ?_)
  · rw [splitS_fst]
    simp only [first20s, Vector.getElem_ofFn, Fin.getElem_fin]
    rw [hd i (by omega)]
    simp [Array.getElem_append_left (show i < r.toArray.size by simpa using hi)]
  · rw [splitS_snd]
    simp only [Vector.getElem_ofFn]
    rw [hd (20 + i) (by omega), Array.getElem_append_right (by simp)]
    simp

/-- `joinS` is injective: `splitS` undoes it. -/
theorem joinS_injective : Function.Injective joinS :=
  Function.LeftInverse.injective splitS_joinS

/-- `joinS` is a bijection: it is injective, and both types have `2^256` elements. -/
theorem joinS_bijective : Function.Bijective joinS := by
  refine bijective_of_card joinS_injective ?_
  rw [Nat.card_prod, Nat.card_arrayVector, Nat.card_arrayVector, Nat.card_arrayVector]
  have h8 : Nat.card UInt8 = 2 ^ 8 := by
    rw [Nat.card_eq_fintype_card, ← FinEnum.card_eq_fintypeCard, FinEnum.card_UInt8]
  have h32 : Nat.card UInt32 = 2 ^ 32 := by
    rw [Nat.card_eq_fintype_card, ← FinEnum.card_eq_fintypeCard, FinEnum.card_UInt32]
  rw [h8, h32]
  norm_num

/-- The first 20 digest bytes of `joinS (r, c)` are `r`. -/
theorem first20s_joinS (r : Node) (c : Vector UInt8 12) : first20s (joinS (r, c)) = r := by
  rw [← splitS_fst, splitS_joinS]

/-- The words of 64 uniform bytes are a uniform chaining value of BLAKE2b: the digest of the words
of 64 bytes is those bytes, so the map is injective, and both types have `2^512` elements. -/
theorem wordsOf_bytes_evalDistEq :
    ((fun r : Vector UInt8 64 => wordsOf UInt64 r.toArray) <$> ($ᵗ Vector UInt8 64) :
      ProbComp (Vector UInt64 8)) =ᵈ ($ᵗ Vector UInt64 8 : ProbComp (Vector UInt64 8)) := by
  refine SampleableType.map_uniformSample_evalDistEq_of_bijective (bijective_of_card ?_ ?_)
  · exact Function.LeftInverse.injective (g := digest 64)
      fun r => digest_wordsOf (W := UInt64) (by decide) r
  · rw [Nat.card_arrayVector, Nat.card_arrayVector]
    have h8 : Nat.card UInt8 = 2 ^ 8 := by
      rw [Nat.card_eq_fintype_card, ← FinEnum.card_eq_fintypeCard, FinEnum.card_UInt8]
    have h64 : Nat.card UInt64 = 2 ^ 64 := by
      rw [Nat.card_eq_fintype_card, ← FinEnum.card_eq_fintypeCard, FinEnum.card_UInt64]
    rw [h8, h64]
    norm_num

/-- A uniform chaining value of BLAKE2s is `joinS` of independent uniform first 20 and last 12
digest bytes. -/
private theorem uniform_eq_joinS :
    ($ᵗ Vector UInt32 8 : ProbComp (Vector UInt32 8)) =ᵈ
      (do let r ← $ᵗ Node; let c ← $ᵗ Vector UInt8 12; pure (joinS (r, c)) :
        ProbComp (Vector UInt32 8)) :=
  (SampleableType.evalDistEq_uniformSample_pair_of_bijective (f := fun r c => joinS (r, c))
    (by simpa [Function.uncurry_def] using joinS_bijective)).symm

/-- **A completed BLAKE2s answer is uniform.** A uniform node `r`, with the chaining value that
completes it with 12 independent uniform bytes, is distributed as the first 20 digest bytes of a
uniform chaining value, with that chaining value. -/
theorem joinS_evalDistEq :
    ((do
      let r ← $ᵗ Node
      let c ← $ᵗ Vector UInt8 12
      pure (r, joinS (r, c))) : ProbComp (Node × Vector UInt32 8)) =ᵈ
    ((do
      let u ← $ᵗ Vector UInt32 8
      pure (first20s u, u)) : ProbComp (Node × Vector UInt32 8)) := by
  refine EvalDistEq.trans ?_ (uniform_eq_joinS.bind_left _).symm
  simp only [bind_assoc, pure_bind]
  refine EvalDistEq.bind_right _ fun r => EvalDistEq.bind_right _ fun c => ?_
  rw [first20s_joinS]

end E

/-! ## A fresh chaining value -/

set_option exponentiation.threshold 400 in
/-- A uniform chaining value of BLAKE2s takes each value with probability `2^-256`. -/
theorem prEvent_cvS_eq (a : Vector UInt32 8) :
    Pr{let x ← ($ᵗ Vector UInt32 8 : ProbComp (Vector UInt32 8))}[x = a] = 1 / 2 ^ 256 := by
  rw [SampleableType.prEvent_uniformSample_eq_singleton_natCard, Nat.card_arrayVector]
  have h32 : Nat.card UInt32 = 2 ^ 32 := by
    rw [Nat.card_eq_fintype_card, ← FinEnum.card_eq_fintypeCard, FinEnum.card_UInt32]
  rw [h32, ← pow_mul, one_div]
  norm_num

end BonsaiProof.Compression
