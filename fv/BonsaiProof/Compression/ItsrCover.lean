import BonsaiProof.Compression.LazyClass
import BonsaiProof.Compression.KeyedHop
import BonsaiProof.ROM.CoverageRegularBound

/-!
# The coverage step of ITSR with a compression oracle

The adaptive coverage lemma of `BonsaiProof/ROM/AdaptiveCoverage.lean` (`prEvent_keptHit_le`,
`prEvent_coveredHit_le`) for the lazily sampled compression function with owners, at the final
compressions of the digest D.

D is one compression of BLAKE2b: the 104 bytes `R || S || I` are one block, compressed from the
initial state of the personalization `[DGS]` with counter 104 and the final flag. So the class
`dFinal` is static, and the tag of an answer (`dTag`: the position and the FORS indices of its 64
digest bytes) has the law `digestDraw` of a uniform digest (`prEvent_dTag_eq`, through
`digest64_uniform`).

- `prEvent_dCover_custody_le`: for a program with at most `q` compression queries outside honest
  hashes, the probability that at most `n ≤ 2^28` finals of D were sampled by honest hashes and
  their tags cover the tag of a final of D that the program sampled is at most `3 q / 2^165`.
- `prEvent_dCover_regular_le`: the same with the history restricted to the tags at live
  positions (`keepLive`), `n ≤ 2^21`, and the bound `5 q / 2^165`.

These bound the coverage event of ITSR in the budget form `q · avgCov`. The rest of the hop (the
twin of the ITSR experiment, the case of an accepted digest point that the program sampled, and
the collisions of `I`) is not in this file.
-/

open OracleSpec OracleComp ENNReal

namespace BonsaiProof.Compression

open BonsaiSpec BonsaiSpec.Scheme BonsaiSpec.Concrete.Blake2 BonsaiSpec.Security
  BonsaiSpec.Security.Compression BonsaiProof.Scheme BonsaiProof.ROM BonsaiProof.ROM.Coverage
  BonsaiProof.Numerics.ForsCoverage

/-- The final compressions of the digest D: BLAKE2b from the initial state of `[DGS]`, counter
104, final. -/
def dFinal : Security.Compression.Query → Bool
  | .blake2s _ => false
  | .blake2b x =>
    x.f && decide (x.t = counter 104) &&
      decide (x.h = initState 0 64 digestPersonalization.toArray)

/-- The position and FORS indices of the 64 digest bytes of an answer of BLAKE2b; a fixed tag
for BLAKE2s. -/
def dTag : (x : Security.Compression.Query) → compSpec.Range x →
    Sig (Fin (2 ^ 32)) 18 (2 ^ forsHeight)
  | .blake2s _, _ => digestSig (Vector.replicate 64 0)
  | .blake2b _, u => digestSig (digest 64 u)

/-- The tag of a uniform answer of BLAKE2b has the law of the tag of a uniform digest. -/
theorem prEvent_dTag_eq (x : Input UInt64) (a : Sig (Fin (2 ^ 32)) 18 (2 ^ forsHeight)) :
    Pr{let u ← ($ᵗ compSpec.Range (.blake2b x) : ProbComp (compSpec.Range (.blake2b x)))}[
      dTag (.blake2b x) u = a] = Pr{let b ← digestDraw}[b = a] := by
  have h := (digest64_uniform.map digestSig).prEvent_eq (· = a)
  rw [Functor.map_map, prEvent_map, prEvent_map] at h
  rw [digestDraw, prEvent_map]
  exact h

/-- The tag of a uniform answer at a final of D has the law of the tag of a uniform digest. -/
theorem prEvent_dTag_eq_of_dFinal (x : Security.Compression.Query) (hx : dFinal x = true)
    (a : Sig (Fin (2 ^ 32)) 18 (2 ^ forsHeight)) :
    Pr{let u ← ($ᵗ compSpec.Range x : ProbComp (compSpec.Range x))}[dTag x u = a] =
      Pr{let b ← digestDraw}[b = a] := by
  cases x with
  | blake2s _ => simp [dFinal] at hx
  | blake2b x => exact prEvent_dTag_eq x a

/-- **Coverage of a final of D, custody keys.** For a program with at most `q` compression
queries outside honest hashes, run against the lazily sampled compression function from the
empty state: the probability that at most `n ≤ 2^28` finals of D were sampled by honest hashes
and their tags cover the tag of a final of D that the program sampled is at most `3 q / 2^165`. -/
theorem prEvent_dCover_custody_le {α : Type} (oa : OracleComp xSpec α) {q n : ℕ}
    (hq : IsQueryBoundP oa (isDirect · = true) q) (hn : n ≤ 2 ^ 28) :
    Pr{let z ← runO oa OwnedCache.empty}[
        histCount hon dFinal z.2 ≤ n ∧
          ∃ a ∈ otherTags hon dFinal dTag z.2, Covered (histTags hon dFinal dTag z.2) a] ≤
      q * (3 / 2 ^ 165) := by
  have h := prEvent_coveredHit_le (honest := hon) (cls := dFinal) (tg := dTag)
    (covered := Covered) (draw := digestDraw) covered_cons
    prEvent_dTag_eq_of_dFinal (simulateQ rhoO oa) (isQueryBoundP_rhoO hq) n
  exact h.trans (mul_le_mul_right (avgCov_digestDraw_le_fine prEvent_digestSig_eq hn) _)

/-- **Coverage of a final of D, regular keys.** For a program with at most `q` compression
queries outside honest hashes, run against the lazily sampled compression function from the
empty state: the probability that at most `n ≤ 2^21` finals of D sampled by honest hashes have a
live position, and their tags cover the tag of a final of D that the program sampled, is at most
`5 q / 2^165`. -/
theorem prEvent_dCover_regular_le {α : Type} (oa : OracleComp xSpec α) {q n : ℕ}
    (hq : IsQueryBoundP oa (isDirect · = true) q) (hn : n ≤ 2 ^ 21) :
    Pr{let z ← runO oa OwnedCache.empty}[
        (keptTags hon dFinal dTag keepLive z.2).length ≤ n ∧
          ∃ a ∈ otherTags hon dFinal dTag z.2,
            Covered (keptTags hon dFinal dTag keepLive z.2) a] ≤
      q * (5 / 2 ^ 165) := by
  have h := prEvent_keptHit_le (honest := hon) (cls := dFinal) (tg := dTag) (keep := keepLive)
    (covered := Covered) isCond_live covered_cons
    prEvent_dTag_eq_of_dFinal (simulateQ rhoO oa) (isQueryBoundP_rhoO hq) n
  exact h.trans (mul_le_mul_right (avgCov₂_live_le_fine hn) _)

end BonsaiProof.Compression
