import BonsaiProof.Compression.LiteBlocks

/-!
# A fresh randomizer in the Lite signing search

At a fixed cache, rule out every randomizer that occurs in an outer digest
block. For every remaining randomizer the outer compression must be fresh
whatever the inner digest turns out to be. This gives a sufficient condition
for stopping a trial of the comparison game. It still requires the private
keyed draw to be uniform and the intervening inner hash to preserve freshness
or trigger a wide test.
-/

open OracleComp ENNReal

namespace BonsaiProof.Compression.Lite

open BonsaiSpec.Scheme BonsaiSpec.Security.Compression BonsaiSpec.Concrete.Blake2
  BonsaiProof.Scheme.Encodings BonsaiProof.ROM BonsaiSpec.Lite SchemeGame

/-- An outer compression input determines its randomizer before any answer
is known. The message may be unknown to the adversary. -/
theorem outer_randomizer {r r' s s' : Node18} {i i' : Digest512}
    (h : outer r s i = outer r' s' i') : r = r' := by
  have e := congrArg Input.m h
  simp only [outer] at e
  have h1 := eq_of_block_eq (by simp) (by simp) (by simp; decide) e
  have h2 := (Array.append_inj h1 (by simp)).1
  exact Vector.toArray_inj.mp (Array.append_inj h2 (by simp)).1

def digestLog (s : Cache) := s.log.filter fun e => finalD e.2

def Known (s : Cache) (r : Node18) : Prop :=
  ∃ e ∈ digestLog s, ∃ seed I, e.2 = .blake2b (outer r seed I)

theorem outer_fresh {s : Cache} (hc : s.Covered) {r : Node18} (hr : ¬ Known s r)
    (seed : Node18) (I : Digest512) : s.cache (.blake2b (outer r seed I)) = none := by
  cases h : s.cache (.blake2b (outer r seed I)) with
  | none => rfl
  | some u =>
    obtain ⟨o, ho⟩ := hc _ (by rw [h]; rfl : (s.cache (.blake2b (outer r seed I))).isSome = true)
    exact (hr ⟨_, List.mem_filter.mpr ⟨ho, outer_class r seed I⟩, seed, I, rfl⟩).elim

theorem known_le (s : Cache) (hs : (digestLog s).length ≤ 2 ^ 143) :
    Pr{let r ← ($ᵗ Node18 : ProbComp Node18)}[Known s r] ≤ 1 / 2 := by
  unfold Known
  refine (prEvent_exists_mem_list_le _ _ _ (ε := 1 / 2 ^ 144) ?_).trans ?_
  · intro e _
    by_cases h : ∃ r seed I, e.2 = .blake2b (outer r seed I)
    · obtain ⟨r, seed, I, he⟩ := h
      refine (prEvent_mono _ _ (fun x => x = r) ?_).trans ?_
      · rintro x ⟨s', i', hx⟩
        exact outer_randomizer (Query.blake2b.inj (hx.symm.trans he))
      · exact (node_prob r).le
    · exact (prEvent_eq_zero_of_forall_mem_support _ _ fun r _ ⟨s', i', he⟩ =>
        h ⟨r, s', i', he⟩).le.trans zero_le
  · refine (mul_le_mul_left (Nat.cast_le.mpr hs) _).trans ?_
    rw [Nat.cast_pow, Nat.cast_ofNat, Numerics.IcmEvents.two_pow_mul_inv 143 1, pow_one]

/-- A fresh draw for the randomizer and a fresh answer at the outer block
suffice for acceptance with probability at least half the filter density.
The event makes no assumption about the value of the inner digest. -/
theorem trial_floor (mode : Mode) (s : Cache) (hs : (digestLog s).length ≤ 2 ^ 143) :
    (1 / 2 ^ costBits mode : ℝ≥0∞) / 2 ≤
      Pr{let z ← (do
        let r ← $ᵗ Node18
        let u ← $ᵗ CvB
        return (r, u) : ProbComp (Node18 × CvB))}[
          ¬ Known s z.1 ∧ profile.accepts mode (digest 64 z.2) = true] := by
  classical
  have h : (1 : ℝ≥0∞) / 2 ≤ Pr{let r ← ($ᵗ Node18 : ProbComp Node18)}[¬ Known s r] := by
    rw [prEvent_not_eq_one_sub]
    refine le_trans ?_ (tsub_le_tsub_left (known_le s hs) _)
    rw [ENNReal.sub_half (by simp)]
  rw [div_eq_mul_inv, ← one_div]
  refine (mul_le_mul_right h _).trans_eq ?_
  rw [prEvent_eq_tsum_ite, ← ENNReal.tsum_mul_left, prEvent_bind_eq_tsum]
  refine tsum_congr fun r => ?_
  rw [bind_pure_comp, prEvent_map]
  by_cases hr : Known s r
  · simp only [hr, not_true_eq_false, ↓reduceIte, false_and, prEvent_false, mul_zero]
  · simp only [hr, not_false_eq_true, ↓reduceIte, true_and, fresh_acceptance, mul_comm]

end BonsaiProof.Compression.Lite
