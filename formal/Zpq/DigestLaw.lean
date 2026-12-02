module

public import Zpq.OracleBounds

@[expose] public section
namespace Zpq.Game

set_option exponentiation.threshold 512

/-- Average a reward over the integers from zero to n-1. -/
noncomputable def mean (n : Nat) (f : Nat → ℚ) : ℚ :=
  (∑ i : Fin n, f i.val) / n

private theorem mean_mul (m n : Nat) (f : Nat → ℚ) :
    mean (m*n) f = mean m (fun a => mean n (fun b => f (b+n*a))) := by
  have h := (finProdFinEquiv (m := m) (n := n)).sum_comp (fun i => f i.val)
  rw [Fintype.sum_prod_type] at h
  unfold mean
  rw [← h, ← Finset.sum_div, Nat.cast_mul]
  simp only [finProdFinEquiv_apply_val]
  ring

theorem mean_const (n : Nat) (hn : 0 < n) (v : ℚ) : mean n (fun _ => v) = v := by
  simp [mean, ne_of_gt hn]

private theorem mean_congr {n : Nat} {f g : Nat → ℚ} (h : ∀ i < n, f i = g i) :
    mean n f = mean n g := by
  unfold mean
  congr 1
  exact Finset.sum_congr rfl fun i _ => h i.val i.isLt

private theorem number_mean (n acc : Nat) (f : Nat → ℚ) :
    expect (sampleBytes n) (fun ds => f (ds.foldl (fun a d => 256*a+d.toNat) acc)) =
      mean (256^n) (fun j => f (j+256^n*acc)) := by
  induction n generalizing acc with
  | zero => simp [sampleBytes, expect, mean]
  | succ n ih =>
    rw [sampleBytes, expect]
    simp only [expect_bind, expect, List.foldl_cons]
    rw [pow_succ' 256 n, mean_mul]
    unfold mean
    norm_num1
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [ih]
    change _ = mean (256^n) (fun b => f (b + 256^n*i.val + 256*256^n*acc))
    apply mean_congr
    intro j _
    congr 1
    have byte : (UInt8.ofNat i.val).toNat = i.val :=
      (UInt8.toNat_ofNat ..).trans (Nat.mod_eq_of_lt i.isLt)
    rw [byte]
    ring

/-- The verifier's first 181 digest bits under a fresh SHA-512 reply have
exactly the uniform distribution, for every rational test of the parsed view. -/
theorem fresh_view (f : View → ℚ) :
    expect (sampleBytes 64) (fun bs => f (parseDigest bs)) =
      mean (2^181) (fun d => f (unpackView d)) := by
  unfold parseDigest number
  rw [number_mean 64 0 (fun d => f (unpackView (d / 2^(512-181))))]
  simp only [Nat.mul_zero, Nat.add_zero]
  rw [show (256:Nat)^64 = 2^181 * 2^(512-181) by decide, mean_mul]
  apply mean_congr
  intro i _
  refine Eq.trans (mean_congr (g := fun _ => f (unpackView i)) ?_) (mean_const _ (by decide) _)
  intro j hj
  rw [Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt hj, Nat.zero_add]

/-- Coordinates of the 144-bit FORS forest field, in the verifier's order. -/
def leafCoordinates (forest : Nat) : List Nat :=
  (List.range 16).map fun i => forest / 2^(144-9*(i+1)) % 512

private theorem unpack_fields (forest grind key : Nat) (hg : grind < 256) (hk : key < 2^29) :
    unpackView (key + 2^29 * (grind + 256*forest)) =
      ⟨leafCoordinates forest, grind, key⟩ := by
  let word := key + 2^29 * (grind + 256*forest)
  have quotient : word / 2^29 = grind + 256*forest := by
    unfold word
    rw [Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt hk, Nat.zero_add]
  have forestEq : word / 2^37 = forest := by
    rw [show (2:Nat)^37 = 2^29 * 256 by decide, ← Nat.div_div_eq_div_mul, quotient,
      Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt hg, Nat.zero_add]
  change View.mk ((List.range 16).map fun i => word / 2^(181-9*(i+1)) % 512)
    (word / 2^29 % 256) (word % 2^29) = _
  rw [quotient, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hg]
  have low : word % 2^29 = key := by
    unfold word
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hk]
  rw [low]
  congr 1
  apply List.map_congr_left
  intro i hi
  have hi := List.mem_range.mp hi
  rw [show 181 - 9*(i+1) = 37 + (144 - 9*(i+1)) by omega, pow_add,
    ← Nat.div_div_eq_div_mul, forestEq]

/-- For a fresh outer reply the eight grinding bits, 29-bit index, and packed
144-bit leaf field are independent. This holds for every test of all three. -/
theorem fresh_fields (f : View → ℚ) :
    expect (sampleBytes 64) (fun bs => f (parseDigest bs)) =
      mean (2^144) (fun forest => mean 256 (fun grind =>
        mean (2^29) (fun key => f ⟨leafCoordinates forest, grind, key⟩))) := by
  rw [fresh_view, show (2:Nat)^181 = (2^144*256)*2^29 by decide, mean_mul, mean_mul]
  apply mean_congr
  intro forest _
  apply mean_congr
  intro grind hg
  apply mean_congr
  intro key hk
  rw [unpack_fields _ _ _ hg hk]

/-- Each fresh outer reply passes the byte verifier's grinding check with
probability 1/256. Conditional on passing, both other fields remain uniform. -/
theorem fresh_passing (test : List Nat → Nat → ℚ) :
    expect (sampleBytes 64) (fun bs =>
      let v := parseDigest bs
      if v.grind = 0 then test v.leaves v.index else 0) =
      mean (2^144) (fun forest => mean (2^29) (test (leafCoordinates forest)) / 256) := by
  rw [fresh_fields (fun v => if v.grind = 0 then test v.leaves v.index else 0)]
  apply mean_congr
  intro forest _
  unfold mean
  simp only
  congr 1
  have split (g : Fin 256) : (∑ k : Fin (2^29), if g.val = 0 then test (leafCoordinates forest) k else 0) /
      (↑((2:Nat)^29) : ℚ) =
      if g = 0 then mean (2^29) (test (leafCoordinates forest)) else 0 := by
    by_cases h : g = 0
    · simp [h, mean]
    · have hn : g.val ≠ 0 := fun bad => h (Fin.ext bad)
      simp [h, hn]
  simp_rw [split]
  simp [mean]

/-- Condition only on the table after the inner SHA-512 call. This also covers
an outer input equal to the inner input or to any earlier honest or adversary
input. In that case the cached bytes determine the entire view. -/
theorem digest_history (st : Tables) (r pk msg : Bytes) (f : View → ℚ) :
    expect ((digest oracles r pk msg).run st) (fun out => f out.1) =
      expect ((query true (r ++ pk ++ label ++ msg)).run st) (fun ans =>
        match (ans.2.entries true).lookup (r ++ pk.take 20 ++ ans.1 ++ zeros 4) with
        | some bytes => f (parseDigest bytes)
        | none => mean (2^181) (fun d => f (unpackView d))) := by
  change expect (((query true _).run st).bind _) _ = _
  rw [expect_bind]
  congr 1
  funext ⟨inner, after⟩
  let input := r ++ pk.take 20 ++ inner ++ zeros 4
  change expect (((query true input).run after).bind _) _ = _
  rw [expect_bind]
  cases h : (after.entries true).lookup input with
  | some bytes => simp [query, StateT.run, input] at h ⊢; rw [h]; rfl
  | none =>
    change expect (match (after.entries true).lookup input with
      | some out => Coins.result (out, after)
      | none => (sampleBytes 64).bind fun out => Coins.result (out, after.insert true input out))
      (fun ans => f (parseDigest ans.1)) =
        mean (2^181) (fun d => f (unpackView d))
    rw [h, expect_bind]
    exact fresh_view f

end Zpq.Game
end
