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

/-- The verifier's first 212 digest bits under a fresh SHA-512 reply have
exactly the uniform distribution, for every rational test of the parsed view. -/
theorem fresh_view (f : View → ℚ) :
    expect (sampleBytes 64) (fun bs => f (parseDigest bs)) =
      mean (2^212) (fun d => f (unpackView d)) := by
  unfold parseDigest number
  rw [number_mean 64 0 (fun d => f (unpackView (d / 2^(512-212))))]
  simp only [Nat.mul_zero, Nat.add_zero]
  rw [show (256:Nat)^64 = 2^212 * 2^(512-212) by decide, mean_mul]
  apply mean_congr
  intro i _
  refine Eq.trans (mean_congr (g := fun _ => f (unpackView i)) ?_) (mean_const _ (by decide) _)
  intro j hj
  rw [Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt hj, Nat.zero_add]

def leafCoordinates (forest : Nat) : List Nat :=
  (List.range 18).map fun i => forest / 2^(180-10*(i+1)) % 1024

theorem fresh_fields (f : View → ℚ) :
    expect (sampleBytes 64) (fun bs => f (parseDigest bs)) =
      mean (2^180) (fun forest => mean (2^32) (fun key => f ⟨leafCoordinates forest, key⟩)) := by
  rw [fresh_view, show (2:Nat)^212 = 2^180 * 2^32 by decide, mean_mul]
  apply mean_congr
  intro forest _
  apply mean_congr
  intro key hk
  simp only [unpackView, leafCoordinates, Nat.add_mul_div_left _ _ (by decide : 0 < 2^32),
    Nat.div_eq_of_lt hk, Nat.zero_add, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hk]

/-- Move the high nine bits of a uniform word into the three pruned fields.
The low 23 bits are the packed live index. -/
def spread (x : BitVec 32) :=
  (x &&& 0xfe00007f) ||| ((x &&& 0x3f80) <<< 1) ||| ((x &&& 0x7fc000) <<< 2) |||
    ((x &&& 0x800000) >>> 16) ||| ((x &&& 0x1000000) >>> 9)

private def compact (x : BitVec 32) :=
  (x &&& 0xfe00007f) ||| ((x &&& 0x7f00) >>> 1) ||| ((x &&& 0x1ff0000) >>> 2) |||
    ((x &&& 0x80) <<< 16) ||| ((x &&& 0x8000) <<< 9)

/-- Check a word permutation one output bit at a time in the kernel. -/
local macro "check_position_bits" : tactic => `(tactic|
  (apply BitVec.eq_of_getLsbD_eq
   intro i hi
   interval_cases i <;>
     simp (config := { ground := true }) [compact, spread, BitVec.getLsbD_shiftLeft,
       BitVec.getLsbD_ushiftRight]))

private theorem unspread (x : BitVec 32) : compact (spread x) = x := by
  check_position_bits

private theorem uncompacted (x : BitVec 32) : spread (compact x) = x := by
  check_position_bits

private def positionPermutation : Fin (2^32) ≃ Fin (2^32) where
  toFun x := (spread (.ofFin x)).toFin
  invFun x := (compact (.ofFin x)).toFin
  left_inv x := congrArg BitVec.toFin (unspread (.ofFin x))
  right_inv x := congrArg BitVec.toFin (uncompacted (.ofFin x))

def expandPosition (packed : Nat) := (spread (.ofNat 32 packed)).toNat

private theorem live_iff (i : Nat) (hi : i < 2^32) :
    omitted (expandPosition i) = 0 ↔ i / 2^23 = 0 := by
  let x := BitVec.ofNat 32 i
  have mask (y : BitVec 32) : spread y &&& 0xfe008080 = 0 ↔ y >>> 23 = 0 := by
    have extract : compact (spread y &&& 0xfe008080) >>> 23 = y >>> 23 := by
      check_position_bits
    have insert : spread ((y >>> 23) <<< 23) = spread y &&& 0xfe008080 := by
      check_position_bits
    constructor
    · intro h
      rw [← extract, h]
      rfl
    · intro h
      rw [← insert, h]
      rfl
  have word : x.toNat = i := Nat.mod_eq_of_lt hi
  change ((BitVec.ofNat 32 (spread x).toNat) &&& 0xfe008080).toNat = 0 ↔ _
  have zero (y : BitVec 32) : y.toNat = 0 ↔ y = 0 :=
    BitVec.toNat_inj (x := y) (y := (0 : BitVec 32))
  simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq, zero, mask]
  rw [← zero, BitVec.toNat_ushiftRight, word, Nat.shiftRight_eq_div_pow]

private theorem regular_mean (f : Nat → ℚ) :
    mean (2^32) (fun j => if omitted j = 0 then f j else 0) =
      mean (2^23) (fun k => f (expandPosition k)) / 512 := by
  let reward := fun j => if omitted j = 0 then f j else 0
  have perm := positionPermutation.sum_comp (fun j => reward j.val)
  change mean (2^32) reward = _
  calc
    _ = mean (2^32) (fun i => reward (expandPosition i)) := by
      unfold mean
      apply congrArg (fun v : ℚ => v / (↑((2:Nat)^32) : ℚ))
      refine perm.symm.trans (Finset.sum_congr rfl ?_)
      intro i _
      have same : BitVec.ofNat 32 i.val = BitVec.ofFin i :=
        BitVec.eq_of_toNat_eq (Nat.mod_eq_of_lt i.isLt)
      change reward (spread (BitVec.ofFin i)).toNat = reward (spread (BitVec.ofNat 32 i.val)).toNat
      rw [same]
    _ = mean 512 (fun gate => if gate = 0 then
        mean (2^23) (fun key => f (expandPosition key)) else 0) := by
      rw [show (2:Nat)^32 = 512 * 2^23 by decide, mean_mul]
      apply mean_congr
      intro gate hg
      by_cases zero : gate = 0
      · subst gate
        simp only [Nat.mul_zero, Nat.add_zero, ↓reduceIte]
        apply mean_congr
        intro key hk
        unfold reward
        rw [ite_eq_left ((live_iff key (by omega)).mpr (Nat.div_eq_of_lt hk))]
      · simp only [zero, ↓reduceIte]
        rw [← mean_const (2^23) (by decide) 0]
        apply mean_congr
        intro key hk
        have splitGate : (key + 2^23*gate) / 2^23 = gate := by omega
        unfold reward
        rw [ite_eq_right (fun h => zero (splitGate ▸ (live_iff _ (by omega)).mp h))]
    _ = _ := by simp [mean]

def gateCount : Mode → Nat
  | .regular => 512
  | .custody => 1

noncomputable def liveMean (mode : Mode) (test : List Nat → Nat → ℚ) :=
  mean (2^180) fun forest =>
    match mode with
    | .regular => mean (2^23) (fun k => test (leafCoordinates forest) (expandPosition k))
    | .custody => mean (2^32) (test (leafCoordinates forest))

theorem fresh_passing (mode : Mode) (test : List Nat → Nat → ℚ) :
    expect (sampleBytes 64) (fun bs =>
      let v := parseDigest bs
      if positionScore mode v.index = 0 then test v.leaves v.index else 0) =
      liveMean mode test / gateCount mode := by
  rw [fresh_fields (fun v => if positionScore mode v.index = 0 then test v.leaves v.index else 0)]
  cases mode with
  | custody => simp [positionScore, liveMean, gateCount]
  | regular =>
    change mean _ (fun forest => mean _ (fun j => if omitted j = 0 then test (leafCoordinates forest) j else 0)) = _
    simp_rw [regular_mean (test (leafCoordinates _))]
    unfold liveMean mean gateCount
    simp only [← Finset.sum_div]
    push_cast
    ring

/-- Condition only on the table after the inner SHA-512 call. This also covers
an outer input equal to the inner input or to any earlier honest or adversary
input. In that case the cached bytes determine the entire view. -/
theorem digest_history (st : Tables) (r pk msg : Bytes) (f : View → ℚ) :
    expect ((digest oracles r pk msg).run st) (fun out => f out.1) =
      expect ((query .sha512 (r ++ pk ++ label ++ msg)).run st) (fun ans =>
        match (ans.2.entries .sha512).lookup (r ++ pk.take 20 ++ ans.1 ++ zeros 4) with
        | some bytes => f (parseDigest bytes)
        | none => mean (2^212) (fun d => f (unpackView d))) := by
  change expect (((query .sha512 _).run st).bind _) _ = _
  rw [expect_bind]
  congr 1
  funext ⟨inner, after⟩
  let input := r ++ pk.take 20 ++ inner ++ zeros 4
  change expect (((query .sha512 input).run after).bind _) _ = _
  rw [expect_bind]
  cases h : (after.entries .sha512).lookup input with
  | some bytes => simp [query, StateT.run, input] at h ⊢; rw [h]; rfl
  | none =>
    change expect (match (after.entries .sha512).lookup input with
      | some out => Coins.result (out, after)
      | none => (sampleBytes 64).bind fun out => Coins.result (out, after.insert .sha512 input out))
      (fun ans => f (parseDigest ans.1)) =
        mean (2^212) (fun d => f (unpackView d))
    rw [h, expect_bind]
    exact fresh_view f

end Zpq.Game
end
