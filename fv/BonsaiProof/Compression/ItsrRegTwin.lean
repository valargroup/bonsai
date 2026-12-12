import BonsaiProof.Compression.ItsrRegSign
import BonsaiProof.Compression.ItsrTwin
import BonsaiProof.Compression.KeyedCounts
import BonsaiProof.ROM.AcceptanceProbability

/-!
# The prepared randomizers of ITSR in `game3`, regular keys

`game3` with its recorded second stage (`sibTwin`), for a regular key and a lazily sampled
compression function: the probability that the final of D of an accepted randomizer was sampled
by the adversary, in a state without a collision of the 512-bit chaining values, is at most
`2 · 2^-160` times the class count of the finals of D, for a run that logs fewer than `2^159`
compressions of BLAKE2b.

The factor 2 is `2^160 / (2^160 − (N + 1))` for `N + 1 ≤ 2^159`: a pending final of D waits for
every candidate of the randomizer search of its message, and the search ends at a candidate with
the probability `2^-9` of a live position only if the final of D of the candidate is a fresh
sample. It is a weight on the finals of D, not a summand.

- `prEvent_accD_live`: the digest of a uniform chaining value has a live position with
  probability `2^-9`.
- `wReg_mul`, `wReg_acc`: the weight `2^-150` of a pending final.
- `keyShape_of_dFinal`: a final of D is in no other class of BLAKE2b.
- `potR_bodyS`: the second stage after the root has the potential property.
- `prEvent_guessT_of_potR`: the bound for the twin, for a weight with the potential property.
- `prEvent_guess_regular_le`, `prEvent_guess_regular_le_g3CountW`: **the bound for the twin.**
- `kN_succ_le`: the budget of the log holds with `N = kN q qs` for `q ≤ 2^158` and `qs ≤ 2^21`.
-/

open OracleSpec OracleComp ENNReal

namespace BonsaiProof.Compression

open BonsaiSpec BonsaiSpec.Scheme BonsaiSpec.Concrete.Blake2 BonsaiSpec.Security
  BonsaiSpec.Security.Compression BonsaiSpec.Security.Notions BonsaiProof.Scheme
  BonsaiProof.StandardModel BonsaiProof.StandardModel.Itsr BonsaiProof.ROM

/-! ## The constants -/

/-- **The digest of a uniform chaining value has a live position with probability `2^-9`.** -/
theorem prEvent_accD_live {mode : Mode} (hm : mode = .regular) :
    Pr{let u ← ($ᵗ CvB : ProbComp CvB)}[accD mode (digest 64 u) = true] = 1 / 2 ^ 9 := by
  have e : ∀ D : Vector UInt8 64, accD mode D = isLive (positionJ D) := fun D => by
    rw [accD, hm]
    rfl
  have h := digest64_uniform.prEvent_eq (fun D => isLive (positionJ D) = true)
  rw [prEvent_map] at h
  rw [← AcceptanceProbability.prEvent_isLive_positionJ, ← h]
  exact prEvent_congr _ _ _ fun u => by rw [e]

theorem inv_two_pow_mul (a b : ℕ) : ((2 : ℝ≥0∞) ^ a)⁻¹ * (2 ^ b)⁻¹ = (2 ^ (a + b))⁻¹ := by
  rw [← ENNReal.mul_inv (Or.inl (by simp)) (Or.inl (by simp)), ← pow_add]

/-- The weight `2^-150` of a pending final times the probability `2^-9` of a live position is
`2 · 2^-160`. -/
theorem wReg_mul : (1 / 2 ^ 150 : ℝ≥0∞) * (1 / 2 ^ 9) = 2 * (1 / 2 ^ 160) := by
  rw [one_div, one_div, one_div, inv_two_pow_mul]
  have e : (2 : ℝ≥0∞) ^ 160 = 2 * 2 ^ 159 := by rw [← pow_succ']
  rw [e, ENNReal.mul_inv (Or.inl (by simp)) (Or.inl (by simp)), ← mul_assoc,
    ENNReal.mul_inv_cancel (by simp) (by simp), one_mul]

/-- The weight `2^-150` of a pending final times the probability that a new candidate is
accepted is at least `2^-160`, for `N + 1 ≤ 2^159` known randomizers. -/
theorem wReg_acc {N : ℕ} (hN : N + 1 ≤ 2 ^ 159) :
    (1 / 2 ^ 160 : ℝ≥0∞) ≤
      1 / 2 ^ 150 * (1 / 2 ^ 9 * (1 - ((N + 1 : ℕ) : ℝ≥0∞) * (1 / 2 ^ 160))) := by
  have h1 : ((N + 1 : ℕ) : ℝ≥0∞) * (1 / 2 ^ 160) ≤ 2⁻¹ := by
    calc ((N + 1 : ℕ) : ℝ≥0∞) * (1 / 2 ^ 160) ≤ ((2 ^ 159 : ℕ) : ℝ≥0∞) * (1 / 2 ^ 160) :=
          mul_le_mul_left (Nat.cast_le.mpr hN) _
      _ = 2⁻¹ := by
          have e : (2 : ℝ≥0∞) ^ 160 = 2 ^ 159 * 2 := by rw [← pow_succ]
          rw [Nat.cast_pow, Nat.cast_ofNat, one_div, e,
            ENNReal.mul_inv (Or.inl (by simp)) (Or.inl (by simp)), ← mul_assoc,
            ENNReal.mul_inv_cancel (by simp) (by simp), one_mul]
  have h2 : (2⁻¹ : ℝ≥0∞) ≤ 1 - ((N + 1 : ℕ) : ℝ≥0∞) * (1 / 2 ^ 160) := by
    calc (2⁻¹ : ℝ≥0∞) = 1 - 2⁻¹ := ENNReal.one_sub_inv_two.symm
      _ ≤ _ := tsub_le_tsub_left h1 _
  calc (1 / 2 ^ 160 : ℝ≥0∞) = 1 / 2 ^ 150 * (1 / 2 ^ 9 * 2⁻¹) := by
        have e : (2⁻¹ : ℝ≥0∞) = (2 ^ 1)⁻¹ := by rw [pow_one]
        rw [one_div, one_div, one_div, e, inv_two_pow_mul, inv_two_pow_mul]
    _ ≤ _ := mul_le_mul_right (mul_le_mul_right h2 _) _

/-- A final of D is no key block of a role of SK.prf: the weight on the finals of D is the only
weight of the classes of BLAKE2b at such a query. -/
theorem keyShape_of_dFinal {x : Security.Compression.Query} (h : dFinal x = true) :
    keyShape x = false := by
  cases x with
  | blake2s _ => rfl
  | blake2b x =>
    simp only [dFinal, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [keyShape, decide_eq_false_iff_not]
    rintro ⟨r, k, hr, -⟩
    rw [h.2] at hr
    revert hr
    cases r <;> decide

/-! ## The second stage -/

section Stage

variable (mode : Mode) (A : Security.Compression.Adversary) (S : Node) (sec : Address → Node)
  (sib : Address → Vector UInt8 64)

/-- **The second stage after the root has the potential property** of the prepared
randomizers, for a regular key, with the weight `2^-150` of a pending final and `2 · 2^-160` for
each final of D that the adversary samples. -/
theorem potR_bodyS (hm : mode = .regular) {N : ℕ} (hN : N + 1 ≤ 2 ^ 159) (root : Node) :
    Pot (InvReg mode ⟨S, root⟩) (phiR mode ⟨S, root⟩ N (1 / 2 ^ 150)) cntD
      (1 / 2 ^ 150 * (1 / 2 ^ 9)) (bodyS mode A S sec sib root) := by
  have hmode : mode ≠ .custody := by
    rw [hm]
    decide
  have hw : (1 / 2 ^ 150 : ℝ≥0∞) ≠ ⊤ := by simp
  have hpt : (1 / 2 ^ 9 : ℝ≥0∞) ≠ ⊤ := by simp
  have hp := (prEvent_accD_live hm).le
  have hpl := (prEvent_accD_live hm).ge
  let b := potB (InvReg mode ⟨S, root⟩) (phiR mode ⟨S, root⟩ N (1 / 2 ^ 150)) cntD
    (1 / 2 ^ 150 * (1 / 2 ^ 9)) (phiR_ne_top hw) (ENNReal.mul_ne_top hw hpt)
  have hl : ∀ {α : Type} (Y : OracleComp xSpec α),
      b.B 0 (liftM Y : StateT prfSpec.QueryCache (OracleComp xSpec) α) := fun Y =>
    potR_liftM hw hpt hp Y
  have hsgn : ∀ M, b.B 0 (sgn3X mode S sec sib root M) := fun M =>
    potR_sgn3X hmode hw hpt hp M (fun s => prEvent_pendM_le mode ⟨S, root⟩ s M)
      fun s hcov ho => (wReg_acc hN).trans (mul_le_mul_right
        (prAcc_ge mode ⟨S, root⟩ M hcov (not_lt.mp ho) hpl) _)
  exact b.zero_bind (b.forgeRunC_zero _ _ _ (fun t => hl (unifX t)) (fun x => hl (compX x))
    hsgn _ A) fun z => b.zero_bind (hl _) fun vt => b.pure' _

end Stage

/-! ## The twin -/

/-- A clean state has the invariant of the candidates, without candidates. -/
theorem invReg_of_clean (mode : Mode) (pk : PublicKey) {s : OCache} (hs : Clean s) :
    InvReg mode pk (∅ : prfSpec.QueryCache) s :=
  ⟨invRand_of_clean mode pk hs, fun _ _ _ h => by cases h⟩

/-- The bound for the second stage, from a clean state, for a weight with the potential
property: the event of a prepared randomizer in a state within the budget of the log. -/
theorem prEvent_guess_of_potR {mode : Mode} {A : Security.Compression.Adversary} {S : Node}
    {sec : Address → Node} {sib : Address → Vector UInt8 64} (N : ℕ) (w ε : ℝ≥0∞)
    (hpot : ∀ root, Pot (InvReg mode ⟨S, root⟩) (phiR mode ⟨S, root⟩ N w) cntD ε
      (bodyS mode A S sec sib root)) {s₁ : OCache} (hs : Clean s₁) :
    Pr{let z ← runO (g3Stage mode A sec sib S) s₁}[
        Guess mode ⟨S, z.1.1⟩ z.1.2.1.2 z.2 ∧ ¬ Bad512 z.2 ∧ ¬ OverB N z.2] ≤
      ε * ∑' z, Pr{let u ← runO (g3Stage mode A sec sib S) s₁}[u = z] *
        (cntD z.2 : ℝ≥0∞) := by
  classical
  rw [g3Stage_eq_bodyS, runO_bind, prEvent_bind_eq_tsum, tsum_prEvent_bind_mul,
    ← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun y => ?_
  rw [mul_left_comm]
  by_cases hy : y ∈ support (runO (root3X mode S sec sib) s₁)
  · refine mul_le_mul_right ?_ _
    have hc : Clean y.2 := clean_of_noDirect (direct_root3X mode S sec sib) hs hy
    rw [runO_map, prEvent_map, tsum_prEvent_map_mul]
    exact (hpot y.1).prEvent_le (invReg_of_clean mode ⟨S, y.1⟩ hc)
      (le_antisymm ((phiR_le _ _).trans (phiI_of_clean mode ⟨S, y.1⟩ w hc).le) zero_le)
      (cntD_of_clean hc)
      (fun z => Guess mode ⟨S, y.1⟩ z.1.2 z.2 ∧ ¬ Bad512 z.2 ∧ ¬ OverB N z.2) (fun z _ hz => by
        rw [phiR, ite_eq_right hz.2.2, phiI, ite_eq_right hz.2.1, ite_eq_left hz.1]
        exact le_self_add)
  · simp [prEvent_eq_zero_of_not_mem_support _ hy]

/-- **The bound for the twin, for a weight with the potential property**: the event of a
prepared randomizer in a state within the budget of the log. -/
theorem prEvent_guessT_of_potR (mode : Mode) (A : Security.Compression.Adversary) (N : ℕ)
    (w ε : ℝ≥0∞)
    (hpot : ∀ S sec sib root, Pot (InvReg mode ⟨S, root⟩) (phiR mode ⟨S, root⟩ N w) cntD ε
      (bodyS mode A S sec sib root)) :
    Pr{let z ← runO (sibTwin mode A) OwnedCache.empty}[
        GuessT mode z.1 z.2 ∧ ¬ Bad512 z.2 ∧ ¬ OverB N z.2] ≤
      ε * classCount dFinal (sibTwin mode A) := by
  rw [classCount, sibTwin, runO_bind, prEvent_bind_eq_tsum, tsum_prEvent_bind_mul,
    ← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun y => ?_
  rw [mul_left_comm]
  by_cases hy : y ∈ support (runO g3First OwnedCache.empty)
  · refine mul_le_mul_right ?_ _
    have hc : Clean y.2 := clean_g3First hy
    have h := prEvent_guess_of_potR N w ε (hpot y.1.1 y.1.2.1 y.1.2.2) hc
    rw [← runO_recd, prEvent_map, tsum_prEvent_map_mul] at h
    rw [runO_map, prEvent_map, tsum_prEvent_map_mul]
    exact h
  · simp [prEvent_eq_zero_of_not_mem_support _ hy]

/-- **The prepared randomizers of ITSR, regular keys.** In `game3` with its recorded second
stage and a lazily sampled compression function, for a run that logs at most `N` compressions
of BLAKE2b with `N + 1 ≤ 2^159`, the probability that the final of D of a candidate of the
signer was sampled by the adversary, in a state without a collision of the 512-bit chaining
values, is at most `2 · 2^-160` times the class count of the finals of D. -/
theorem prEvent_guess_regular_le {mode : Mode} (hm : mode = .regular)
    (A : Security.Compression.Adversary) {N : ℕ} (hN : N + 1 ≤ 2 ^ 159)
    (hL : ∀ z ∈ support (runO (sibTwin mode A) OwnedCache.empty), (bLog z.2.log).length ≤ N) :
    Pr{let z ← runO (sibTwin mode A) OwnedCache.empty}[
        GuessT mode z.1 z.2 ∧ ¬ Bad512 z.2] ≤
      2 * (1 / 2 ^ 160) * classCount dFinal (sibTwin mode A) := by
  rw [← wReg_mul]
  refine (prEvent_mono_of_support _ _ _ fun z hz h => ?_).trans
    (prEvent_guessT_of_potR mode A N _ _ fun S sec sib root =>
      potR_bodyS mode A S sec sib hm hN root)
  exact ⟨h.1, h.2, not_lt.mpr (hL z hz)⟩

/-- The same with the recorded count of `game3`: weight 2 on the finals of D. -/
theorem prEvent_guess_regular_le_g3CountW {mode : Mode} (hm : mode = .regular)
    (A : Security.Compression.Adversary) {N : ℕ} (hN : N + 1 ≤ 2 ^ 159)
    (hL : ∀ z ∈ support (runO (sibTwin mode A) OwnedCache.empty), (bLog z.2.log).length ≤ N) :
    Pr{let z ← runO (sibTwin mode A) OwnedCache.empty}[
        GuessT mode z.1 z.2 ∧ ¬ Bad512 z.2] ≤
      2 * (1 / 2 ^ 160) * g3CountW mode A (fun x => if dFinal x = true then 1 else 0) :=
  (prEvent_guess_regular_le hm A hN hL).trans
    (mul_le_mul_right (classCount_sibTwin_le mode A dFinal) _)

/-- The budget of the log for an adversary within `2^158` compressions and the signing budget
of a regular key: `kN q qs + 1 ≤ 2^159`. -/
theorem kN_succ_le {q qs : ℕ} (hq : q ≤ 2 ^ 158) (hqs : qs ≤ 2 ^ 21) :
    kN q qs + 1 ≤ 2 ^ 159 := by
  have h : qs * 2 ^ 96 ≤ 2 ^ 21 * 2 ^ 96 := Nat.mul_le_mul_right _ hqs
  rw [kN]
  omega

end BonsaiProof.Compression
