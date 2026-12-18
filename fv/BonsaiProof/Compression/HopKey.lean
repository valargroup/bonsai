import BonsaiProof.Compression.TwinKey
import BonsaiProof.Compression.KeyBlockClass

/-!
# The hop for `K` in the compression model

The two ends of the hop for `K` (`BonsaiProof/Compression/TwinKey.lean`) as the two ends of
`BonsaiProof/Compression/KeyedHop.lean`, with one root and the 40-byte key `K`. The key has 320
bits, so the logged compressions of BLAKE2b are charged, whoever made them: the class of the hop
is no class of the budget of 160 bits.

- `prEvent_keyPtK_le`: a compression query is the compression of the block of a uniform `K`
  with probability at most `2^-320`.
- `prEvent_bind_le_add_const`: a hop after a common prefix, with a constant.
- `keyErr`, `prTrue_gameKR_le`, `hop_key`: the hop for `K`.
-/

open OracleSpec OracleComp ENNReal

namespace BonsaiProof.Compression

open BonsaiSpec BonsaiSpec.Scheme BonsaiSpec.Concrete.Blake2 BonsaiSpec.Security
  BonsaiSpec.Security.Compression BonsaiSpec.Security.Notions BonsaiProof.Scheme
  BonsaiProof.StandardModel BonsaiProof.ROM

/-- A compression query is the compression of the block of a uniform 40-byte key from the
initial chaining value of the seed derivations with probability at most `2^-320`. -/
theorem prEvent_keyPtK_le (x : Security.Compression.Query) :
    Pr{let K ← ($ᵗ Vector UInt8 40 : ProbComp _)}[
      ∃ _ : Unit, ∃ tf : Tf, x = .blake2b ⟨ivK, kbK K, tf.1, tf.2⟩] ≤ 1 / 2 ^ 320 := by
  by_cases hx : ∃ K₀, ∃ tf : Tf, x = .blake2b ⟨ivK, kbK K₀, tf.1, tf.2⟩
  · obtain ⟨K₀, tf₀, rfl⟩ := hx
    refine (prEvent_mono _ _ (fun K : Vector UInt8 40 => K = K₀) fun K hK => ?_).trans ?_
    · obtain ⟨-, tf, h⟩ := hK
      exact (block_key_inj (by decide) (by decide)
        (congrArg Input.m (Query.blake2b.inj h))).symm
    · have h8 : Nat.card UInt8 = 2 ^ 8 := by
        rw [Nat.card_eq_fintype_card, ← FinEnum.card_eq_fintypeCard, FinEnum.card_UInt8]
      rw [SampleableType.prEvent_uniformSample_eq_singleton_natCard, Nat.card_arrayVector, h8,
        ← pow_mul, one_div, Nat.cast_pow, Nat.cast_ofNat]
  · refine le_of_eq_of_le (prEvent_eq_zero_of_forall_mem_support _ _ fun K _ hK => ?_) zero_le
    obtain ⟨-, tf, h⟩ := hK
    exact hx ⟨K, tf, h⟩

/-- A hop after a common prefix, with a constant. -/
theorem prEvent_bind_le_add_const {α β γ : Type} (mx : ProbComp α) (f : α → ProbComp β)
    (g : α → ProbComp γ) (p : β → Prop) (r : γ → Prop) (C : ℝ≥0∞)
    (h : ∀ a ∈ support mx, Pr{let y ← f a}[p y] ≤ Pr{let y ← g a}[r y] + C) :
    Pr{let y ← mx >>= f}[p y] ≤ Pr{let y ← mx >>= g}[r y] + C := by
  have hC : ∀ {δ : Type} (my : ProbComp δ), 1 * ∑' y, Pr{let u ← my}[u = y] * C = C :=
    fun my => by
      rw [one_mul, tsum_prEvent_mul_of_const_on_support my (f := fun _ => C) (fun _ _ => rfl)]
  have := prEvent_bind_le_add_tsum mx f g p r 1 (fun _ => C) fun a ha => by
    rw [hC]
    exact h a ha
  rwa [hC] at this

/-- **The bound of the hop for `K`**: `2^-320` for each compression of BLAKE2b, and `2^-512`
for each pair of a hidden call inside a chain and a compression of BLAKE2b, another such hidden
call or the root. -/
noncomputable def keyErr (nP nL : ℕ) : ℝ≥0∞ :=
  1 / 2 ^ 320 * nL + 1 / 2 ^ 512 * (nP * (nL + nP + 1) : ℕ)

/-- **The hop for `K` with a lazily sampled compression function.** The numbers `nP` and `nL`
bound the hidden calls inside chains and the compressions of BLAKE2b of the program from the
public seed. -/
theorem prTrue_gameKR_le (mode : Mode) (A : Security.Compression.Adversary) {nP nL : ℕ}
    (hP : ∀ S, IsQueryBoundP (simulateQ (wrapG keyCalls) (keyProg mode A S)) (isMid · = true) nP)
    (hL : ∀ S, IsQueryBoundP (simulateQ (wrapG keyCalls) (keyProg mode A S))
      (isCompBK · = true) nL) :
    prTrue ((simulateQ implR (gameKR mode A)).run' ∅) ≤
      prTrue ((simulateQ implR (gameKI mode A)).run' ∅) + keyErr nP nL := by
  rw [prTrue, prTrue, prEvent_implR_eq, prEvent_implR_eq]
  simp only [gameKR, gameKI, runO_bind, runO_liftM, bind_map_left]
  refine prEvent_bind_le_add_const _ _ _ _ _ _ fun S _ => ?_
  refine prEvent_bind_le_add_const _ _ _ _ _ _ fun z₁ hz₁ => ?_
  have hcov : z₁.2.Covered := (probe_spec S hz₁).2
  have h := prEvent_keyed_le_lazy keyCalls (ms := ($ᵗ Vector UInt8 40 : ProbComp _)) clsB
    [ivK] (fun _ _ _ => rfl) (fun _ => List.mem_singleton_self _) prEvent_keyPtK_le
    (fun _ _ _ => rfl) prEvent_cvB_eq_le (keyProg mode A S) hcov (hP S) (hL S)
    fun y => y.1 = true
  refine h.trans (add_le_add le_rfl ?_)
  rw [bLog_probe S hz₁, zero_add, keyErr]
  refine add_le_add (mul_le_mul_right ?_ _) le_rfl
  refine tsum_prEvent_mul_le_of_forall_mem_support _ fun z hz => ?_
  have hl := length_bLog_kLazy_le keyCalls (keyProg mode A S) z₁.2 (hL S) hz
  rw [bLog_probe S hz₁, zero_add] at hl
  rw [countP_clsB]
  exact Nat.cast_le.mpr hl

/-- **The hop for `K` in the compression model.** The real experiment of the reduction for `K`
is won, on the average over the compression tables, with at most the average probability of the
ideal experiment plus `keyErr`. -/
theorem hop_key {mode : Mode} {A : Security.Compression.Adversary} {nP nL : ℕ}
    (hP : ∀ S, IsQueryBoundP (simulateQ (wrapG keyCalls) (keyProg mode A S)) (isMid · = true) nP)
    (hL : ∀ S, IsQueryBoundP (simulateQ (wrapG keyCalls) (keyProg mode A S))
      (isCompBK · = true) nL) :
    avg (fun g => prTrue ((prfK (hashesAt g)).prfRealExperiment
        (redK (hashesAt g) mode (stdAdv g A)))) ≤
      avg (fun g => prTrue (PRFScheme.prfIdealExperiment
        (redK (hashesAt g) mode (stdAdv g A)))) + keyErr nP nL :=
  hop_key_of_ends (prTrue_gameKR_le mode A hP hL)

end BonsaiProof.Compression
