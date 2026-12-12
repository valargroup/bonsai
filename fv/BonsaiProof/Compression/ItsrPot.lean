import BonsaiProof.Compression.HopSeed

/-!
# A potential in expectation for programs with a state

The bounds of the compression model so far charge an event to the compression queries of a class
by a potential that grows by a fixed amount at every sample (`Credit`). For the randomizer that
the adversary prepared (ITSR) the potential is a supermartingale only in expectation: a pending
point is cancelled, or hit, by a later uniform draw of the signer. This file has the form of that
argument for programs over the oracles of the proof with a state, against the lazily sampled
compression function with owners.

`Pot Inv Φ C ε X` says that from every state with the invariant `Inv`, the program `X` keeps the
invariant, and the expected potential `Φ` after `X` plus `ε` times the count `C` before is at
most `ε` times the expected count after plus the potential before:

  `E[Φ after] + ε · C before ≤ ε · E[C after] + Φ before`.

So the potential is a supermartingale up to `ε` for each unit of the count.

- `tsum_prEvent_mul_ne_top`: the expectation of a finite function is finite.
- `Pot.pure`, `Pot.bind`: the property composes (one cancellation of finite expectations).
- `potB`: the property as a `Budget`, so that the transfer lemmas of
  `BonsaiProof/Compression/TwinBudget.lean` apply (`simulateQ_zero`, `writerT`, `natural`).
- `Pot.of_sm`: a program that does not change the count and does not raise the expected
  potential.
- `Pot.prEvent_le`: **the bound.** An event that the potential dominates has probability at most
  `ε` times the expected count, from a state with potential and count zero.
-/

open OracleSpec OracleComp ENNReal

namespace BonsaiProof.Compression

open BonsaiSpec BonsaiSpec.Scheme BonsaiSpec.Security BonsaiSpec.Security.Compression
  BonsaiProof.ROM

/-- The expectation of a finite function is finite. -/
theorem tsum_prEvent_mul_ne_top {α : Type} (mx : ProbComp α) (f : α → ℝ≥0∞)
    (hf : ∀ x, f x ≠ ⊤) : ∑' x, Pr{let y ← mx}[y = x] * f x ≠ ⊤ := by
  induction mx using OracleComp.inductionOn with
  | pure a =>
    rw [tsum_prEvent_pure_mul]
    exact hf a
  | query_bind t k ih =>
    rw [tsum_prEvent_bind_mul, tsum_fintype]
    exact ENNReal.sum_ne_top.mpr fun u _ =>
      ENNReal.mul_ne_top (ne_top_of_le_ne_top one_ne_top (prEvent_le_one _)) (ih u)

section Pot

variable {σ : Type} (Inv : σ → OCache → Prop) (Φ : σ → OCache → ℝ≥0∞) (C : OCache → ℕ)
  (ε : ℝ≥0∞)

/-- **The potential property of a program with a state.** From every state with the invariant,
the program keeps the invariant, and the expected potential after it plus `ε` times the count
before is at most `ε` times the expected count after plus the potential before. -/
def Pot {α : Type} (X : StateT σ (OracleComp xSpec) α) : Prop :=
  ∀ st s, Inv st s →
    (∀ y ∈ support (runO (X.run st) s), Inv y.1.2 y.2) ∧
    (∑' y, Pr{let u ← runO (X.run st) s}[u = y] * Φ y.1.2 y.2) + ε * C s ≤
      ε * (∑' y, Pr{let u ← runO (X.run st) s}[u = y] * (C y.2 : ℝ≥0∞)) + Φ st s

variable {Inv Φ C ε}

theorem Pot.pure {α : Type} (a : α) :
    Pot Inv Φ C ε (pure a : StateT σ (OracleComp xSpec) α) := fun st s hs => by
  rw [StateT.run_pure, runO_pure]
  refine ⟨fun y hy => ?_, ?_⟩
  · rw [support_pure, Set.mem_singleton_iff] at hy
    rw [hy]
    exact hs
  · rw [tsum_prEvent_pure_mul, tsum_prEvent_pure_mul, add_comm]

theorem Pot.bind (hΦ : ∀ st s, Φ st s ≠ ⊤) (hε : ε ≠ ⊤) {α β : Type}
    {X : StateT σ (OracleComp xSpec) α} {f : α → StateT σ (OracleComp xSpec) β}
    (hX : Pot Inv Φ C ε X) (hf : ∀ a, Pot Inv Φ C ε (f a)) : Pot Inv Φ C ε (X >>= f) :=
  fun st s hs => by
  obtain ⟨hinv, hpot⟩ := hX st s hs
  rw [StateT.run_bind, runO_bind]
  refine ⟨fun z hz => ?_, ?_⟩
  · obtain ⟨y, hy, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
    exact (hf y.1.1 y.1.2 y.2 (hinv y hy)).1 z hz
  · rw [tsum_prEvent_bind_mul, tsum_prEvent_bind_mul]
    set mx := runO (X.run st) s with hmx
    set A : (α × σ) × OCache → ℝ≥0∞ := fun y =>
      ∑' z, Pr{let u ← runO ((f y.1.1).run y.1.2) y.2}[u = z] * Φ z.1.2 z.2 with hA
    set B : (α × σ) × OCache → ℝ≥0∞ := fun y =>
      ∑' z, Pr{let u ← runO ((f y.1.1).run y.1.2) y.2}[u = z] * (C z.2 : ℝ≥0∞) with hB
    have h1 : (∑' y, Pr{let u ← mx}[u = y] * A y) +
        ε * (∑' y, Pr{let u ← mx}[u = y] * (C y.2 : ℝ≥0∞)) ≤
        ε * (∑' y, Pr{let u ← mx}[u = y] * B y) +
          ∑' y, Pr{let u ← mx}[u = y] * Φ y.1.2 y.2 := by
      rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left, ← tsum_add, ← tsum_add]
      refine tsum_le_tsum fun y => ?_
      by_cases hy : y ∈ support mx
      · have h := (hf y.1.1 y.1.2 y.2 (hinv y hy)).2
        calc Pr{let u ← mx}[u = y] * A y + ε * (Pr{let u ← mx}[u = y] * (C y.2 : ℝ≥0∞))
            = Pr{let u ← mx}[u = y] * (A y + ε * C y.2) := by ring
          _ ≤ Pr{let u ← mx}[u = y] * (ε * B y + Φ y.1.2 y.2) := mul_le_mul_right h _
          _ = _ := by ring
      · simp [prEvent_eq_zero_of_not_mem_support mx hy]
    set K : ℝ≥0∞ := ε * (∑' y, Pr{let u ← mx}[u = y] * (C y.2 : ℝ≥0∞)) +
      ∑' y, Pr{let u ← mx}[u = y] * Φ y.1.2 y.2 with hK
    have hKt : K ≠ ⊤ := ENNReal.add_ne_top.mpr
      ⟨ENNReal.mul_ne_top hε (tsum_prEvent_mul_ne_top mx _ fun _ => ENNReal.natCast_ne_top _),
        tsum_prEvent_mul_ne_top mx _ fun y => hΦ _ _⟩
    refine (ENNReal.add_le_add_iff_right hKt).mp ?_
    calc (∑' y, Pr{let u ← mx}[u = y] * A y) + ε * C s + K
        = ((∑' y, Pr{let u ← mx}[u = y] * A y) +
            ε * (∑' y, Pr{let u ← mx}[u = y] * (C y.2 : ℝ≥0∞))) +
          ((∑' y, Pr{let u ← mx}[u = y] * Φ y.1.2 y.2) + ε * C s) := by
          rw [hK]
          ring
      _ ≤ (ε * (∑' y, Pr{let u ← mx}[u = y] * B y) +
            ∑' y, Pr{let u ← mx}[u = y] * Φ y.1.2 y.2) +
          (ε * (∑' y, Pr{let u ← mx}[u = y] * (C y.2 : ℝ≥0∞)) + Φ st s) :=
          add_le_add h1 hpot
      _ = _ := by
          rw [hK]
          ring

/-- **The potential property as a budget** of the programs with a state. The number is not
used. -/
def potB (Inv : σ → OCache → Prop) (Φ : σ → OCache → ℝ≥0∞) (C : OCache → ℕ) (ε : ℝ≥0∞)
    (hΦ : ∀ st s, Φ st s ≠ ⊤) (hε : ε ≠ ⊤) : Budget (StateT σ (OracleComp xSpec)) where
  B _ X := Pot Inv Φ C ε X
  pure' a := Pot.pure a
  bind' h hf := Pot.bind hΦ hε h hf
  mono _ h := h

/-- **A program that keeps the count and does not raise the expected potential** has the
potential property. -/
theorem Pot.of_sm {α : Type} {X : StateT σ (OracleComp xSpec) α}
    (h : ∀ st s, Inv st s →
      (∀ y ∈ support (runO (X.run st) s), Inv y.1.2 y.2 ∧ C s ≤ C y.2) ∧
      (∑' y, Pr{let u ← runO (X.run st) s}[u = y] * Φ y.1.2 y.2) ≤ Φ st s) :
    Pot Inv Φ C ε X := fun st s hs => by
  obtain ⟨h1, h2⟩ := h st s hs
  refine ⟨fun y hy => (h1 y hy).1, ?_⟩
  rw [add_comm]
  refine add_le_add ?_ h2
  refine mul_le_mul_right ?_ _
  calc (C s : ℝ≥0∞) = ∑' y, Pr{let u ← runO (X.run st) s}[u = y] * (C s : ℝ≥0∞) := by
        rw [ENNReal.tsum_mul_right, tsum_prEvent_eq_one, one_mul]
    _ ≤ _ := tsum_prEvent_mul_le_tsum_of_support _ fun y hy => Nat.cast_le.mpr (h1 y hy).2

/-- **The bound.** From a state with the invariant, potential zero and count zero, an event of
the final state on which the potential is at least 1 has probability at most `ε` times the
expected count. -/
theorem Pot.prEvent_le {α : Type} {X : StateT σ (OracleComp xSpec) α} (hX : Pot Inv Φ C ε X)
    {st : σ} {s : OCache} (hs : Inv st s) (hΦ0 : Φ st s = 0) (hC0 : C s = 0)
    (E : (α × σ) × OCache → Prop)
    (hE : ∀ y ∈ support (runO (X.run st) s), E y → 1 ≤ Φ y.1.2 y.2) :
    Pr{let y ← runO (X.run st) s}[E y] ≤
      ε * ∑' y, Pr{let u ← runO (X.run st) s}[u = y] * (C y.2 : ℝ≥0∞) := by
  classical
  have h := (hX st s hs).2
  rw [hΦ0, hC0, Nat.cast_zero, mul_zero, add_zero, add_zero] at h
  refine le_trans ?_ h
  rw [prEvent_eq_tsum_ite]
  refine tsum_le_tsum fun y => ?_
  by_cases hy : y ∈ support (runO (X.run st) s)
  · split
    · rename_i hEy
      calc Pr{let u ← runO (X.run st) s}[u = y]
          = Pr{let u ← runO (X.run st) s}[u = y] * 1 := (mul_one _).symm
        _ ≤ _ := mul_le_mul_right (hE y hy hEy) _
    · exact zero_le
  · simp [prEvent_eq_zero_of_not_mem_support _ hy]

end Pot

end BonsaiProof.Compression
