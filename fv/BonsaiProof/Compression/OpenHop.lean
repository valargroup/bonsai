import BonsaiProof.Compression.OpenReal
import BonsaiProof.Compression.OpenIdeal

/-!
# T-openPRE in the compression model: the ideal end of the twin and the bound of the hop

The ideal end of the twin, after the honest hash under the public seed and the hidden FORS
secrets (`openRunI`), and the bound of the hop with openings (`openErr`): `2^-160` times the
expected number of compression queries of the program at a FORS leaf in the ideal end.

- `prEvent_bind_le_mul_tsum`, `prEvent_two`: events after draws.
- `cvOf`, `openRunI`, `openErr`: the ideal end of the twin and **the bound of the hop**.
- `runO_gameOR`: the real end of the twin with a lazily sampled compression function, as the
  honest hash under the public seed followed by the twin from the table that it leaves.
- `safePtF_H`, `logOutside_probe_F`: the honest hash under the public seed logs no point of the
  class of the FORS leaves with the honest owner.
-/

open OracleSpec OracleComp ENNReal

namespace BonsaiProof.Compression

open BonsaiSpec BonsaiSpec.Scheme BonsaiSpec.Concrete.Blake2 BonsaiSpec.Security
  BonsaiSpec.Security.Compression BonsaiSpec.Security.Notions BonsaiProof.Scheme
  BonsaiProof.StandardModel BonsaiProof.StandardModel.Fors BonsaiProof.ROM

/-- A pointwise bound by an expectation over a second computation, after a first stage. -/
theorem prEvent_bind_le_mul_tsum {α β δ : Type} (mx : ProbComp α) (f : α → ProbComp β)
    (k : α → ProbComp δ) (p : β → Prop) (c : ℝ≥0∞) (φ : δ → ℝ≥0∞)
    (h : ∀ a ∈ support mx, Pr{let y ← f a}[p y] ≤ c * ∑' y, Pr{let u ← k a}[u = y] * φ y) :
    Pr{let y ← mx >>= f}[p y] ≤ c * ∑' y, Pr{let u ← mx >>= k}[u = y] * φ y := by
  rw [prEvent_bind_eq_tsum, tsum_prEvent_bind_mul, ← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun a => ?_
  by_cases ha : a ∈ support mx
  · rw [mul_left_comm c]
    exact mul_le_mul_right (h a ha) _
  · simp [prEvent_eq_zero_of_not_mem_support _ ha]

/-- An event after two draws is the event after their sequence. -/
theorem prEvent_two {α β : Type} (m : ProbComp α) (f : α → ProbComp β) (p : β → Prop) :
    Pr{let a ← m; let b ← f a}[p b] = Pr{let b ← m >>= f}[p b] := by
  simp only [map_bind]

/-- The chaining value after the seed block of `S` in a table. -/
noncomputable def cvOf (S : Node) (s : OCache) : Vector UInt32 8 :=
  (s.cache (.blake2s (seedQuery S))).getD junkS

/-- **The ideal end of the twin**, after the honest hash under the public seed and the hidden
FORS secrets. -/
noncomputable def openRunI (mode : Mode) (A : Security.Compression.Adversary) :
    ProbComp (OpenOut × OState LIdx) := do
  let S ← ($ᵗ Node : ProbComp Node)
  let z₁ ← runO (probe S) OwnedCache.empty
  let sec ← ($ᵗ (LIdx → Node) : ProbComp _)
  (simulateQ (idealO (ptO (cvOf S z₁.2)) sec) (simulateQ wrapO (openBody mode A S))).run
    ((z₁.2, ∅), fun _ => none, false)

/-- **The bound of the hop of T-openPRE**: `2^-160` times the expected number of compression
queries of the program at a FORS leaf in the ideal end. -/
noncomputable def openErr (mode : Mode) (A : Security.Compression.Adversary) : ℝ≥0∞ :=
  1 / 2 ^ 160 * ∑' z, Pr{let u ← openRunI mode A}[u = z] *
    (z.2.1.1.log.countP fun e => !e.1 && fShape e.2 : ℕ)

theorem runO_gameOR (mode : Mode) (A : Security.Compression.Adversary) :
    runO (gameOR mode A) OwnedCache.empty = (do
      let S ← ($ᵗ Node : ProbComp Node)
      let z₁ ← runO (probe S) OwnedCache.empty
      ($ᵗ (LIdx → Node) : ProbComp _) >>= fun sec =>
        runO ((simulateQ (opReal S sec) (openBody mode A S)).run fun _ => none) z₁.2) := by
  simp only [gameOR, runO_bind, runO_liftM, bind_map_left]

theorem safePtF_H (S : Node) (A : Address) (L R : Node) :
    SafePt fShape (Call.H S A L R).point :=
  safePtF_call _ fun _ _ _ e => by cases e

theorem logOutside_probe_F (S : Node) {z : Node × OCache}
    (hz : z ∈ support (runO (probe S) OwnedCache.empty)) : LogOutside fShape z.2 :=
  logOutside_runO (safeX_honQ (safePtF_H S _ _ _)) hz

end BonsaiProof.Compression
