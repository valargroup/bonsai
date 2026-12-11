import BonsaiProof.StandardModel.WinSplitWots

/-!
# T6-B: the exhaustion term

The probability that an honest counter search of the key is exhausted, as a function of the hash
family and the key mode alone. Compositional finish.

Source: Theorem T8 of `fv/sphincs-roadmap.typ` (the counter search of WOTS+C may fail; its
exhaustion is bounded separately).

`exhaustion H mode` is the probability, over a uniform public seed and uniform tables of secrets
and derived siblings, that some one-time key at a leaf of a built slice has no qualifying counter
for the node that it signs. It is the probability of `AnyExhaustedEv` in `game3`, for every
adversary (`prEvent_anyExhausted`): the event is fixed before the adversary runs.
-/

open OracleSpec OracleComp ENNReal

namespace BonsaiProof.StandardModel

open BonsaiSpec BonsaiSpec.Security BonsaiSpec.Scheme BonsaiProof.Scheme

/-- Some one-time key at a leaf of a built slice of the key with public seed `S` and tables
`sec` and `sib` has an exhausted honest counter search. -/
def Exhausted (H : Hashes Id) (mode : Mode) (S : Node) (sec : Address → Node)
    (sib : Address → Vector UInt8 64) : Prop :=
  ∃ p : Position, Live (seeds0 mode S) p ∧
    Honest.counter (hk H S sec sib) (seeds0 mode S) p = none

/-- **The exhaustion term of T6-B**: the probability that a key with a uniform public seed and
uniform tables has an exhausted honest counter search. -/
noncomputable def exhaustion (H : Hashes Id) (mode : Mode) : ℝ≥0∞ :=
  Pr{let S ← $ᵗ Node
     let sec ← $ᵗ (Address → Node)
     let sib ← $ᵗ (Address → Vector UInt8 64)}[Exhausted H mode S sec sib]

/-- Computations of propositions that are equal in distribution have the same probability. -/
theorem prEvent_congr_evalDistEq {mx my : ProbComp Prop} (h : mx =ᵈ my) :
    prEvent mx = prEvent my := by
  simpa using h.prEvent_eq id

/-- The event `AnyExhaustedEv` of `game3` has the probability `exhaustion`, whatever the
adversary. -/
theorem prEvent_anyExhausted (H : Hashes Id) (mode : Mode) (A : Adversary) :
    Pr{let o ← game3 H mode A}[AnyExhaustedEv H mode o] = exhaustion H mode := by
  refine prEvent_congr_evalDistEq ?_
  unfold game3
  simp only [map_bind, map_pure]
  refine EvalDistEq.bind_right _ fun S => EvalDistEq.bind_right _ fun sec => ?_
  rw [map_eq_bind_pure_comp]
  refine EvalDistEq.bind_right _ fun sib => ?_
  exact OracleComp.EvalDistEq.bind_const
    ((seedsRun unifS H (hashes3 H S sec sib) A (seeds0 mode S)).run ∅)
    (pure (Exhausted H mode S sec sib))

end BonsaiProof.StandardModel
