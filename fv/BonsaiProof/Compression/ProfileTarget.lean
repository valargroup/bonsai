import BonsaiProof.Compression.ProfileT
import BonsaiProof.Compression.Transcript

/-!
# Charging T targets in the byte experiment

Generate the key once, plant targets using this key, then resume the game.
Apply the pathwise implication with both access records still available.
Only the outside cache enters the T bound. The query limit comes directly
from the adversary's bound, including verification.
-/

open OracleSpec OracleComp ENNReal

namespace BonsaiProof.Compression.ProfileT

open BonsaiSpec.Scheme BonsaiSpec.Security.Compression SchemeGame ROM

variable {α : Type} (p : Profile) (hn : p.n ≤ 20) (P : ByteScheme) (mode : Mode)
  (plant : P.Key → OracleComp gameSpec α) (A : Adversary)

abbrev Setup (P : ByteScheme) (α : Type) := (P.Key × Cache) × α

def resumed (a : Setup P α) := withRecord (play P A a.1.1) a.1.2

theorem project_setup :
    Prod.fst <$> precompute (P.keyGen mode) plant (play P A) =
      stages (prepare (P.keyGen mode) plant) (resumed P A) := by
  simp [precompute, stages, resumed]

/-- To apply the bound, identify an honest target per address, bound the
outer BLAKE2b log and verify the invariant for honest finals. Show that
each execution of the event produces a changed input at one such target.
The latter check can inspect both histories and the real signature. -/
theorem target_le {q qs N : ℕ} (hA : P.QueryBound A q qs)
    (allowed : Setup P α → Address → Bytes → Prop) (seed : Setup P α → p.Value)
    (tv : Setup P α → Address → p.Value)
    (E : Table → Transcript P × Cache → Prop)
    (hit : ∀ g z, z ∈ support (recordedAt g (precompute (P.keyGen mode) plant (play P A))) →
      E g z.1.2 → New p hn (allowed z.1.1) (seed z.1.1) (tv z.1.1) z.2)
    (known : ∀ z ∈ support (execute (stages (prepare (P.keyGen mode) plant) (resumed P A))),
      GoodTS (Known (allowed z.1)) z.2)
    (len : ∀ z ∈ support (execute (stages (prepare (P.keyGen mode) plant) (resumed P A))),
      (bLog z.2.log).length ≤ N) :
    (avg fun g => Pr{let z ← transcriptAt P g mode A}[E g z]) ≤
      1 / 2 ^ (8 * p.n) * q + ((N * N : ℕ) * (1 / 2 ^ 512) + ((1 : ℕ) * (1 / 2 ^ 512) * N +
        (N * N : ℕ) * (1 / 2 ^ 512))) := by
  refine (precompute_le (P.keyGen mode) plant (play P A) E
    (fun z => New p hn (allowed z.1) (seed z.1) (tv z.1) z.2) hit).trans ?_
  rw [project_setup]
  refine new_le p hn _ _ allowed seed tv ?_ known len
  intro a
  rw [resumed, record_budget]
  exact play_budget P hA _

end BonsaiProof.Compression.ProfileT
