import BonsaiProof.Compression.LiteDialogue

/-!
# Average the disclosure comparison back into the real byte experiment
-/

open OracleSpec OracleComp ENNReal

namespace BonsaiProof.Compression.Lite.Disclosure

open BonsaiSpec.Scheme BonsaiSpec.Lite BonsaiSpec.Security.Compression
  BonsaiSpec.Security.Notions BonsaiSpec.Security.Lite SchemeGame
  Scheme.ProfileExtraction ProfileTables ROM ProfileB

variable {α β : Type}

variable (mode : Mode) (A : Adversary) (S prf : Node18) (g : Table) (w : Bank)

noncomputable def game (z : World) :=
  prEvent (experiment mode A (table S g w z) S prf z.1)

theorem game_eq (z : World) :
    game mode A S prf g w z =
      chance mode S prf g w z (fun _ => True)
        (inspectOutput scheme A (key mode S prf g w z).public) := by
  let k := key mode S prf g w z
  let t := table S g w z
  change prEvent (simulateQ (tableImpl t) (check k A)) = _
  have he : (fun i => some (test k t i)) = (fun i => some (target S g z i)) :=
    funext fun i => congrArg some (test_eq mode S prf g w z i)
  have hh : event (fun i => some (target S g z i)) = found S g z (fun _ => True) := by
    funext l
    simp [event,found]
  simp only [check,simulateQ_bind,points_at,pure_bind,simulateQ_pure,he,hh]
  rw [bind_pure_comp]
  rfl

variable {A} {q n : ℕ}

theorem given_public (ha : scheme.QueryBound A q n) :
    expect (game mode A S prf g w) ≤ q * (1 / 2 ^ 144) := by
  let d : World := (Vector.replicate 18 0, fun _ => Vector.replicate 8 0)
  let pk := (key mode S prf g w d).public
  have hc := ha.comp pk
  erw [checked_eq_inspect,isQueryBoundP_map_iff] at hc
  have h := adaptive mode S prf g w (fun _ => True) _ hc (fun _ => 1) (fun _ _ _ => rfl)
  have he (c : ℝ≥0∞) : expect (fun _ => c) = c := by simp only [expect,const]
  simp only [he,one_mul] at h
  refine le_trans (emono ?_) h
  intro z
  rw [game_eq,public_eq mode S prf g w z d]

theorem average (ha : scheme.QueryBound A q n) :
    (avg fun g => risk mode A g S prf) ≤ q * (1 / 2^144) := by
  let F := fun g r => prEvent (experiment mode A g S prf r)
  have he (g : Table) : risk mode A g S prf = mean (F g) := by
    rw [risk,prEvent_bind_eq_tsum_prEvent,draw]
  simp only [he]
  rw [tables,commute]
  have hp (r) : mean (fun g => F g r) =
      mean fun g => mean fun w => mean fun v => game mode A S prf g w (r,v) := by
    rw [← tables,program S r]
    exact congrArg mean (funext fun g => commute (fun v w => game mode A S prf g w (r,v)))
  simp only [hp]
  rw [commute,← const (α := Table) ((q : ℝ≥0∞) * (1 / 2^144))]
  refine mono fun g => ?_
  rw [commute,← const (α := Bank) ((q : ℝ≥0∞) * (1 / 2^144))]
  exact mono fun w => given_public mode S prf g w ha

theorem opening_le (ha : scheme.QueryBound A q n) :
    openingRisk mode A ≤ q * (1 / 2^144) +
      Master.error (setup profile + (q + n * rate)) :=
  independent_le mode A ha (fun S prf => average mode S prf ha)

end BonsaiProof.Compression.Lite.Disclosure
