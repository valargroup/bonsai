import BonsaiProof.Compression.LiteSwap

open OracleSpec OracleComp ENNReal

namespace BonsaiProof.Compression.Lite.Disclosure

open BonsaiSpec.Scheme BonsaiSpec.Lite BonsaiSpec.Security.Compression
  BonsaiSpec.Security.Notions BonsaiSpec.Security.Lite SchemeGame
  Scheme.ProfileExtraction ProfileTables ROM ProfileB

variable {α β : Type}

/-! Program both domains in order. A start uses its own secret
cell. Its public endpoint is an independent second cell, indexed by
the truncated answer at the first. -/
variable (S r : Node18) (g : Table) (v w : Bank)

def cv := g (.blake2s (seed S))

def starts : Sites := fun i => secretInput (cv S g) i r

def ends : Sites := fun i => endpointInput (cv S g) i (outS (values (starts S r g) g i))

theorem starts_inj : Function.Injective (starts S r g) :=
  fun _ _ h => (secret_inj _ h).1

theorem ends_inj : Function.Injective (ends S r g) :=
  fun _ _ h => (endpoint_inj h).1

theorem separate (i j : Endpoint) (x y : Node18) :
    endpointInput (cv S g) i x ≠ secretInput (cv S g) j y := by
  classical
  intro e
  have h := seed_not_endpoint (cv S g) i x
  rw [e] at h
  exact (of_decide_eq_false h) ⟨y,j,rfl⟩

theorem start_cv : cv S (write (starts S r g) g v) = cv S g :=
  outside _ _ _ fun _ e => by cases congrArg Input.f e

theorem end_cv : cv S (write (ends S r g) g v) = cv S g :=
  outside _ _ _ fun _ e => by cases congrArg Input.f e

theorem start_sites : starts S r (write (starts S r g) g v) = starts S r g := by
  unfold starts
  erw [start_cv]

theorem end_sites : ends S r (write (ends S r g) g w) = ends S r g := by
  have h : starts S r (write (ends S r g) g w) = starts S r g := by
    unfold starts
    erw [end_cv]
  have he : values (starts S r g) (write (ends S r g) g w) = values (starts S r g) g :=
    funext fun i => outside _ _ _ fun j => separate S g j i _ _
  funext i
  erw [ends,end_cv,h,he]; rfl

noncomputable def plant : Table :=
  let h := write (starts S r g) g v
  write (ends S r h) h w

theorem program (f : Table → ℝ≥0∞) :
    avg f = mean fun g => mean fun v => mean fun w => f (plant S r g v w) := by
  rw [tables,resample _ (ends_inj S r) (end_sites S r),
    resample _ (starts_inj S r) (start_sites S r)]
  rfl

theorem plant_cv : cv S (plant S r g v w) = cv S g := by
  simp only [plant,end_cv,start_cv]

theorem start_value (i : Endpoint) :
    plant S r g v w (.blake2s (secretInput (cv S g) i r)) = v i := by
  let h := write (starts S r g) g v
  refine Eq.trans (outside (ends S r h) h w ?_) (inside _ _ _ (starts_inj S r g) i)
  intro j
  unfold ends
  dsimp only [h]
  erw [start_cv]
  exact separate S g j i _ _

theorem site (i : Endpoint) :
    ends S r (write (starts S r g) g v) i = endpointInput (cv S g) i (outS (v i)) := by
  rw [ends,start_cv,start_sites,values,inside _ _ _ (starts_inj S r g)]

theorem end_value (i : Endpoint) :
    plant S r g v w (.blake2s (endpointInput (cv S g) i (outS (v i)))) = w i := by
  erw [← site S r g v i]
  exact inside _ _ _ (ends_inj _ _ _) _

end BonsaiProof.Compression.Lite.Disclosure
