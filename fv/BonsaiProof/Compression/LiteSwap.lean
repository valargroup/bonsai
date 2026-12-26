import BonsaiProof.Compression.LiteAverage
import BonsaiProof.Compression.LiteSeed
import BonsaiProof.Compression.LitePrivate

/-!
# Fresh private answers by an involution

Swap a uniformly sampled auxiliary array with distinct cells of the
compression table. The addresses can depend on the table provided the
swap leaves their selection unchanged.
-/

open OracleSpec OracleComp ENNReal

namespace BonsaiProof.Compression.Lite.Disclosure

open BonsaiSpec.Scheme BonsaiSpec.Lite BonsaiSpec.Security.Compression
  BonsaiSpec.Security.Notions BonsaiSpec.Security.Lite SchemeGame
  Scheme.ProfileExtraction ProfileTables ROM ProfileB

variable {α β : Type}

abbrev Word := Vector UInt32 8
abbrev Bank := Endpoint → Word
abbrev Sites := Endpoint → Input UInt32

variable (p : Sites) (g : Table) (v : Bank)

open Classical in
noncomputable def write : Table
  | .blake2b x => g (.blake2b x)
  | .blake2s x => if h : ∃ i, p i = x then v h.choose else g (.blake2s x)

def values : Bank := fun i => g (.blake2s (p i))

theorem outside {x : Input UInt32} (h : ∀ i, p i ≠ x) :
    write p g v (.blake2s x) = g (.blake2s x) := by
  simp [write,h]

theorem inside (hp : Function.Injective p) (i : Endpoint) :
    write p g v (.blake2s (p i)) = v i := by
  have hi : ∃ j, p j = p i := ⟨i,rfl⟩
  erw [write,dite_eq_left hi,hp hi.choose_spec]

theorem involution (hp : Function.Injective p) :
    write p (write p g v) (values p g) = g := by
  funext x
  cases x with
  | blake2b => rfl
  | blake2s x =>
    by_cases hx : ∃ i, p i = x
    · obtain ⟨i,rfl⟩ := hx
      rw [inside _ _ _ hp]
      rfl
    · push Not at hx
      rw [outside _ _ _ hx,outside _ _ _ hx]

variable (sites : Table → Sites)

noncomputable def flip (z : Table × Bank) : Table × Bank :=
  (write (sites z.1) z.1 z.2,values (sites z.1) z.1)

theorem resample (hi : ∀ g, Function.Injective (sites g))
    (hs : ∀ g v, sites (write (sites g) g v) = sites g)
    (f : Table → ℝ≥0∞) :
    mean f = mean (fun g => mean fun v => f (write (sites g) g v)) := by
  have h : Function.Involutive (flip sites) := by
    rintro ⟨g,v⟩
    simp only [flip,hs,involution _ _ _ (hi g),Prod.mk.injEq,true_and]
    exact funext (inside _ _ _ (hi g))
  have he := swap_mean (h.toPerm) (fun z => f z.1)
  simp only [const] at he
  exact he

end BonsaiProof.Compression.Lite.Disclosure
