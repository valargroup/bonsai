import BonsaiSpec.Scheme.Profile
import BonsaiProof.Scheme.Natural

/-!
# Transport of the byte profile through oracle handlers

Apply the same monad morphism to both full digests. All truncation, branching
and addressing stay inside the executable profile. In particular, transporting
a verification preserves the early exits of the loop over layers.
-/

open BonsaiSpec.Scheme

namespace BonsaiProof.Scheme.ProfileNatural

variable {m n : Type → Type} [Monad m] [Monad n] (f : m →ᵐ n)
  (p : Profile) (H : Profile.Hash m)

def mapHash : Profile.Hash n where
  s a b := f (H.s a b)
  b k a b := f (H.b k a b)

theorem map_forIn {α β : Type} (xs : List α) (b : β) (step : α → β → m (ForInStep β)) :
    f (forIn xs b step) = forIn xs b (fun a b => f (step a b)) := by
  induction xs generalizing b with
  | nil => simp
  | cons a xs ih =>
    rw [List.forIn_cons, List.forIn_cons, MonadHom.mmap_bind]
    refine bind_congr fun r => ?_
    cases r <;> simp [ih]

@[simp] theorem short (a b : Bytes) :
    f (p.short H a b) = p.short (mapHash f H) a b := by simp [Profile.short, mapHash]

@[simp] theorem long (k a b : Bytes) :
    f (p.long H k a b) = p.long (mapHash f H) k a b := by simp [Profile.long, mapHash]

@[simp] theorem chainAt (S : p.Value) (a : Position) (i : ℕ) (x : p.Value) (start stop : ℕ) :
    f (p.chainAt H S a i x start stop) = p.chainAt (mapHash f H) S a i x start stop := by
  simp [Profile.chainAt, map_foldlM, Profile.F]

@[simp] theorem parent (S : p.Value) (a : Nat → Nat → Address) (h i : Nat) (L R : p.Value) :
    f (p.parent H S a h i L R) = p.parent (mapHash f H) S a h i L R := by
  simp [Profile.parent]

variable [LawfulMonad m] [LawfulMonad n]

@[simp] theorem tree (S seed prf : p.Value) (mode : Mode) (l : Layer) (a : Position) :
    f (p.tree H S seed prf mode l a) = p.tree (mapHash f H) S seed prf mode l a := by
  simp [Profile.tree, Profile.T, Profile.chainValues, Profile.F]

theorem keyGen (mode : Mode) (K : p.Secret) (S : p.Value) :
    f (p.keyGen H mode K S) = p.keyGen (mapHash f H) mode K S := by
  simp [Profile.keyGen, mapHash]

omit [LawfulMonad m] [LawfulMonad n] in
@[simp] theorem randomizer (sk : p.Key) (msg : Bytes) (c : UInt32) :
    f (p.randomizer H sk msg c) = p.randomizer (mapHash f H) sk msg c := by
  simp [Profile.randomizer, Profile.digest, mapHash]

omit [LawfulMonad n] in
private theorem bind_forIn {α β γ : Type} (xs : List α) (b : β)
    {u v : α → β → n (ForInStep β)} {r s : β → n γ}
    (h : ∀ a x, u a x = v a x) (h' : ∀ x, r x = s x) :
    (forIn xs b u >>= r) = (forIn xs b v >>= s) := by
  rw [show u = v from funext fun a => funext (h a), show r = s from funext h']

macro "profile_step" : tactic =>
  `(tactic| first
    | (apply bind_forIn <;> intros)
    | (refine bind_congr fun _ => ?_)
    | split
    | simp only [MonadHom.mmap_bind, MonadHom.mmap_pure, map_vectorOfFnM,
        map_subtree, map_rootFromPath, map_smallestCounter, map_forIn, Profile.F, Profile.T,
        Profile.G, Profile.chainValues, short, long, parent, chainAt, tree, randomizer]
    | rfl)

theorem verify (pk ctx M sig : Bytes) :
    f (p.verify H pk ctx M sig) = p.verify (mapHash f H) pk ctx M sig := by
  unfold Profile.verify
  split
  · simp
  split
  · simp only [Profile.digest, mapHash, MonadHom.mmap_bind]
    repeat' profile_step
  · simp

theorem sign (sk : p.Key) (ctx M : Bytes) :
    f (p.sign H sk ctx M) = p.sign (mapHash f H) sk ctx M := by
  unfold Profile.sign Profile.signAt
  split
  · repeat' profile_step
  · simp

end BonsaiProof.Scheme.ProfileNatural
