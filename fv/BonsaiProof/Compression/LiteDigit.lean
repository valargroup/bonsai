import BonsaiProof.Compression.LitePublic
import BonsaiProof.Compression.ProfileStable

/-!
# The Lite digit target

A changed G input signs a different node. All honest searches at the
same address therefore miss that input, including rejected trials.
The first valid digest remains fixed when the answer at the changed
input is resampled. Exhaustion leaves no target.
-/

open OracleSpec OracleComp ENNReal

namespace BonsaiProof.Compression.Lite

open BonsaiSpec.Scheme BonsaiSpec.Lite BonsaiSpec.Security.Compression
  Scheme.ProfileExtraction ProfileTables BonsaiSpec.Concrete.Blake2
  ProfileStable ProfilePaid

def digitAim : Aim := fun g k x y =>
  ∃ D r v c, Visits D r ∧ v ≠ (treesFor profile (atHash g) k D r).signed ∧
    x = digitInput k.S r.pos.digitHash v c ∧ issuedAt (atHash g) k D r = some y

variable (g : Table) (k : profile.Key) (a : Position) (v : Node18) (c : UInt32)
  (u : Vector UInt32 8)

def alternate := Function.update g (.blake2s (digitInput k.S a.digitHash v c)) u

theorem digit_F :
    profile.F (atHash g) k.S = profile.F (atHash (alternate g k a v c u)) k.S := by
  funext b y
  apply (show Function.Injective (@Id.run profile.Value) from fun _ _ h => h)
  refine (F_at g k b y).trans (Eq.trans ?_ (F_at (alternate g k a v c u) k b y).symm)
  have hs : (Query.blake2s (seed k.S)) ≠ .blake2s (digitInput k.S a.digitHash v c) := by
    intro e
    cases congrArg Input.f (Query.blake2s.inj e)
  have hf : (Query.blake2s (finalS (g (.blake2s (seed k.S))) b y.toArray)) ≠
      .blake2s (digitInput k.S a.digitHash v c) := by
    intro e
    have h := congrArg Input.t (Query.blake2s.inj e)
    simp only [finalS, digitInput, Vector.size_toArray] at h
    exact absurd h (by decide)
  unfold alternate
  erw [Function.update_of_ne hs, Function.update_of_ne hf]

theorem digit_H :
    profile.parent (atHash g) k.S = profile.parent (atHash (alternate g k a v c u)) k.S := by
  funext b j i L R
  apply (show Function.Injective (@Id.run profile.Value) from fun _ _ h => h)
  refine (H_at g k b j i L R).trans (Eq.trans ?_ (H_at (alternate g k a v c u) k b j i L R).symm)
  have hs : (Query.blake2s (seed k.S)) ≠ .blake2s (digitInput k.S a.digitHash v c) := by
    intro e
    cases congrArg Input.f (Query.blake2s.inj e)
  have hf : (Query.blake2s (parentCell (g (.blake2s (seed k.S))) (b j i) L R)) ≠
      .blake2s (digitInput k.S a.digitHash v c) := by
    intro e
    have h := congrArg Input.t (Query.blake2s.inj e)
    simp only [parentCell, finalS, digitInput, Array.size_append, Vector.size_toArray] at h
    exact absurd h (by decide)
  unfold alternate
  erw [Function.update_of_ne hs, Function.update_of_ne hf]

theorem digit_stable (D : Digest512) (r : Frame) (hr : Visits D r)
    (hv : v ≠ (treesFor profile (atHash g) k D r).signed) :
    Stable profile k (atHash g) (atHash (alternate g k r.pos v c u)) := by
  have hf := digit_F g k r.pos v c u
  have hh := digit_H g k r.pos v c u
  have hb : (atHash g).b = (atHash (alternate g k r.pos v c u)).b := wide_same g _ _
  refine ⟨hb, ?_, ?_, ?_, ?_⟩
  · intro b i
    simp only [ProfileT.proofs, hf, hh]
  · intro b d
    simp only [Profile.chainValues, Profile.chainAt, hf]
  · intro l _ j
    simp only [Profile.tree, Profile.chainValues, Profile.chainAt, Profile.T, Profile.long, hf, hh, hb]
  · intro E s hs d w
    apply (show Function.Injective (@Id.run profile.Value) from fun _ _ h => h)
    refine (G_at g k s.pos w d).trans (Eq.trans ?_ (G_at (alternate g k r.pos v c u) k s.pos w d).symm)
    unfold alternate
    symm
    apply congrArg outS
    apply Function.update_of_ne
    intro e
    obtain ⟨-, he, hw, -⟩ := digit_inj (Query.blake2s.inj e)
    exact hv (hw.symm.trans (signed_unique profile (atHash g) k lite_separated hs hr
      (digit_position he)))


theorem stable_inputs (p : Profile) (G H : Profile.Hash Id) (k : p.Key)
    (hs : Stable p k G H) (r : Frame)
    (ls : List Layer) (hl : ls ⊆ p.layers) (j : UInt32) (off : ℕ) (w : p.Value) :
    inputs p G k (frames p ls j off) w r = inputs p H k (frames p ls j off) w r := by
  induction ls generalizing j off w with
  | nil => rfl
  | cons l ls ih =>
    rw [frames, inputs, inputs]
    split
    · rfl
    · rw [ih (List.cons_subset.mp hl).2]
      unfold treeRoot
      rw [hs.tree l (hl List.mem_cons_self)]

theorem stable_signed (p : Profile) (g h : Table) (k : p.Key)
    (hs : Stable p k (atHash g) (atHash h)) (D : Digest512) (r : Frame) :
    (treesFor p (atHash g) k D r).signed = (treesFor p (atHash h) k D r).signed := by
  have he : ProfileT.rootsAt p (atHash g) k (forest p D) =
      ProfileT.rootsAt p (atHash h) k (forest p D) := by
    rw [← ProfileT.proofs_roots p g k _ (p.forsIndices D), hs.fors,
      ProfileT.proofs_roots]
  have hv : firstValue p (atHash g) k D = firstValue p (atHash h) k D := by
    rw [ProfileT.firstValue_eq, ProfileT.firstValue_eq, he]
    simp only [Profile.T, Profile.long, hs.wide]
  change inputs p (atHash g) k _ (firstValue p (atHash g) k D) r =
    inputs p (atHash h) k _ (firstValue p (atHash h) k D) r
  rw [hv]
  exact stable_inputs p _ _ k hs _ _ (List.Subset.refl _) _ _ _

theorem stable_issued (h : Table) (hs : Stable profile k (atHash g) (atHash h))
    (D : Digest512) (r : Frame) (hr : Visits D r) :
    issuedAt (atHash g) k D r = issuedAt (atHash h) k D r := by
  have hd := hs.digits D r hr
  unfold issuedAt firstDigits
  rw [← stable_signed profile g h k hs D r]
  simp only [hd]

theorem digit_public : Public digitAim := by
  constructor
  · rintro g k x y z ⟨D, r, v, c, hr, -, rfl, hy⟩ ⟨E, s, w, d, hs, -, he, hz⟩
    exact Option.some.inj (hy.symm.trans
      ((issued_unique (atHash g) k hr hs (digit_inj he).2.1).trans hz))
  · intro mode K S g x y k ha u h
    obtain ⟨D, r, v, c, hr, hv, rfl, hy⟩ := ha
    have st := digit_stable g k v c u D r hr hv
    obtain ⟨hk, he⟩ := same profile g _ mode K S st
    have hi := stable_issued g k _ st D r hr
    rw [← hk] at he
    refine ⟨hk, he, D, r, v, c, hr, ?_, rfl, hi.symm.trans hy⟩
    intro e
    have hsame : (treesFor profile (atHash g) k D r).signed =
        (treesFor profile (atHash h) k D r).signed := by
      exact stable_signed profile g _ k st D r
    exact hv (e.trans hsame.symm)

end BonsaiProof.Compression.Lite
