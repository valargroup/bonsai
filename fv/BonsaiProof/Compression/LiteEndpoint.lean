import BonsaiProof.Compression.LiteDigit

/-!
# Honest uses of the two endpoint families

Each honest chain is empty or contains exactly one step on its
derived start. The same rule describes the F call at the bottom
of each FORS tree. In particular a different input at either type
of endpoint can be resampled without changing any honest computation.
-/

open OracleComp OracleSpec

namespace BonsaiProof.Compression.Lite

open BonsaiSpec.Scheme BonsaiSpec.Lite BonsaiSpec.Security.Compression
  Scheme.ProfileExtraction ProfileTables BonsaiSpec.Concrete.Blake2
  ProfileStable ProfilePaid

variable (g h : Table) (k : profile.Key)

def publicCV := g (.blake2s (seed k.S))

def output (i : Endpoint) :=
  (profile.F (atHash g) k.S i.val (derived g k i)).run

def endpointAim : Aim := fun g k x y =>
  ∃ i v, x = endpointInput (publicCV g k) i v ∧ v ≠ derived g k i ∧ y = output g k i

theorem derived_eq (i : Endpoint) :
    derived g k i = (profile.F (atHash g) k.S (secretAddress i) k.seed).run :=
  (F_at g k _ _).symm

theorem output_eq (i : Endpoint) :
    output g k i = outS (g (.blake2s (endpointInput (publicCV g k) i (derived g k i)))) :=
  F_at g k _ _

structure SameEnds : Prop where
  start : ∀ i, derived g k i = derived h k i
  finish : ∀ i, output g k i = output h k i

theorem SameEnds.forest (hs : SameEnds g h k) (a : Position) :
    (fun x => do profile.F (atHash g) k.S (a.forsNode 0 x) (← profile.F (atHash g) k.S (a.forsSecret x) k.seed)) =
    (fun x => do profile.F (atHash h) k.S (a.forsNode 0 x) (← profile.F (atHash h) k.S (a.forsSecret x) k.seed)) := by
  funext x
  let i := fors a (⟨x, Nat.lt_succ_self x⟩ : Fin (x + 1))
  have e := hs.finish i
  unfold output at e
  rw [derived_eq, derived_eq] at e
  exact e

theorem SameEnds.secret (hs : SameEnds g h k) (a : Position) (x : ℕ) :
    profile.F (atHash g) k.S (a.forsSecret x) k.seed =
      profile.F (atHash h) k.S (a.forsSecret x) k.seed := by
  have e := hs.start (fors a (⟨x, Nat.lt_succ_self x⟩ : Fin (x + 1)))
  rw [derived_eq, derived_eq] at e
  exact e

theorem SameEnds.wots_step (hs : SameEnds g h k) (a : Position)
    (i : Fin profile.wotsChains) (stop : ℕ) (hn : stop ≤ 1) :
    (do let x ← profile.F (atHash g) k.S (a.otsSecret i) k.seed
        profile.chainAt (atHash g) k.S a i x 0 stop) =
    (do let x ← profile.F (atHash h) k.S (a.otsSecret i) k.seed
        profile.chainAt (atHash h) k.S a i x 0 stop) := by
  rcases (show stop = 0 ∨ stop = 1 by omega) with rfl | rfl
  · have e := hs.start (wots a i)
    rw [derived_eq, derived_eq] at e
    exact e
  · have e := hs.finish (wots a i)
    unfold output at e
    rw [derived_eq, derived_eq] at e
    exact e

theorem SameEnds.chains (hs : SameEnds g h k) (a : Position)
    (d : ℕ → ℕ) (hd : ∀ i : Fin profile.wotsChains, d i ≤ 1) :
    profile.chainValues (atHash g) k.S k.seed a d =
    profile.chainValues (atHash h) k.S k.seed a d := by
  unfold Profile.chainValues
  exact congrArg (Vector.ofFnM (m := Id)) (funext fun i => hs.wots_step g h k a i _ (hd i))

theorem SameEnds.full (hs : SameEnds g h k) (a : Position) :
    profile.chainValues (atHash g) k.S k.seed a (fun _ => profile.steps) =
    profile.chainValues (atHash h) k.S k.seed a (fun _ => profile.steps) :=
  hs.chains g h k _ _ (fun _ => le_rfl)

theorem end_stable (hs : SameEnds g h k) (hw : (atHash g).b = (atHash h).b)
    (hp : profile.parent (atHash g) k.S = profile.parent (atHash h) k.S)
    (hd : profile.G (atHash g) k.S = profile.G (atHash h) k.S) :
    Stable profile k (atHash g) (atHash h) := by
  refine ⟨hw, ?_, ?_, ?_, ?_⟩
  · intro a idx
    unfold ProfileT.proofs
    dsimp only
    simp only [hs.forest g h k a]
    simp only [hp, hs.secret g h k a]
  · intro a d
    exact hs.chains g h k _ _ fun i => Nat.le_of_lt_succ (binary d i).isLt
  · intro l _ j
    simp only [Profile.tree, Profile.T, Profile.long, hs.full g h k, hp, hw]
  · intro D r _ c
    rw [hd]


variable (x : Input UInt32) (u : Vector UInt32 8)

def replaceS := Function.update g (.blake2s x) u

theorem cv_same (hx : x.f = true) : publicCV g k = publicCV (replaceS g x u) k := by
  unfold publicCV replaceS
  symm
  apply Function.update_of_ne
  intro e
  cases (congrArg Input.f (Query.blake2s.inj e)).trans hx

theorem G_same (hx : x.t ≠ counter 62) :
    profile.G (atHash g) k.S = profile.G (atHash (replaceS g x u)) k.S := by
  funext a v c
  apply (show Function.Injective (@Id.run profile.Value) from fun _ _ h => h)
  refine (G_at g k a v c).trans (Eq.trans ?_ (G_at (replaceS g x u) k a v c).symm)
  symm
  apply congrArg outS
  apply Function.update_of_ne
  exact fun e => hx (congrArg Input.t (Query.blake2s.inj e.symm))

theorem H_same (hx : x.f = true) (ht : x.t ≠ counter 122) :
    profile.parent (atHash g) k.S = profile.parent (atHash (replaceS g x u)) k.S := by
  funext b j i L R
  apply (show Function.Injective (@Id.run profile.Value) from fun _ _ h => h)
  refine (H_at g k b j i L R).trans (Eq.trans ?_ (H_at (replaceS g x u) k b j i L R).symm)
  have hc := cv_same g k x u hx
  unfold publicCV at hc
  erw [← hc]
  symm
  apply congrArg outS
  apply Function.update_of_ne
  intro e
  apply ht
  rw [← Query.blake2s.inj e]
  simp only [parentCell, finalS, Array.size_append, Vector.size_toArray]
  rfl

theorem endpoints_same (hx : x.f = true)
    (hs : ∀ j, secretInput (publicCV g k) j k.seed ≠ x)
    (he : ∀ j, endpointInput (publicCV g k) j (derived g k j) ≠ x) :
    SameEnds g (replaceS g x u) k := by
  have hc := cv_same g k x u hx
  have hstart (j : Endpoint) : derived g k j = derived (replaceS g x u) k j := by
    unfold derived
    have ht := hc
    unfold publicCV at ht
    erw [← ht]
    symm
    apply congrArg outS
    apply Function.update_of_ne
    exact fun e => hs j (Query.blake2s.inj e)
  refine ⟨hstart, fun j => ?_⟩
  rw [output_eq, output_eq, ← hstart, ← hc]
  symm
  apply congrArg outS
  apply Function.update_of_ne
  exact fun e => he j (Query.blake2s.inj e)

theorem endpoint_stable (i : Endpoint) (v : Node18) (hv : v ≠ derived g k i) :
    let y := endpointInput (publicCV g k) i v
    SameEnds g (replaceS g y u) k ∧
      Stable profile k (atHash g) (atHash (replaceS g y u)) := by
  intro y
  have he : SameEnds g (replaceS g y u) k := by
    refine endpoints_same g k y u rfl ?_ ?_
    · intro j h
      have h0 := seed_not_endpoint (publicCV g k) i v
      have h1 : seedShape (publicCV g k) (.blake2s y) = true := by
        classical
        exact decide_eq_true ⟨k.seed, j, congrArg Query.blake2s h.symm⟩
      exact Bool.false_ne_true (h0.symm.trans h1)
    · intro j h
      obtain ⟨rfl, e⟩ := endpoint_inj h
      exact hv e.symm
  have ht : y.t = counter 104 := by simp only [y, endpointInput, finalS, Vector.size_toArray]
  exact ⟨he, end_stable g _ k he (wide_same g y u)
    (H_same g k y u rfl (by rw [ht]; decide)) (G_same g k y u (by rw [ht]; decide))⟩

theorem endpoint_public : Public endpointAim := by
  constructor
  · rintro g k x y z ⟨i, v, rfl, -, rfl⟩ ⟨j, w, he, -, rfl⟩
    rw [(endpoint_inj he).1]
  · intro mode K S g x y k ha u h
    obtain ⟨i, v, rfl, hv, rfl⟩ := ha
    obtain ⟨he, st⟩ := endpoint_stable g k u i v hv
    obtain ⟨hk, hh⟩ := same profile g _ mode K S st
    rw [← hk] at hh
    refine ⟨hk, hh, i, v, ?_, fun e => hv (e.trans (he.start i).symm), he.finish i⟩
    exact congrArg (fun z => endpointInput z i v) (cv_same g k _ u rfl)

end BonsaiProof.Compression.Lite
