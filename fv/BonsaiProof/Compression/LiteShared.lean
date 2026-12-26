import BonsaiProof.Compression.LiteIndependent
import BonsaiProof.Compression.LiteProbe

/-!
# Public tree roots and disclosure decisions depend only on endpoints
-/

open OracleSpec OracleComp ENNReal

namespace BonsaiProof.Compression.Lite.Disclosure

open BonsaiSpec.Scheme BonsaiSpec.Lite BonsaiSpec.Security.Compression
  BonsaiSpec.Security.Notions BonsaiSpec.Security.Lite SchemeGame
  Scheme.ProfileExtraction ProfileTables ROM ProfileB

variable {α β : Type}

structure Shared (g h : Table) (k l : profile.Key) : Prop where
  publicSeed : k.S = l.S
  prf : k.prf = l.prf
  mode : k.mode = l.mode
  wide : (atHash g).b = (atHash h).b
  parent : profile.parent (atHash g) k.S = profile.parent (atHash h) l.S
  digits : profile.G (atHash g) k.S = profile.G (atHash h) l.S
  finish : ∀ i, output g k i = output h l i

namespace Shared

variable {g h : Table} {k l : profile.Key} (hs : Shared g h k l)

include hs

theorem forest_eq (a : Position) :
    (fun x => do profile.F (atHash g) k.S (a.forsNode 0 x) (← profile.F (atHash g) k.S (a.forsSecret x) k.seed)) =
    (fun x => do profile.F (atHash h) l.S (a.forsNode 0 x) (← profile.F (atHash h) l.S (a.forsSecret x) l.seed)) := by
  funext x
  have he := hs.finish (fors a (⟨x,Nat.lt_succ_self x⟩ : Fin (x+1)))
  unfold output at he
  rw [derived_eq,derived_eq] at he
  exact he

theorem chains (a : Position) (stop : ℕ → ℕ) (hb : ∀ i : Chain, stop i ≤ 1)
    (ho : ∀ i : Chain, stop i = 0 → derived g k (wots a i) = derived h l (wots a i)) :
    profile.chainValues (atHash g) k.S k.seed a stop =
      profile.chainValues (atHash h) l.S l.seed a stop := by
  unfold Profile.chainValues
  apply congrArg (Vector.ofFnM (m := Id))
  funext i
  have hh := hb i
  rcases (show stop i = 0 ∨ stop i = 1 from by omega) with h0|h1
  · have e := ho i h0
    rw [derived_eq,derived_eq] at e
    rw [h0]
    exact e
  · have e := hs.finish (wots a i)
    unfold output at e
    rw [derived_eq,derived_eq] at e
    rw [h1]
    exact e

theorem full (a : Position) :
    profile.chainValues (atHash g) k.S k.seed a (fun _ => profile.steps) =
      profile.chainValues (atHash h) l.S l.seed a (fun _ => profile.steps) :=
  hs.chains _ _ (fun _ => le_rfl) fun _ he => by cases he

theorem tree (L : Layer) (a : Position) :
    profile.tree (atHash g) k.S k.seed k.prf k.mode L a =
      profile.tree (atHash h) l.S l.seed l.prf l.mode L a := by
  simp only [Profile.tree,Profile.T,Profile.long,hs.full,hs.parent,hs.wide,hs.prf,hs.mode]
  rw [hs.publicSeed]

theorem collect (a : Position) :
    ProfileT.collect profile (atHash g) k a = ProfileT.collect profile (atHash h) l a := by
  simp only [ProfileT.collect,Profile.T,Profile.long,hs.full,hs.parent,hs.wide,hs.forest_eq]
  rw [hs.publicSeed]

theorem digit_eq (a : Position) (v : profile.Value) :
    digit (atHash g) k a v = digit (atHash h) l a v := by
  simp only [digit,hs.digits]

theorem walk_eq (ls : List Layer) (j : UInt32) (v : profile.Value) :
    walk (atHash g) k ls j v = walk (atHash h) l ls j v := by
  induction ls generalizing j v with
  | nil => rw [walk,walk]
  | cons L ls ih => simp only [walk,hs.tree,hs.digit_eq,ih]

theorem reveal_same (D : Digest512) :
    reveal (atHash g) k D = reveal (atHash h) l D := by
  simp only [reveal,hs.collect,hs.walk_eq]

theorem random (he : k.public = l.public) (m : Bytes) :
    profile.randomizer (atHash g) k m = profile.randomizer (atHash h) l m := by
  funext c
  simp only [Profile.randomizer,Profile.long,Profile.digest,hs.wide,he,hs.prf,hs.publicSeed,hs.mode]

theorem observe_same (he : k.public = l.public) (ctx M : Bytes) :
    observe (atHash g) k ctx M = observe (atHash h) l ctx M := by
  unfold observe
  split
  · rw [hs.random he]
    refine bind_congr fun v => ?_
    rcases v with _ | ⟨_,_,D⟩
    · rfl
    · exact hs.reveal_same _
  · rfl

end Shared

end BonsaiProof.Compression.Lite.Disclosure
