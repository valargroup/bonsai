import BonsaiProof.Compression.LiteShared

/-!
# Changing unrevealed starts preserves the signature

Induct over the signer’s layers. A binary chain reveals its start only
at digit zero. Its other possible output is the fixed endpoint.
-/

open OracleSpec OracleComp ENNReal

namespace BonsaiProof.Compression.Lite.Disclosure

open BonsaiSpec.Scheme BonsaiSpec.Lite BonsaiSpec.Security.Compression
  BonsaiSpec.Security.Notions BonsaiSpec.Security.Lite SchemeGame
  Scheme.ProfileExtraction ProfileTables ROM ProfileB

variable {α β : Type}

namespace Shared
open ProfileStable

variable {g h : Table} {k l : profile.Key} (hs : Shared g h k l)
include hs

theorem proof_eq (D : Digest512)
    (ho : ∀ i, derived g k (selectedEndpoint profile D i) =
      derived h l (selectedEndpoint profile D i)) :
    ProfileT.proofs profile k (atHash g) (forest profile D) (profile.forsIndices D) =
    ProfileT.proofs profile l (atHash h) (forest profile D) (profile.forsIndices D) := by
  unfold ProfileT.proofs
  dsimp only
  simp only [hs.forest_eq,hs.parent]
  apply congrArg (Vector.ofFnM (m := Id))
  funext i
  have he := ho i
  rw [derived_eq, derived_eq] at he
  refine bind_congr fun _ => ?_
  exact congrArg (fun x => x >>= _) he

theorem step_same (L : Layer) (j : UInt32) (s : Bytes) (v : profile.Value)
    (ho : ∀ i, zeroAt (L.atIndex j) (digit (atHash g) k (L.atIndex j) v).run i →
      derived g k i = derived h l i) :
    step profile k (atHash g) L (none,j,s,v) = step profile l (atHash h) L (none,j,s,v) := by
  let a := L.atIndex j
  have he := hs.digit_eq a v
  unfold step
  dsimp only
  unfold digit at he ho
  rw [← he]
  generalize smallestCounter (m := Id) (α := profile.Value) _ = d at ho ⊢
  change Option (UInt32 × profile.Value) at d
  rcases d with _|⟨c,u⟩
  · rfl
  · have hh := hs.chains a (profile.wotsDigitAt u) (fun i => Nat.le_of_lt_succ (binary u i).isLt)
      (fun i hi => ho _ ⟨i,u,rfl,rfl,by simpa [vec] using hi⟩)
    apply (show Function.Injective (@Id.run (ForInStep (State profile))) from fun _ _ h => h)
    dsimp only [a] at hh
    simp only [Id.run_bind,show Id.run (some (c,u)) = some (c,u) from rfl,hh,hs.tree]

theorem loop_same (ls : List Layer) (j : UInt32) (s : Bytes) (v : profile.Value)
    (ho : ∀ i, (walk (atHash g) k ls j v).run i → derived g k i = derived h l i) :
    forIn ls (none,j,s,v) (step profile k (atHash g)) =
      forIn ls (none,j,s,v) (step profile l (atHash h)) := by
  induction ls generalizing j s v with
  | nil => simp
  | cons L ls ih =>
    simp only [walk,Id.run_bind,Id.run_pure] at ho
    have e := hs.step_same L j s v fun i he => ho i (.inl he)
    have ht (s' : Bytes) := ih (L.atIndex j).tree s' (treeRoot profile (atHash g) k L j)
      fun i he => ho i (.inr he)
    rw [List.forIn_cons,List.forIn_cons,← e]
    have hc := step_result profile k (atHash g) L j s v
    apply (show Function.Injective (@Id.run (State profile)) from fun _ _ h => h)
    simp only [Id.run_bind]
    rcases hc with h | ⟨s', h⟩ <;> rw [h]
    · exact ht s'

theorem after_same (R : profile.Value) (D : Digest512)
    (ho : ∀ i, (reveal (atHash g) k D).run i → derived g k i = derived h l i) :
    profile.signAt (atHash g) k R D = profile.signAt (atHash h) l R D := by
  let a := forest profile D
  let X := ProfileT.proofs profile k (atHash g) a (profile.forsIndices D)
  rw [reveal_eq] at ho
  have he := hs.proof_eq D fun i => ho _ (.inl ⟨i,rfl⟩)
  apply (show Function.Injective (@Id.run (Except SignError Bytes)) from fun _ _ h => h)
  simp only [signAt_eq, ← he]
  have hv : X.run.map Prod.fst = ProfileT.rootsAt profile (atHash g) k a :=
    ProfileT.proofs_roots profile g k _ _
  have ht (v : Vector profile.Value profile.forsTreeCount) :
      profile.T (atHash h) l.S a.forsRoots v = profile.T (atHash g) k.S a.forsRoots v := by
    simp only [Profile.T,Profile.long,hs.wide,hs.publicSeed]
  dsimp only [X,a] at hv ht
  simp only [hv,ht]
  have hx := hs.loop_same profile.layers (profile.index D) (R.toArray ++ X.run.toArray.flatMap Prod.snd)
    (firstValue profile (atHash g) k D) fun i hi => ho i (.inr hi)
  rw [ProfileT.firstValue_eq] at hx
  exact congrArg (fun s : Id (State profile) => ProfileStable.finish profile s.run) hx

theorem sign_same (he : k.public = l.public) (ctx M : Bytes)
    (ho : ∀ i, (observe (atHash g) k ctx M).run i → derived g k i = derived h l i) :
    profile.sign (atHash g) k ctx M = profile.sign (atHash h) l ctx M := by
  unfold observe at ho
  unfold Profile.sign
  cases hm : messageWithContext ctx M with
  | none => rfl
  | some m =>
    rw [hm] at ho
    dsimp only at ho ⊢
    rw [← hs.random he]
    generalize smallestCounter (profile.randomizer (atHash g) k m) = d at ho ⊢
    change Option (UInt32 × profile.Value × Digest512) at d
    rcases d with _ | ⟨_,R,D⟩
    · rfl
    · exact hs.after_same R D ho

end Shared

end BonsaiProof.Compression.Lite.Disclosure
