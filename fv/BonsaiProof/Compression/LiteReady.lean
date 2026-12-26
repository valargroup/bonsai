import BonsaiProof.Compression.LiteFirst

/-!
# Repeated messages and cache growth

At every request boundary each message has either an untouched
counter range or a result that will replay forever. Exhaustion is a
result too. The tree code can ask about siblings but can never disturb
a randomizer entry.
-/

open OracleSpec OracleComp

namespace BonsaiProof.Compression.Lite.Candidate

open BonsaiSpec.Scheme BonsaiSpec.Lite BonsaiSpec.Security.Compression
  BonsaiSpec.Security.Notions BonsaiSpec.Security.Lite OwnedKey ROM Predecessor

variable {α : Type} (k : profile.Key)

def Settled (m : Bytes) (s : State) :=
  ∃ v, Frozen (smallestCounter (attempt k m)) s v ∧
    ∀ d e, v = some (d,e) → Stored k m s e

def Ready (s : State) := ∀ m, New k m s 0 ∨ Settled k m s

variable {k} {s t : State} {m : Bytes}

theorem Settled.mono (h : Settled k m s) (he : Above s t) : Settled k m t := by
  obtain ⟨v,hf,hv⟩ := h
  exact ⟨v,hf.mono he,fun d e h => (hv d e h).mono _ _ he⟩

theorem ready_search (hs : Valid s.1) (h : Ready k s)
    {z : Option (UInt32 × Note) × State} (hz : z ∈ support (runSearch k m s)) :
    Ready k z.2 := by
  intro m'
  by_cases he : m' = m
  · subst m'
    exact .inr ⟨z.1,stable_search k m _ _ hs hz⟩
  rcases h m' with hn | hf
  · left
    intro d hd
    rw [unchanged s _ (other_message k m he d) hz]
    exact hn d hd
  · exact .inr (hf.mono (above hs hz))

/-- Forget the randomizer branch of the private function in any code
that only derives siblings. -/
def siblings : Profile.Hash (OracleComp Spec) where
  s := Prf.indexed.s
  b key a b := if key.size = 0 then liftM (Prf.honest.b key a b) else message .sibling b

theorem tree_eq (p : Profile) (S seed r : p.Value) (mode : Mode) (l : Layer) (a : Position) :
    p.tree Prf.indexed S seed r mode l a = p.tree siblings S seed r mode l a := by
  have he : siblingPersonalization.toArray ≠ randomizerPersonalization.toArray := by decide +kernel
  simp only [Profile.tree, Profile.chainValues, Profile.F, Profile.short, Profile.chainAt, Profile.T, Profile.long, siblings, Prf.indexed, he, ↓reduceIte]
  rfl

theorem after_eq (R : Node18) (D : Digest512) :
    profile.signAt Prf.indexed k R D = profile.signAt siblings k R D := by
  have h : ∀ a b, Prf.indexed.b #[] a b = siblings.b #[] a b := fun _ _ => rfl
  simp only [Profile.signAt,tree_eq,Profile.T,Profile.long,h]
  rfl

def outside (i : Index) : Budget (OracleComp Spec) where
  B _ a := AllQueriesSatisfy a (Avoid i)
  pure' _ := allQueriesSatisfy_pure _ _
  bind' h hf := allQueriesSatisfy_bind h hf
  mono _ h := h

theorem outside_cost (S : Node18) (m : Bytes) (c : UInt32) :
    ProfileB.Costs profile (outside (input S m c)) siblings := by
  constructor
  · intro a b
    refine allQueriesSatisfy_bind ?_ fun _ => allQueriesSatisfy_pure _ _
    exact avoids _ (Prf.honest.s a b)
  · intro key a b n _
    unfold Profile.long
    refine allQueriesSatisfy_bind ?_ fun _ => allQueriesSatisfy_pure _ _
    simp only [siblings]
    split
    · exact avoids _ _
    · exact (allQueriesSatisfy_query_iff _ _).mpr (by simp [Avoid,input])

def Quiet (a : OracleComp Spec α) := ∀ S m c, AllQueriesSatisfy a (Avoid (input S m c))

theorem quiet_tree (S seed r : Node18) (mode : Mode) (l : Layer) (a : Position) :
    Quiet (profile.tree Prf.indexed S seed r mode l a) := by
  erw [tree_eq]
  exact fun _ _ _ => (outside_cost _ _ _).tree _ _ _ _ _ _

theorem quiet_after (R : Node18) (D : Digest512) :
    Quiet (profile.signAt Prf.indexed k R D) := by
  rw [after_eq]
  exact fun _ _ _ => (outside_cost _ _ _).after _ _ _

theorem Quiet.ready {a : OracleComp Spec α} (ha : Quiet a)
    (hs : Valid s.1) (h : Ready k s) {z : α × State} (hz : z ∈ support (run a s)) :
    Ready k z.2 := by
  intro m
  rcases h m with hn | hf
  · left
    intro d hd
    erw [unchanged _ _ (ha k.S m d) hz]
    exact hn d hd
  · exact .inr (hf.mono (above hs hz))

end BonsaiProof.Compression.Lite.Candidate
