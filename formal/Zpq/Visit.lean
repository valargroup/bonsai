module

public import Zpq.SharedLaw

@[expose] public section
namespace Zpq.Game.Selection.Wide
open ByteTrace Coupling
noncomputable section
open scoped Classical

variable {n b fuel : ℕ} {pk : Bytes}

structure Book (n fuel : ℕ) where
  room : fuel ≤ n
  idx : Slots n
  unique : ∀ a b i, idx a = some i → idx b = some i → a = b
  bound : ∀ a i, idx a = some i → i.val + fuel < n

/-- An unused time slot may be skipped on a cache hit. No coordinate
for an unvisited message or randomizer needs to be reserved. -/
def Book.visit (d : Book n (fuel+1)) (key : Option (Bytes × Name)) :
    {e : Book n fuel // (∀ a i, d.idx a = some i → e.idx a = some i) ∧
      ∀ a, key = some a → ∃ i, e.idx a = some i} := by
  have room := d.room
  by_cases fresh : ∃ a, key = some a ∧ d.idx a = none
  · let a := fresh.choose
    have ha : key = some a ∧ d.idx a = none := fresh.choose_spec
    let i : Fin n := ⟨n-(fuel+1),by omega⟩
    let f := Function.update d.idx a (some i)
    have casesOf (z j) (h : f z = some j) : (z = a ∧ j = i) ∨ d.idx z = some j := by
      by_cases eq : z = a
      · subst z; exact Or.inl ⟨rfl,by simpa [f,eq_comm] using h⟩
      · exact Or.inr (by simpa [f,eq] using h)
    have free (z) (h : d.idx z = some i) : False := by
      have := d.bound _ _ h
      dsimp [i] at this
      omega
    refine ⟨⟨by omega,f,?_,?_⟩,?_,?_⟩
    · intro z w j h k
      rcases casesOf z j h with ⟨rfl,rfl⟩ | hz <;>
        rcases casesOf w _ k with ⟨rfl,eq⟩ | hw
      · rfl
      · exact (free _ hw).elim
      · subst j; exact (free _ hz).elim
      · exact d.unique _ _ _ hz hw
    · intro z j h
      rcases casesOf z j h with ⟨_,rfl⟩ | old
      · dsimp [i]; omega
      · have := d.bound _ _ old; omega
    · intro z j h
      have ne : z ≠ a := by rintro rfl; simp [ha.2] at h
      exact (Function.update_of_ne ne _ _).trans h
    · intro z hz
      obtain rfl := Option.some.inj (hz.symm.trans ha.1)
      exact ⟨i,Function.update_self ..⟩
  · refine ⟨⟨by omega,d.idx,d.unique,fun a i h => ?_⟩,fun _ _ h => h,?_⟩
    · have := d.bound _ _ h; omega
    · intro z hz
      cases h : d.idx z with
      | none => exact (fresh ⟨z,hz,h⟩).elim
      | some i => exact ⟨i,rfl⟩

def SameKey (pk : Bytes) (c : Call) : Prop :=
  match c.origin with
  | .adversary p _ | .verifier p _ => p = pk
  | _ => True

theorem same_of_public {h : History} {c : Call} {y : Bytes}
    (key : SameKey pk c) (old : ∀ p, PublicKey p h → p = pk) :
    ∀ p, PublicKey p ((c,y)::h) → p = pk := by
  rintro p ⟨b,l,a,x,call⟩
  rcases call with ⟨_ | ⟨r,rs⟩,z,e⟩ | ⟨_ | ⟨r,rs⟩,z,e⟩
  · obtain rfl := (Prod.mk.inj (List.cons.inj e).1).1
    exact key
  · exact old p ⟨b,l,a,x,Or.inl ⟨rs,z,(List.cons.inj e).2⟩⟩
  · obtain rfl := (Prod.mk.inj (List.cons.inj e).1).1
    exact key
  · exact old p ⟨b,l,a,x,Or.inr ⟨rs,z,(List.cons.inj e).2⟩⟩

theorem stable {h : History} {x : Table n} {idx next : Slots n}
    (ok : Indexed pk h x idx) (keep : ∀ a i, idx a = some i → next a = some i) :
    project next h = project idx h := by
  unfold project
  apply List.flatMap_congr
  rintro ⟨⟨o,alg,input⟩,y⟩ mem
  rw [List.mem_reverse] at mem
  cases o with
  | derive | internal | verifier => rfl
  | adversary p log =>
    obtain ⟨front,back,eq⟩ := List.append_of_mem mem
    obtain rfl := ok.key p ⟨back,log,alg,input,Or.inl ⟨front,y,eq⟩⟩
    cases read : readInner p alg input with
    | none => simp [step,read]
    | some pair =>
      obtain ⟨m,r⟩ := pair
      obtain ⟨rfl,rfl⟩ := read_sound read
      obtain ⟨i,hi,_⟩ := ok.stored _ _ _ _ mem
      simp [step,read,hi,keep _ _ hi]

structure Prefix (pk : Bytes) (n fuel : ℕ) where
  book : Book n fuel
  history : Table n → History
  view : List (Action n)
  ok : ∀ x, Indexed pk (history x) x book.idx
  projected : ∀ x, project book.idx (history x) = view

def Prefix.add (p : Prefix pk n (fuel+1)) (c : Call) (key : SameKey pk c) (fallback : Bytes := []) :
    Prefix pk n fuel := by
  let k := readInner pk c.alg c.input
  let e := p.book.visit k
  let value (x : Table n) := ((k.bind e.val.idx).map fun i => bytesOf (x i)).getD fallback
  refine ⟨e.val,fun x => (c,value x)::p.history x,p.view ++ step e.val.idx c,?_,?_⟩
  · intro x
    refine ⟨same_of_public key (p.ok x).key,e.val.unique,?_⟩
    intro o m r y mem
    rcases List.mem_cons.mp mem with eq | old
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq.symm
      have read : k = some (m,r) := read_exact _ _ _
      obtain ⟨i,hi⟩ := e.property.2 _ read
      exact ⟨i,hi,by simp [value,read,hi]⟩
    · obtain ⟨i,hi,eq⟩ := (p.ok x).stored _ _ _ _ old
      exact ⟨i,e.property.1 _ _ hi,eq⟩
  · intro x
    rw [← p.projected x,← stable (p.ok x) e.property.1]
    simp [project]

end
end Zpq.Game.Selection.Wide
end
