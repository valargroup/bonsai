module

public import Zpq.WideExceptions

@[expose] public section
namespace Zpq.Game.Selection.Wide
open ByteTrace Coupling
noncomputable section
open scoped Classical

variable {n b : ℕ}
abbrev Action (n : ℕ) := Fin n ⊕ Wide

def actions {b : ℕ} (x : Table n) : Schedule n b → List (Action n)
  | .stop => []
  | .release i k => .inl i :: actions x (k (x i))
  | .guess v k => .inr v :: actions x k

private theorem beforeRelease (x : Table n) (i : Fin n) (s : Schedule n b)
    (l r : List (Action n)) (eq : actions x s = l ++ .inr (x i) :: r)
    (hidden : .inl i ∉ l) : Guessed i x s := by
  induction s generalizing l with
  | stop => simp [actions] at eq
  | release j k ih =>
    cases l with
    | nil => simp [actions] at eq
    | cons a l =>
      obtain ⟨rfl,tail⟩ := List.cons.inj eq
      simp only [List.mem_cons,Sum.inl.injEq,not_or] at hidden
      exact ⟨Ne.symm hidden.1,ih _ _ tail hidden.2⟩
  | guess v k ih =>
    cases l with
    | nil => exact Or.inl (Sum.inr.inj (List.cons.inj eq).1).symm
    | cons a l => exact Or.inr (ih _ (List.cons.inj eq).2 (by simp_all))

/-- Spend one guess per raw call, even for malformed queries. Only the
value at an exact outer address is significant. -/
def extract (pk input : Bytes) : Wide :=
  (Function.invFun (fun p : Name × Wide =>
    outerInput (encode p.1) pk (bytesOf p.2)) input).2

theorem extract_exact (pk : Bytes) (r : Name) (v : Wide) :
    extract pk (outerInput (encode r) pk (bytesOf v)) = v := by
  have inj : Function.Injective (fun p : Name × Wide =>
      outerInput (encode p.1) pk (bytesOf p.2)) := by
    intro p q eq
    obtain ⟨a,b⟩ := outer_injective eq
    exact Prod.ext a (bytes_inj b)
  exact congrArg Prod.snd (Function.leftInverse_invFun inj (r,v))

abbrev Slots (n : ℕ) := Bytes × Name → Option (Fin n)

def step (idx : Slots n) (c : Call) : List (Action n) :=
  match c.origin with
  | .adversary pk _ =>
    .inr (extract pk c.input) ::
      (((readInner pk c.alg c.input).bind idx).map Sum.inl).toList
  | _ => []

def project (idx : Slots n) (h : History) : List (Action n) :=
  h.reverse.flatMap fun row => step idx row.1

theorem project_append (idx : Slots n) (a b : History) :
    project idx (a ++ b) = project idx b ++ project idx a := by simp [project]

/-- Each distinct visited inner input gets one coordinate. Repeated
requests reuse it. Coordinates may be allocated in order of first use. -/
structure Indexed (pk : Bytes) (h : History) (x : Table n) (idx : Slots n) : Prop where
  key : ∀ p, PublicKey p h → p = pk
  unique : ∀ a b i, idx a = some i → idx b = some i → a = b
  stored : ∀ o m r y, (⟨o,.blake2b,innerInput (encode r) pk m⟩,y) ∈ h →
    ∃ i, idx (m,r) = some i ∧ y = bytesOf (x i)

private theorem releaseWitness {pk : Bytes} {h past : History} {x : Table n} {idx : Slots n}
    (ok : Indexed pk h x idx) (sub : ∃ l, h = l ++ past) {m r i}
    (slot : idx (m,r) = some i) (mem : Sum.inl i ∈ project idx past) :
    ∃ old b, Occurs past b ⟨.adversary pk old,.blake2b,innerInput (encode r) pk m⟩ := by
  obtain ⟨l,hl⟩ := sub
  obtain ⟨⟨⟨o,alg,input⟩,y⟩,row,op⟩ := List.mem_flatMap.mp mem
  rw [List.mem_reverse] at row
  cases o with
  | internal | derive | verifier => simp [step] at op
  | adversary p log =>
    obtain ⟨front,back,e⟩ := List.append_of_mem row
    have key := ok.key p ⟨back,log,alg,input,Or.inl
      ⟨l ++ front,y,by rw [hl,e,List.append_assoc]⟩⟩
    subst p
    simp [step,Option.bind_eq_some_iff] at op
    obtain ⟨a,d,read,ha⟩ := op
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (ok.unique _ _ _ slot ha)
    obtain ⟨rfl,rfl⟩ := read_sound read
    exact ⟨log,back,front,y,e⟩

/-- Both directions in time use the complete history for the inner row
and only the strict past of the outer request for its disclosure. -/
theorem historyBad {pk : Bytes} {h : History} {x : Table n} {idx : Slots n}
    (ok : Indexed pk h x idx) (s : Schedule n b) (view : actions x s = project idx h)
    (bad : clean h = false) : Bad s x := by
  unfold clean at bad
  simp only [decide_eq_false_iff_not] at bad
  push Not at bad
  obtain ⟨p,key,bad⟩ := bad
  obtain rfl := ok.key p key
  by_cases clash : InnerCollision p h
  · obtain ⟨o,o',m,m',r,r',y,h1,h2,ne⟩ := clash
    obtain ⟨i,hi,e⟩ := ok.stored _ _ _ _ h1
    obtain ⟨j,hj,d⟩ := ok.stored _ _ _ _ h2
    left
    intro inj
    obtain rfl := inj (bytes_inj (e.symm.trans d))
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (ok.unique _ _ _ hi hj)
    exact ne rfl
  obtain ⟨o,m,r,y,log,past,row,call,hidden⟩ := bad clash
  obtain ⟨i,hi,rfl⟩ := ok.stored _ _ _ _ row
  obtain ⟨front,ans,eq⟩ := call
  right
  let c : Call := ⟨.adversary p log,.blake2b,outerInput (encode r) p (bytesOf (x i))⟩
  have sub : ∃ l, h = l ++ past := ⟨front ++ [(c,ans)],by rw [eq]; simp [c]⟩
  have part : ∃ t, actions x s = project idx past ++ .inr (x i) :: t := by
    rw [view,eq,project_append]
    simp only [project,List.reverse_cons,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,
      step,extract_exact,List.append_assoc,List.cons_append]
    exact ⟨_,rfl⟩
  obtain ⟨t,ht⟩ := part
  exact ⟨i,beforeRelease x i s _ t ht fun mem => hidden (releaseWitness ok sub hi mem)⟩

end
end Zpq.Game.Selection.Wide
end
