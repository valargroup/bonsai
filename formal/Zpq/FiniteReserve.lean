module

public import Zpq.ReserveFresh

@[expose] public section
namespace Zpq.Game.Selection.Reserve
open ByteTrace Finset
noncomputable section
open scoped Classical

/-- Take the union over the finitely branching coin tree, including paths
that arise only after a cache hit or an unsuccessful signature request. -/
def gather (d : Coins α) (f : α → Finset Cell) : Finset Cell :=
  match d with
  | .result a => f a
  | .draw _ k => univ.biUnion fun i => gather (k i) f

theorem gathered (d : Coins α) (f : α → Finset Cell) :
    Every (fun a => f a ⊆ gather d f) d := by
  induction d with
  | result => exact fun _ h => h
  | draw bits k ih =>
    intro i
    have mono (c : Coins α) (s t : Finset Cell) (sub : s ⊆ t)
        (h : Every (fun a => f a ⊆ s) c) : Every (fun a => f a ⊆ t) c := by
      induction c with
      | result => exact Subset.trans h sub
      | draw _ _ step => exact fun j => step j (h j)
    exact mono _ _ _ (fun _ h => mem_biUnion.mpr ⟨i,mem_univ _,h⟩) (ih i)

theorem everyMap (d : Coins α) {p q : α → Prop} (h : Every p d)
    (f : ∀ x, p x → q x) : Every q d := by
  induction d with
  | result x => exact f x h
  | draw _ _ ih => exact fun i => ih i (h i)

def choices {R : Type} [Fintype R] (y : Cell) (f : R → R → Cell) : Finset Cell :=
  {y} ∪ univ.biUnion (fun r => univ.image (f r))

/-- A single request depends on the naming through at most one private
name. Enumerating the infinite type of message-indexed worlds is unnecessary. -/
def options (seed : Bytes) (h : History) (c : Call) : Finset Cell :=
  choices (.hash c.alg (0 :: blind h c)) (fun r t : Name =>
    Cell.hash c.alg ((policy seed (fun _ => Equiv.swap r t)).address h c))

private theorem unions {R : Type} [Fintype R] (x y : Cell) (f : R → R → Cell)
    (e : x = y ∨ ∃ r t, x = f r t) :
    x ∈ choices y f := by
  unfold choices
  rcases e with rfl | ⟨r,t,rfl⟩
  · exact mem_union_left _ (mem_singleton_self _)
  · exact mem_union_right _ (mem_biUnion.mpr ⟨r,mem_univ _,mem_image_of_mem _ (mem_univ t)⟩)

attribute [local irreducible] choices
theorem address_mem (seed : Bytes) (h : History) (c : Call) (w : Naming) :
    Cell.hash c.alg ((policy seed w).address h c) ∈ options seed h c := by
  have rep (z : Binding) (tag : UInt8) :
      privateKey w tag z =
        privateKey (fun _ => Equiv.swap z.2.2 (w z.2.1 z.2.2)) tag z := by
    simp [privateKey]
  have casesOf : (policy seed w).address h c = 0 :: blind h c ∨
      ∃ r t, (policy seed w).address h c =
        (policy seed (fun _ => Equiv.swap r t)).address h c := by
    simp only [policy]
    split
    · split
      · next z hz => exact Or.inr ⟨_,_,rep z 1⟩
      · split
        · next e => exact Or.inr ⟨_,_,rep e.choose 2⟩
        · exact Or.inl rfl
    · exact Or.inl rfl
  unfold options
  exact unions (.hash c.alg ((policy seed w).address h c)) (.hash c.alg (0 :: blind h c))
    (fun r t : Name => Cell.hash c.alg
      ((policy seed (fun _ => Equiv.swap r t)).address h c))
    (casesOf.imp (congrArg (Cell.hash c.alg)) (fun e =>
      ⟨e.choose,e.choose_spec.choose,congrArg (Cell.hash c.alg) e.choose_spec.choose_spec⟩))

def scope (seed : Bytes) (p : Program α) (h : History) (pos : ℕ) : Finset Cell :=
  match p with
  | .done _ => ∅
  | .bits b k => insert (.toss pos b) (univ.biUnion fun i => scope seed (k i) h (pos+1))
  | .ask c k => options seed h c ∪ gather (reply blind h c)
      (fun y => scope seed (k y) ((c,y)::h) pos)

def Unused (seed : Bytes) (w : Naming) (h : History) (pos : ℕ) : Cell → Prop
  | .toss j _ => pos ≤ j
  | .hash a x => ∀ b d, Occurs h b d → a = d.alg → x ≠ (policy seed w).address b d

def Ready (seed : Bytes) (w : Naming) (p : Program α) (h : History) (pos : ℕ)
    (keys : Finset Cell) : Prop :=
  match p with
  | .done _ => True
  | .bits b k => Cell.toss pos b ∈ keys ∧
      ∀ i, Ready seed w (k i) h (pos+1) (keys.erase (.toss pos b))
  | .ask c k =>
    let cell := Cell.hash c.alg ((policy seed w).address h c)
    (prior blind h c = none → cell ∈ keys) ∧
    Every (fun y => Ready seed w (k y) ((c,y)::h) pos (keys.erase cell)) (reply blind h c)

attribute [local irreducible] options policy sampleBytes
theorem sufficient (seed : Bytes) (w : Naming) (p : Program α) (h : History) (pos : ℕ)
    (keys : Finset Cell) (ok : Memo h)
    (enough : ∀ i ∈ scope seed p h pos, Unused seed w h pos i → i ∈ keys) :
    Ready seed w p h pos keys := by
  induction p generalizing h pos keys with
  | done => trivial
  | bits b k ih =>
    rw [scope] at enough
    refine ⟨enough _ (mem_insert_self ..) le_rfl,fun i => ih i _ _ _ ok ?_⟩
    intro j hj free
    have mem := mem_insert_of_mem (b := Cell.toss pos b)
      (mem_biUnion.mpr ⟨i,mem_univ _,hj⟩ : j ∈ univ.biUnion fun i => scope seed (k i) h (pos+1))
    cases j with
    | toss t width =>
      change pos+1 ≤ t at free
      exact mem_erase.mpr ⟨by simp; omega,enough _ mem (by exact Nat.le_of_succ_le free)⟩
    | hash => exact mem_erase.mpr ⟨by simp,enough _ mem free⟩
  | ask c k ih =>
    rw [scope] at enough
    rw [Ready]
    refine ⟨fun miss => enough (.hash c.alg ((policy seed w).address h c)) (mem_union.mpr (Or.inl (address_mem seed h c w)))
      (memo_fresh ok seed w c miss),?_⟩
    have valid : Every (fun y => ∀ v, prior blind h c = some v → y = v) (reply blind h c) := by
      unfold reply
      cases e : prior blind h c with
      | some v => exact fun _ eq => Option.some.inj eq
      | none =>
        generalize sampleBytes c.alg.width = d
        induction d with
        | result => simp [Every]
        | draw _ _ step => exact fun i => step i
    have both (d : Coins Bytes) (p q : Bytes → Prop) (u : Every p d) (v : Every q d) :
        Every (fun y => p y ∧ q y) d := by
      induction d with
      | result => exact ⟨u,v⟩
      | draw _ _ step => exact fun i => step i (u i) (v i)
    refine everyMap _ (both _ _ _ valid (gathered _ (fun y =>
      scope seed (k y) ((c,y)::h) pos))) ?_
    rintro y ⟨reuse,sub⟩
    refine ih y _ _ _ (memo_cons ok c y reuse) ?_
    intro j hj free
    have mem := mem_union_right (options seed h c) (sub hj)
    cases j with
    | toss => exact mem_erase.mpr ⟨by simp,enough _ mem free⟩
    | hash a x =>
      refine mem_erase.mpr ⟨?_,enough _ mem (fun b d o => free b d (o.later _))⟩
      intro eq
      obtain ⟨rfl,rfl⟩ := Cell.hash.inj eq
      exact free h c (.here h c y) rfl rfl

end
end Zpq.Game.Selection.Reserve
end
