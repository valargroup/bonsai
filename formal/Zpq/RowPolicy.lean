module

public import Zpq.Reserve
public import Zpq.ExposedRows

@[expose] public section
namespace Zpq.Game.Selection.Reserve
open ByteTrace Coupling
noncomputable section
open scoped Classical

def Counter (seed input m : Bytes) : Prop :=
  ∃ key i, key.length = 20 ∧ input = keyedInput key (seed ++ label ++ m ++ be 4 i)

theorem counter_unique {seed input m j : Bytes} (a : Counter seed input m)
    (b : Counter seed input j) : m = j := by
  obtain ⟨key,i,len,rfl⟩ := a
  obtain ⟨other,k,size,e⟩ := b
  have eq := (keyedInjective (by omega) (by omega) e).2
  simp only [List.append_assoc,List.append_cancel_left_eq] at eq
  have lengths := congrArg List.length eq
  simp [be] at lengths
  exact (List.append_inj eq lengths).1

def renameCounter (seed : Bytes) (w : Naming) (c : Call) : Option (Equiv.Perm Name) :=
  match c.origin,c.alg with
  | .internal,.keyed =>
    if h : ∃ m, Counter seed c.input m then some (w h.choose) else none
  | _,_ => none

theorem rename_exact (seed : Bytes) (w : Naming) {key : Bytes} (len : key.length = 20)
    (m : Bytes) (i : ℕ) :
    renameCounter seed w ⟨.internal,.keyed,keyedInput key (seed ++ label ++ m ++ be 4 i)⟩ =
      some (w m) := by
  have e : Counter seed (keyedInput key (seed ++ label ++ m ++ be 4 i)) m := ⟨_,_,len,rfl⟩
  simp only [renameCounter]
  split
  · next h => rw [counter_unique h.choose_spec e]
  · next h => exact (h ⟨_,e⟩).elim

theorem sibling_unchanged (seed : Bytes) (w : Naming) {key : Bytes} (len : key.length = 20)
    (addr : Bytes) :
    renameCounter seed w ⟨.internal,.keyed,keyedInput key (seed ++ siblingLabel ++ addr)⟩ =
      none := by
  simp only [renameCounter]
  split
  · next h =>
    obtain ⟨m,k,i,l,eq⟩ := h
    have same := (keyedInjective (by omega) (by omega) eq).2
    simp only [List.append_assoc,List.append_cancel_left_eq] at same
    have start := congrArg (List.take label.length) same
    rw [List.take_left] at start
    rw [List.take_append_of_le_length (by decide : label.length ≤ siblingLabel.length)] at start
    exact (by decide : siblingLabel.take label.length ≠ label) start |>.elim
  · rfl

/-- At an internal inner lookup, the public key is carried in the input.
The seed check rules out tree hashes. Raw messages must name the actual
public key even when they include a second key with the same seed. -/
def parseKey (seed : Bytes) (c : Call) : Option Bytes :=
  match c.origin with
  | .adversary pk _ | .verifier pk _ => some pk
  | .internal =>
    let pk := (c.input.drop (label.length+20)).take 40
    if pk.take 20 = seed then some pk else none
  | .derive => none

def parse (seed : Bytes) (c : Call) : Option (Bytes × Bytes × Name) := do
  let pk ← parseKey seed c
  let row ← readInner pk c.alg c.input
  return (pk,row)

theorem internal_exact {seed root : Bytes} (hs : seed.length = 20) (hr : root.length = 20)
    (m : Bytes) (r : Name) :
    parse seed ⟨.internal,.blake2b,innerInput (encode r) (seed ++ root) m⟩ =
      some (seed ++ root,m,r) := by
  have e : (innerInput (encode r) (seed ++ root) m).drop (label.length+20) =
      seed ++ root ++ m := by
    simpa only [innerInput,List.length_append,encode_length,List.append_assoc] using
      List.drop_left (l₁ := label ++ encode r) (l₂ := (seed ++ root) ++ m)
  have t := List.take_left (l₁ := seed ++ root) (l₂ := m)
  have u := List.take_left (l₁ := seed) (l₂ := root)
  rw [List.length_append,hs,hr] at t
  rw [hs] at u
  change List.take 40 (seed ++ root ++ m) = _ at t
  simp only [parse,parseKey,e,t,u,↓reduceIte,Bind.bind,Option.bind,read_exact,pure]

theorem noTree {seed : Bytes} (hs : seed.length = 20) (addr nodes : Bytes) :
    parse seed ⟨.internal,.blake2b,seed ++ zeros 108 ++ addr ++ nodes⟩ = none := by
  unfold parse
  cases h : parseKey seed ⟨.internal,.blake2b,seed ++ zeros 108 ++ addr ++ nodes⟩ with
  | none => rfl
  | some pk =>
    have first : pk.take 20 = seed := by
      simp only [parseKey] at h
      split at h <;> simp_all
    cases e : readInner pk .blake2b (seed ++ zeros 108 ++ addr ++ nodes) with
    | none => simp only [Bind.bind,Option.bind,e]
    | some z =>
      obtain ⟨m,r⟩ := z
      have eq := (read_sound e).2.symm
      have pkEq := List.take_append_drop 20 pk
      rw [first] at pkEq
      rw [← pkEq] at eq
      exact (digestTreeDistinct hs (encode_length _) _ _ _ _ eq).elim
abbrev Binding := Bytes × Bytes × Name

def Bound (seed : Bytes) (h : History) (input : Bytes) (z : Binding) : Prop :=
  ∃ c y, (c,y) ∈ h ∧ parse seed c = some z ∧
    input = outerInput (encode z.2.2) z.1 y

/-- A self-delimiting table index, never a wire encoding. Retaining the
whole key makes the non-aliasing proof independent of key length. -/
def frame : Bytes → Bytes → Bytes
  | [], m => 0 :: m
  | x::xs, m => 1 :: x :: frame xs m

theorem frame_inj {a b m j : Bytes} (eq : frame a m = frame b j) : a = b ∧ m = j := by
  induction a generalizing b with
  | nil => cases b <;> simp_all [frame]
  | cons x xs ih =>
    cases b with
    | nil => simp [frame] at eq
    | cons y ys =>
      obtain ⟨e,f⟩ := List.cons.inj (List.cons.inj eq).2
      obtain ⟨rfl,rfl⟩ := ih f
      exact ⟨by rw [e],rfl⟩

def privateKey (w : Naming) (tag : UInt8) (z : Binding) :=
  tag :: (encode (w z.2.1 z.2.2) ++ frame z.1 z.2.1)

theorem private_inj {w : Naming} {tag tag' : UInt8} {z v : Binding}
    (h : privateKey w tag z = privateKey w tag' v) : tag = tag' ∧ z = v := by
  obtain ⟨p,m,r⟩ := z
  obtain ⟨k,j,s⟩ := v
  obtain ⟨ht,eq⟩ := List.cons.inj h
  obtain ⟨a,b⟩ := List.append_inj eq (by simp)
  have same : p = k ∧ m = j := frame_inj b
  obtain ⟨rfl,rfl⟩ := same
  exact ⟨ht,Prod.ext rfl (Prod.ext rfl ((w m).injective (encode_inj a)))⟩

def policy (seed : Bytes) (w : Naming) : Policy where
  rename _ := renameCounter seed w
  address h c :=
    match c.alg with
    | .blake2b =>
      match parse seed c with
      | some z => privateKey w 1 z
      | none =>
        if e : ∃ z, Bound seed h c.input z then privateKey w 2 e.choose
        else 0 :: blind h c
    | _ => 0 :: blind h c

theorem policyLaw (mode : Mode) (a : Bytes → Strategy s q) (w : Naming) (is : List Cell)
    (f : Bool × History → ℚ) :
    expect (seeded fun u l seed => (fill is).bind fun pool =>
      play (policy seed w) (session mode a u l seed) [] 0 pool) f =
      expect (traces mode a blind) f :=
  traceLaw mode a (fun _ _ seed => policy seed w) is f

end
end Zpq.Game.Selection.Reserve
end
