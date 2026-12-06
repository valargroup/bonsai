module

public import Zpq.AdaptiveSelection
public import Zpq.Grinding
public import Zpq.TraceCharges

@[expose] public section
namespace Zpq.Game.Selection
noncomputable section

abbrev Name := Fin 20 → Fin 256

def encode (r : Name) : Bytes := List.ofFn fun i => UInt8.ofFin (r i)

@[simp] theorem encode_length (r : Name) : (encode r).length = 20 := by simp [encode]

theorem encode_inj : Function.Injective encode := by
  intro x y h
  have eq := List.ofFn_injective h
  funext i
  exact congrArg UInt8.toFin (congrFun eq i)

def decode (xs : Bytes) : Option Name :=
  if h : xs.length = 20 then some fun i => (xs[i.val]'(by omega)).toFin else none

@[simp] theorem decode_encode (r : Name) : decode (encode r) = some r := by
  simp only [decode,List.length_ofFn, ↓reduceDIte, encode, List.getElem_ofFn,UInt8.toFin_ofFin]

theorem decode_exact {xs : Bytes} {r : Name} (h : decode xs = some r) : encode r = xs := by
  unfold decode at h
  split at h
  · next len =>
    cases h
    apply List.ext_getElem
    · simp [len]
    · intros; simp only [encode,List.getElem_ofFn]; rfl
  · contradiction

/-- Parse only exact inner queries. In particular an outer prequery
does not reveal the private name of a message's randomizer. -/
def readInner (pk : Bytes) (alg : Algorithm) (input : Bytes) : Option (Bytes × Name) :=
  match alg with
  | .blake2b => do
    let r ← decode ((input.drop label.length).take 20)
    let m := input.drop (label.length + 20 + pk.length)
    if input = innerInput (encode r) pk m then some (m,r) else none
  | _ => none

theorem read_exact (pk m : Bytes) (r : Name) :
    readInner pk .blake2b (innerInput (encode r) pk m) = some (m,r) := by
  have h : (innerInput (encode r) pk m).drop (label.length + 20 + pk.length) = m := by
    simpa only [innerInput,List.length_append, encode_length] using
      List.drop_left (l₁ := label ++ encode r ++ pk) (l₂ := m)
  have t : ((innerInput (encode r) pk m).drop label.length).take 20 = encode r := by
    simp only [innerInput, List.append_assoc, List.drop_left]
    simpa only [encode_length] using List.take_left (l₁ := encode r) (l₂ := pk ++ m)
  simp [readInner,t,h]

theorem read_sound {pk input m : Bytes} {r : Name} {alg : Algorithm}
    (h : readInner pk alg input = some (m,r)) :
    alg = .blake2b ∧ input = innerInput (encode r) pk m := by
  cases alg <;> simp [readInner,Option.bind_eq_some_iff] at h
  exact ⟨rfl, h.2.2 ▸ h.2.1⟩

/-- The exact firstAccepted loop, including repeated candidates and exhaustion,
commutes with a relabeling that preserves each parsed view. -/
theorem rename_search (mode : Mode) (f : ℕ → Bytes × View) (rename : Bytes → Bytes)
    (fuel start : ℕ) :
    let score := fun p : Bytes × View => positionScore mode p.2.index
    let lift := fun p : Bytes × View => (rename p.1,p.2)
    firstAccepted (m := Id) (fun i => lift (f i)) score 0 fuel start =
      (firstAccepted (m := Id) f score 0 fuel start).map lift := by
  dsimp only
  induction fuel generalizing start with
  | zero => rfl
  | succ n ih =>
    simp only [firstAccepted, Bind.bind, Pure.pure]
    split <;> [rfl; exact ih _]

/-- One fixed table evaluation, retaining the entire inner and outer
BLAKE2b replies. Both stages use the same randomizer bytes. -/
def trial (h : Hashes Id) (prf pk m : Bytes) (i : ℕ) : Bytes × View :=
  let r := randomizer h prf (pk.take 20) m i
  (r,digest h r pk m)

theorem asSearch (mode : Mode) (h : Hashes Id) (prf pk m : Bytes) :
    findRandomizer mode h prf pk m =
      firstAccepted (m := Id) (trial h prf pk m)
        (fun p => positionScore mode p.2.index) 0 (2^32) 0 := rfl

/-- The counter stream can repeat names. Preserve the private trial's
two replies when switching to the corresponding public randomizer. -/
theorem rename_find (mode : Mode) (src dst : Hashes Id) (prf pk m : Bytes)
    (rename : Bytes → Bytes)
    (keys : ∀ i, randomizer dst prf (pk.take 20) m i =
      rename (randomizer src prf (pk.take 20) m i))
    (inner : ∀ r, dst.blake2b (innerInput (rename r) pk m) =
      src.blake2b (innerInput r pk m))
    (outer : ∀ r, let x := src.blake2b (innerInput r pk m)
      dst.blake2b (outerInput (rename r) pk x) = src.blake2b (outerInput r pk x)) :
    findRandomizer mode dst prf pk m =
      (findRandomizer mode src prf pk m : Option (Bytes × View)).map
        (fun p => (rename p.1,p.2)) := by
  have same : trial dst prf pk m = fun i =>
      (rename (trial src prf pk m i).1, (trial src prf pk m i).2) := by
    funext i
    simp only [trial,keys,digest, Bind.bind,Pure.pure,inner,outer]
  rw [asSearch,asSearch,same]
  exact rename_search mode _ rename _ _

/-- Fix the remaining coins first. `raw` receives only previously disclosed
names, including the current inner lookup. This lets it implement outer
lookups and cached replies without consulting a future permutation. -/
structure Tape where
  pk : Bytes
  secret : Bytes
  prf : Bytes
  hashes : Bytes → Hashes Id
  coins : ℕ → (bits : ℕ) → Fin (2^bits)
  raw : Transcript → List (Algorithm × Bytes) → List (Bytes × Equiv.Perm Name) →
    List (Bytes × Name × Name) → Algorithm → Bytes → Bytes

def winner (mode : Mode) (t : Tape) (m : Bytes) : Option Name := do
  let sig ← (sign mode (t.hashes m) t.secret t.prf t.pk m : Option Bytes)
  decode (sig.take 20)

def render (π : Equiv.Perm Name) (sig : Bytes) : Bytes :=
  match decode (sig.take 20) with
  | none => sig
  | some r => encode (π.symm r) ++ sig.drop 20

theorem rendered (π : Equiv.Perm Name) (r : Name) (tail : Bytes) :
    render π (encode r ++ tail) = encode (π.symm r) ++ tail := by
  have h := List.take_left (l₁ := encode r) (l₂ := tail)
  have d := List.drop_left (l₁ := encode r) (l₂ := tail)
  rw [encode_length] at h d
  simp [render,h,d]

structure Public where
  log : Transcript := []
  queries : List (Algorithm × Bytes) := []
  released : List (Bytes × Equiv.Perm Name) := []
  rows : List (Bytes × Name × Name) := []
  toss : ℕ := 0

attribute [local irreducible] sign findRandomizer

/-- Run the existing adaptive Strategy. A repeated inner input can be
answered from the disclosed rows. Only a first prequery opens a test.
The final verifier cannot issue any prequeries before signing. -/
def compile (mode : Mode) (t : Tape) {s q : ℕ} (a : Strategy s q)
    (pub : Public) (seen : Bytes → Finset Name) (closed : Finset Bytes) :
    Search Bytes Name seen closed q :=
  match a with
  | .finish _ _ => .stop
  | .coins bits k =>
    compile mode t (k (t.coins pub.toss bits)) {pub with toss := pub.toss + 1} seen closed
  | .request m k =>
    match (sign mode (t.hashes m) t.secret t.prf t.pk m : Option Bytes) with
    | none => .stop
    | some sig => .release m fun π =>
      let out := render π sig
      compile mode t (k out)
        {pub with log := (m,out)::pub.log, released := (m,π)::pub.released} seen (insert m closed)
  | .hash alg input k =>
    let reply := fun rows => t.raw pub.log pub.queries pub.released rows alg input
    let after := {pub with queries := (alg,input) :: pub.queries}
    match readInner t.pk alg input with
    | none => .skip (compile mode t (k (reply pub.rows)) after seen closed)
    | some (m,r) =>
      if h : m ∉ closed ∧ r ∉ seen m then
        .test m r h.1 h.2 fun x =>
          let rows := (m,r,x)::pub.rows
          compile mode t (k (reply rows)) {after with rows} (Function.update seen m (insert r (seen m))) closed
      else .skip (compile mode t (k (reply pub.rows)) after seen closed)

def search (mode : Mode) (a : Bytes → Strategy s q) (t : Tape) :=
  compile mode t (a t.pk) {} (fun _ => ∅) ∅

theorem name_card : Fintype.card Name = 2^160 := by
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  decide

theorem selectedBound (mode : Mode) (a : Bytes → Strategy s q) (t : Tape)
    {domain : Finset Bytes} (cover : messages (search mode a t) ⊆ domain) :
    risk domain (winner mode t) (search mode a t) ≤ (q:ℚ) / 2^160 := by
  have h := adaptive (winner mode t) (search mode a t) cover
  rw [name_card, Nat.cast_pow, Nat.cast_ofNat] at h
  exact h

end
end Zpq.Game.Selection
end
