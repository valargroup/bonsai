module

public import Zpq.Scheme
public import Mathlib.Tactic

@[expose] public section
namespace Zpq

/-- A collision at a step that both walks really execute. The inputs include the
sibling when walking a Merkle path. Hash comparison is at the same address. -/
def WalkCollision (hash left right : Nat → Bytes → Bytes) :
    List Nat → Bytes → Bytes → Prop
  | [], _, _ => False
  | i::rest, x, y =>
    let a := left i x
    let b := right i y
    (a ≠ b ∧ hash i a = hash i b) ∨
      WalkCollision hash left right rest (hash i a) (hash i b)

private def walk (hash payload : Nat → Bytes → Bytes) (steps : List Nat) (x : Bytes) : Bytes :=
  steps.foldlM (m := Id) (fun v i => hash i (payload i v)) x

private theorem walk_binding (hash left right : Nat → Bytes → Bytes) (agree : Nat → Prop)
    (steps : List Nat) (x y : Bytes)
    (parse : ∀ i ∈ steps, ∀ a b, left i a = right i b → a = b ∧ agree i)
    (root : walk hash left steps x = walk hash right steps y) :
    (x = y ∧ ∀ i ∈ steps, agree i) ∨ WalkCollision hash left right steps x y := by
  induction steps generalizing x y with
  | nil => exact Or.inl ⟨root, by simp⟩
  | cons i rest ih =>
    let a := left i x
    let b := right i y
    change walk hash left rest (hash i a) = walk hash right rest (hash i b) at root
    rcases ih _ _ (fun j hj => parse j (List.mem_cons_of_mem _ hj)) root with ⟨same, tail⟩ | col
    · by_cases eq : a = b
      · obtain ⟨xy, ok⟩ := parse i (List.mem_cons_self ..) x y eq
        exact Or.inl ⟨xy, by simpa using And.intro ok tail⟩
      · exact Or.inr (Or.inl ⟨eq, same⟩)
    · exact Or.inr (Or.inr col)

def pathPayload (index j : Nat) (path node : Bytes) : Bytes :=
  let sib := (path.drop (20*j)).take 20
  if index / 2^j % 2 = 0 then node ++ sib else sib ++ node

def parentAt (h : Hashes Id) (seed : Bytes) (addr : Nat → Nat → Bytes)
    (index j : Nat) := t h seed (addr (j+1) ((index / 2^j)/2))

/-- Two openings with the same computed root either agree on their node and every
consumed sibling or collide at an addressed truncated BLAKE2b-512 call on their paths.
Trailing bytes belong to the next field of the signature. -/
theorem merkle_binding (h : Hashes Id) (seed : Bytes) (addr : Nat → Nat → Bytes)
    (index height : Nat) (x y path other : Bytes)
    (hp : 20*height ≤ path.length) (hq : 20*height ≤ other.length)
    (root : ascend h seed addr x index height path = ascend h seed addr y index height other) :
    (x = y ∧ ∀ j < height, (path.drop (20*j)).take 20 = (other.drop (20*j)).take 20) ∨
      WalkCollision (parentAt h seed addr index) (fun j => pathPayload index j path)
        (fun j => pathPayload index j other) (List.range height) x y := by
  apply Or.imp_left (fun h => ⟨h.1, fun j hj => h.2 j (List.mem_range.mpr hj)⟩)
    (walk_binding (parentAt h seed addr index) (fun j => pathPayload index j path)
      (fun j => pathPayload index j other)
      (fun j => (path.drop (20*j)).take 20 = (other.drop (20*j)).take 20)
      (List.range height) x y ?_ root)
  intro j hj a b eq
  have hj := List.mem_range.mp hj
  have len : ((path.drop (20*j)).take 20).length = ((other.drop (20*j)).take 20).length := by
    simp only [List.length_take, List.length_drop]
    omega
  unfold pathPayload at eq
  split at eq
  · exact List.append_inj' eq len
  · exact (List.append_inj eq len).symm

/-- For equal chain addresses and step ranges, distinct starting values giving
the same endpoint collide on the actual truncated BLAKE2s-256 chain. -/
theorem chain_binding (h : Hashes Id) (seed : Bytes) (layer tree leaf i start count : Nat)
    (x y : Bytes) (same : chain h seed layer tree leaf i start count x =
      chain h seed layer tree leaf i start count y) :
    x = y ∨ WalkCollision (fun j => f h seed (address layer tree 0 leaf i (start+j)))
      (fun _ v => v) (fun _ v => v) (List.range count) x y :=
  (walk_binding _ _ _ (fun _ => True) (List.range count) x y
    (fun _ _ _ _ eq => ⟨eq, trivial⟩) same).imp_left And.left

end Zpq
end
