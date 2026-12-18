import BonsaiProof.Scheme.Extraction
import BonsaiProof.Scheme.Encodings
import BonsaiProof.Scheme.Logged
import BonsaiProof.Scheme.Natural

/-!
# The honest and forged calls of the roles F, H and T

The vocabulary that connects the extraction theorem to the evaluations that the specification
makes, for an arbitrary hash family `H : Hashes Id`. There is no oracle and no probability.

Source: spec sections 4 to 6. Verification evaluates the forged calls, the honest structure
evaluates the honest calls, and each evaluation of F, H or T by the key is one honest call (R5,
`BonsaiProof/Scheme/Classify.lean`).

- `trace x`, the list of evaluations that a computation over the logging hashes makes, and
  `Evaluated tr c`, which says that the point of the call `c` is among them, are in
  `BonsaiProof/Scheme/Logged.lean` with the predicates `Runs` and `Logs` on logged runs.
- `structureAt H k J` is the honest structure on the path of the position `J` as a computation in
  any monad, built from `forsSign`, `xmssTree`, `signedNode` and `otsCounter`; `structureOn` is
  its iteration over a list of positions. Both commute with monad morphisms
  (`natural_structureAt`, `natural_structureOn`).
- `HonestCall H k c`: `c` is an honest call of F, H or T of the key with seeds `k`: a one-time or
  FORS secret, a chain step, a one-time public key, a tree node, a FORS leaf, a FORS node or a
  FORS public key, at any position, with the honest values of `Honest` as payload. A tree
  node is a node that the key builds: in the built slice of its tree, or the leftmost node above
  it. So no honest call of H is at the address of a derived sibling.
- `Classified H k q`: the evaluation `q` is a call of the key, and an honest call if its role is
  F, H or T. A classified evaluation at the point of a call is that call
  (`Classified.of_point_eq`), with no condition on the public seed.
- `PathCall H k J c`: `c` is one of the honest calls that the collision events of the extraction
  theorem name at the position `J`. `ForgedCall H S J indices σ c`: `c` is one of the forged
  calls that they name for the signature `σ`.
- `CollisionEvent H k J indices σ`: the signature shows a collision of F, H or T between a call
  of `PathCall` and a call of `ForgedCall`.
-/

namespace BonsaiProof.Scheme

open BonsaiSpec.Scheme

/-! ## The honest structure as a computation -/

section Structure

variable {m : Type → Type} [Monad m]

/-- The honest structure on the path of the position `J`, computed with the functions of key
generation and signing: the FORS instance at `J` and, at each of the three layers, the tree, the
node that the one-time key on the path signs, and the counter search of that key for that node.
The results are dropped; the computation serves for its hash evaluations. -/
def structureAt (H : Hashes m) (k : Seeds) (J : UInt32) : m Unit := do
  let p0 := position 0 J
  let p1 := position 1 p0.tree
  let p2 := position 2 p1.tree
  let _ ← forsSign H k p0 (Vector.replicate 18 0)
  let _ ← xmssTree H k p0
  let V0 ← signedNode H k p0
  let _ ← otsCounter H k.S p0 V0
  let _ ← xmssTree H k p1
  let V1 ← signedNode H k p1
  let _ ← otsCounter H k.S p1 V1
  let _ ← xmssTree H k p2
  let V2 ← signedNode H k p2
  let _ ← otsCounter H k.S p2 V2

/-- The honest structure on the paths of a list of positions. -/
def structureOn (H : Hashes m) (k : Seeds) (positions : List UInt32) : m Unit :=
  positions.forM (structureAt H k)

end Structure

/-! ## Naturality of the honest structure -/

section Structure

variable {m n : Type → Type} [Monad m] [Monad n] [LawfulMonad m] [LawfulMonad n] (F : m →ᵐ n)
  (H : Hashes m)

/-- `structureAt` commutes with monad morphisms. -/
@[simp] theorem map_structureAt (k : Seeds) (J : UInt32) :
    F (structureAt H k J) = structureAt (H.map F) k J := by
  simp [structureAt]

/-- `structureOn` commutes with monad morphisms. -/
@[simp] theorem map_structureOn (k : Seeds) (positions : List UInt32) :
    F (structureOn H k positions) = structureOn (H.map F) k positions := by
  unfold structureOn
  rw [map_forM]
  exact congrArg _ (funext fun J => map_structureAt F H k J)

end Structure

/-- `structureAt` is natural in the monad. -/
theorem natural_structureAt (k : Seeds) (J : UInt32) :
    Natural fun _ _ H => structureAt H k J :=
  ⟨fun F H => map_structureAt F H k J⟩

/-- `structureOn` is natural in the monad. -/
theorem natural_structureOn (k : Seeds) (positions : List UInt32) :
    Natural fun _ _ H => structureOn H k positions :=
  ⟨fun F H => map_structureOn F H k positions⟩

/-! ## Honest calls -/

/-- The roles with one honest call per address: F, H and T. -/
def IsTweaked (c : Call) : Prop :=
  Encodings.role c = .F ∨ Encodings.role c = .H ∨ Encodings.role c = .T

/-- **The honest calls of F, H and T** of the key with seeds `k`, under the hash family `H`. -/
inductive HonestCall (H : Hashes Id) (k : Seeds) : Call → Prop
  /-- The secret of chain `i` of the one-time key at `p`. -/
  | otsSecret (p : Position) (i : ℕ) (hi : i < 53) :
    HonestCall H k (.F k.S (p.otsSecret i) k.skSeed)
  /-- Step `s` of chain `i` of the one-time key at `p`. -/
  | chainStep (p : Position) (i s : ℕ) (hi : i < 53) (hs : s < chainSteps) :
    HonestCall H k (.F k.S (p.chainStep i s) (Honest.chainValue H k p i s))
  /-- The public key of the one-time key at `p`. -/
  | otsKey (p : Position) :
    HonestCall H k (.T k.S p.otsPublicKey (Honest.chainEnds H k p).toArray)
  /-- The node at height `h + 1` and index `i` of the tree of `p` that the key builds: a node of
  the built slice, or, from the built height up, the leftmost node (the exponent is then 0 and
  `i = 0`). For a custody key these are the nodes of the full tree. -/
  | treeNode (p : Position) (h i : ℕ) (hh : h < height p.layer)
    (hi : i < 2 ^ (builtHeight k.mode p.layer - (h + 1))) :
    HonestCall H k (.H k.S (p.treeNode (h + 1) i) (Honest.treeNode H k p h (2 * i))
      (Honest.treeNode H k p h (2 * i + 1)))
  /-- The FORS secret at absolute index `x` of the FORS instance at `p`. -/
  | forsSecret (p : Position) (x : ℕ) (hx : x < 18 * 2 ^ forsHeight) :
    HonestCall H k (.F k.S (p.forsSecret x) k.skSeed)
  /-- The FORS leaf at absolute index `x` of the FORS instance at `p`. -/
  | forsLeaf (p : Position) (x : ℕ) (hx : x < 18 * 2 ^ forsHeight) :
    HonestCall H k (.F k.S (p.forsNode 0 x) (Honest.forsSecret H k p x))
  /-- The FORS node at height `h + 1` and absolute index `i` of the FORS instance at `p`. -/
  | forsNode (p : Position) (h i : ℕ) (hh : h < forsHeight)
    (hi : i < 18 * 2 ^ (forsHeight - (h + 1))) :
    HonestCall H k (.H k.S (p.forsNode (h + 1) i) (Honest.forsNode H k p h (2 * i))
      (Honest.forsNode H k p h (2 * i + 1)))
  /-- The public key of the FORS instance at `p`. -/
  | forsRoots (p : Position) :
    HonestCall H k (.T k.S p.forsRoots (Honest.forsRoots H k p).toArray)

/-- The evaluation `q` is a call of the key with seeds `k`, and if its role is F, H or T it is an
honest call. -/
def Classified (H : Hashes Id) (k : Seeds) (q : Query) : Prop :=
  ∃ c : Call, q.point = c.point ∧ Encodings.OfSeed k.S c ∧ (IsTweaked c → HonestCall H k c)

/-- A classified evaluation at the point of the call `c` is the call `c`: distinct calls have
distinct points (ENC2), so `c` is a call of the key, and an honest call if its role is F, H or
T. -/
theorem Classified.of_point_eq {H : Hashes Id} {k : Seeds} {q : Query} {c : Call}
    (h : Classified H k q) (hp : q.point = c.point) :
    Encodings.OfSeed k.S c ∧ (IsTweaked c → HonestCall H k c) := by
  obtain ⟨c', hp', hS, hh⟩ := h
  obtain rfl := Encodings.point_injective (hp'.symm.trans hp)
  exact ⟨hS, hh⟩

/-! ## The calls that the collision events name -/

/-- The honest calls of F, H and T that the collision events of `Event` name at the
position `J`: on the path of `J`, the tree nodes, the one-time public keys and the chain steps of
each layer, and the nodes, leaves and public key of the FORS instance at `J`.

Every call is one that the key builds, in either mode. A tree node is in the built slice of its
tree or is the leftmost node above it (`slice`), and a one-time key is at a leaf of the built
slice (`live`). For a custody key these conditions hold at every position. `structureAt`
evaluates every call of `PathCall` (`path_evaluated`). -/
inductive PathCall (H : Hashes Id) (k : Seeds) (J : UInt32) : Call → Prop
  | tree (ℓ : Fin 3) (j : ℕ) (hj : j < height ℓ)
    (slice : (pathPos J ℓ).leaf.toNat / 2 ^ (j + 1) <
      2 ^ (builtHeight k.mode (pathPos J ℓ).layer - (j + 1))) :
    PathCall H k J (.H k.S
      ((pathPos J ℓ).treeNode (j + 1) ((pathPos J ℓ).leaf.toNat / 2 ^ (j + 1)))
      (Honest.treeNode H k (pathPos J ℓ) j (2 * ((pathPos J ℓ).leaf.toNat / 2 ^ (j + 1))))
      (Honest.treeNode H k (pathPos J ℓ) j (2 * ((pathPos J ℓ).leaf.toNat / 2 ^ (j + 1)) + 1)))
  | otsKey (ℓ : Fin 3) (live : Live k (pathPos J ℓ)) :
    PathCall H k J (.T k.S (pathPos J ℓ).otsPublicKey (Honest.chainEnds H k (pathPos J ℓ)).toArray)
  | chain (ℓ : Fin 3) (i : Fin 53) (s : ℕ) (hs : s < chainSteps) (live : Live k (pathPos J ℓ)) :
    PathCall H k J (.F k.S ((pathPos J ℓ).chainStep i s) (Honest.chainValue H k (pathPos J ℓ) i s))
  | forsTree (j i : ℕ) (hj : j < forsHeight) (hi : i < 18 * 2 ^ (forsHeight - (j + 1))) :
    PathCall H k J (.H k.S ((pathPos J 0).forsNode (j + 1) i)
      (Honest.forsNode H k (pathPos J 0) j (2 * i))
      (Honest.forsNode H k (pathPos J 0) j (2 * i + 1)))
  | forsLeaf (x : ℕ) (hx : x < 18 * 2 ^ forsHeight) :
    PathCall H k J (.F k.S ((pathPos J 0).forsNode 0 x) (Honest.forsSecret H k (pathPos J 0) x))
  | forsRoots :
    PathCall H k J (.T k.S (pathPos J 0).forsRoots (Honest.forsRoots H k (pathPos J 0)).toArray)

/-- The forged calls of F, H and T that the collision events of `Event` name for the
signature `σ`, the position `J` and the FORS `indices`: the calls that verification makes with
the values it computes from `σ`. -/
inductive ForgedCall (H : Hashes Id) (S : Node) (J : UInt32) (indices : Vector ℕ 18)
    (σ : Signature) : Call → Prop
  | tree (ℓ : Fin 3) (j : Fin (height ℓ)) :
    ForgedCall H S J indices σ (.H S
      ((pathPos J ℓ).treeNode (j + 1) ((pathPos J ℓ).leaf.toNat / 2 ^ (j.val + 1)))
      (Forged.treeChildren H S (pathPos J ℓ) (Forged.signed H S J indices σ ℓ) (sigLayer σ ℓ) j).1
      (Forged.treeChildren H S (pathPos J ℓ) (Forged.signed H S J indices σ ℓ) (sigLayer σ ℓ) j).2)
  | otsKey (ℓ : Fin 3) :
    ForgedCall H S J indices σ (.T S (pathPos J ℓ).otsPublicKey
      (Forged.chainEnds H S (pathPos J ℓ) (Forged.signed H S J indices σ ℓ)
        (sigLayer σ ℓ)).toArray)
  | chain (ℓ : Fin 3) (i : Fin 53) (s : ℕ)
    (ge : Forged.digit H S (pathPos J ℓ) (Forged.signed H S J indices σ ℓ) (sigLayer σ ℓ) i ≤ s)
    (lt : s < chainSteps) :
    ForgedCall H S J indices σ (.F S ((pathPos J ℓ).chainStep i s)
      (Forged.chainValue H S (pathPos J ℓ) (Forged.signed H S J indices σ ℓ) (sigLayer σ ℓ) i s))
  | forsTree (t : Fin 18) (j : Fin forsHeight) :
    ForgedCall H S J indices σ (.H S
      ((pathPos J 0).forsNode (j + 1) (forsIndex indices t / 2 ^ (j.val + 1)))
      (Forged.forsChildren H S (pathPos J 0) indices σ.fors t j).1
      (Forged.forsChildren H S (pathPos J 0) indices σ.fors t j).2)
  | forsLeaf (t : Fin 18) :
    ForgedCall H S J indices σ
      (.F S ((pathPos J 0).forsNode 0 (forsIndex indices t)) σ.fors[t].secret)
  | forsRoots :
    ForgedCall H S J indices σ (.T S (pathPos J 0).forsRoots
      (Forged.forsRoots H S (pathPos J 0) indices σ.fors).toArray)

/-- **A collision of F, H or T.** The signature `σ` shows, at the position `J` and the FORS
`indices`, a collision between an honest call on the path of `J` and a forged call that
verification makes. It is the content of the six constructors of `Event` that carry a
collision of F, H or T. -/
def CollisionEvent (H : Hashes Id) (k : Seeds) (J : UInt32) (indices : Vector ℕ 18)
    (σ : Signature) : Prop :=
  ∃ honest forged, Collision H honest forged ∧ PathCall H k J honest ∧
    ForgedCall H k.S J indices σ forged

end BonsaiProof.Scheme
