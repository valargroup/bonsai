import BonsaiSpec.Scheme.KeyGen
import BonsaiSpec.Scheme.Sign
import BonsaiSpec.Scheme.Trace
import PolyFun.Control.Monad.Hom
import Mathlib.Control.Monad.Basic
import Mathlib.Data.Nat.Notation

/-!
# Naturality of the specification

Every function of the specification commutes with monad morphisms:
`F (fn H …) = fn (H.map F) …`, where `H.map F` transports the primitives of `H` along `F`. There
is no oracle and no probability: a monad morphism relates any two monads.

- `Hashes.map F H` is the hash family `H` transported along `F : m →ᵐ n`.
- `map_fn` is the naturality of the function `fn`, one simp lemma per function. The tactic
  `natural [defs]` proves it: it unfolds the definitions and pushes `F` through the monad
  operations with the lemmas of the callees.
- `Natural g` packages the naturality of one function with its arguments fixed, as a family
  `g m H` over all monads. `natural_fn` is `Natural fun _ _ H => fn H …`. This file has
  `natural_fn` for the functions of the specification. For a computation that a proof file
  defines (`structureAt`, `structureOn`, the computations over cells), `map_fn` and `natural_fn`
  follow its definition.

The consequences of `Natural g` for oracle handlers, tables and caches are in
`BonsaiProof/StandardModel/Bridge.lean`.
-/

namespace BonsaiSpec.Scheme

variable {m n : Type → Type} [Monad m] [Monad n]

/-- The primitives of `H` transported along the monad morphism `F`. -/
def Hashes.map (F : m →ᵐ n) (H : Hashes m) : Hashes n where
  query point := F (H.query point)

end BonsaiSpec.Scheme

namespace BonsaiProof.Scheme

open BonsaiSpec.Scheme

/-! ## The lemmas `map_fn` -/

/-- One step of a naturality proof after unfolding: close the goal, descend under a bind, split a
`match`, or simplify with the naturality lemmas of the callees. -/
macro "natural_step" : tactic =>
  `(tactic| first
    | rfl
    | (refine bind_congr fun _ => ?_)
    | split
    | simp [*])

/-- Proves `F (g H …) = g (H.map F) …` for a specification function `g`: unfolds the given
definitions, pushes `F` through the monad operations with the naturality lemmas of the callees
(simp lemmas), and case-splits where a `match` blocks it. -/
macro "natural" "[" ds:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (simp [$ds,*] <;> repeat' natural_step))

section Naturality

variable {m n : Type → Type} [Monad m] [Monad n] (F : m →ᵐ n) (H : Hashes m)

theorem map_foldlM {α β : Type} (f : β → α → m β) (init : β) (l : List α) :
    F (l.foldlM f init) = l.foldlM (fun b a => F (f b a)) init := by
  induction l generalizing init with
  | nil => simp
  | cons a l ih => simp [ih]

theorem map_forM {α : Type} (f : α → m PUnit) (l : List α) :
    F (l.forM f) = l.forM fun a => F (f a) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.forM_eq_forM, List.forM_cons, MonadHom.mmap_bind] at ih ⊢
    exact bind_congr fun _ => ih

theorem map_query (point : Point) : F (H.query point) = (H.map F).query point := rfl

@[simp] theorem map_F (S : Node) (A : Address) (X : Node) : F (H.F S A X) = (H.map F).F S A X :=
  map_query F H (Call.F S A X).point

@[simp] theorem map_G (S : Node) (A : Address) (V : Node) (c : UInt32) :
    F (H.G S A V c) = (H.map F).G S A V c :=
  map_query F H (Call.G S A V c).point

@[simp] theorem map_H (S : Node) (A : Address) (L R : Node) :
    F (H.H S A L R) = (H.map F).H S A L R :=
  map_query F H (Call.H S A L R).point

@[simp] theorem map_I (R : Node) (pk : PublicKey) (M' : Bytes) :
    F (H.I R pk M') = (H.map F).I R pk M' :=
  map_query F H (Call.I R pk M').point

@[simp] theorem map_D (R S : Node) (digestI : Vector UInt8 64) :
    F (H.D R S digestI) = (H.map F).D R S digestI :=
  map_query F H (Call.D R S digestI).point

@[simp] theorem map_paramHash : F H.paramHash = (H.map F).paramHash :=
  map_query F H (Call.paramHash).point

@[simp] theorem map_rootFromPath (parent : Nat → Nat → Node → Node → m Node) (height index : Nat)
    (node : Node) (path : List Node) :
    F (rootFromPath parent height index node path) =
      rootFromPath (fun h i L R => F (parent h i L R)) height index node path := by
  induction path generalizing height index node with
  | nil => simp [rootFromPath]
  | cons sibling rest ih => simp [rootFromPath, ih]

@[simp] theorem map_forsLeaf (S : Node) (p : Position) (x : Nat) (secret : Node) :
    F (forsLeaf H S p x secret) = forsLeaf (H.map F) S p x secret := by
  simp [forsLeaf]

@[simp] theorem map_forsParent (S : Node) (p : Position) (h i : Nat) (L R : Node) :
    F (forsParent H S p h i L R) = forsParent (H.map F) S p h i L R := by
  simp [forsParent]

@[simp] theorem map_treeParent (S : Node) (p : Position) (h i : Nat) (L R : Node) :
    F (treeParent H S p h i L R) = treeParent (H.map F) S p h i L R := by
  simp [treeParent]

@[simp] theorem map_digitHash (S : Node) (p : Position) (V : Node) (c : UInt32) :
    F (digitHash H S p V c) = digitHash (H.map F) S p V c := by
  simp [digitHash]

@[simp] theorem map_messageDigest (R : Node) (pk : PublicKey) (M' : Bytes) :
    F (messageDigest H R pk M') = messageDigest (H.map F) R pk M' := by
  simp [messageDigest]

@[simp] theorem map_otsSecret (k : Seeds) (p : Position) (index : Nat) :
    F (otsSecret H k p index) = otsSecret (H.map F) k p index := by
  simp [otsSecret]

@[simp] theorem map_forsSecret (k : Seeds) (p : Position) (x : Nat) :
    F (forsSecret H k p x) = forsSecret (H.map F) k p x := by
  simp [forsSecret]

@[simp] theorem map_forsRootFromProof (S : Node) (p : Position) (t index : Nat)
    (proof : ForsProof) :
    F (forsRootFromProof H S p t index proof) = forsRootFromProof (H.map F) S p t index proof := by
  simp [forsRootFromProof]

@[simp] theorem map_searchFrom {α : Type} (attempt : UInt32 → m (Option α)) (fuel : Nat)
    (c : UInt32) :
    F (searchFrom attempt fuel c) = searchFrom (fun c => F (attempt c)) fuel c := by
  induction fuel generalizing c with
  | zero => simp [searchFrom]
  | succ fuel ih => natural [searchFrom, ih]

@[simp] theorem map_smallestCounter {α : Type} (attempt : UInt32 → m (Option α)) :
    F (smallestCounter attempt) = smallestCounter fun c => F (attempt c) := by
  simp [smallestCounter]

variable [LawfulMonad m] [LawfulMonad n]

@[simp] theorem map_vectorOfFnM {α : Type} {k : Nat} (f : Fin k → m α) :
    F (Vector.ofFnM f) = Vector.ofFnM fun i => F (f i) := by
  induction k with
  | zero => simp
  | succ k ih => simp [Vector.ofFnM_succ, ih]

@[simp] theorem map_T (S : Node) (A : Address) (X : Array Node) :
    F (H.T S A X) = (H.map F).T S A X :=
  (F.mmap_map _ _).trans (congrArg _ (map_query F H (Call.T S A X).point))

@[simp] theorem map_seed (K : MasterKey) (mode : Mode) (role : UInt8)
    (hashP : Vector UInt8 64) : F (H.seed K mode role hashP) = (H.map F).seed K mode role hashP :=
  (F.mmap_map _ _).trans (congrArg _ (map_query F H (Call.seed K mode role hashP).point))

@[simp] theorem map_randomizer (prf S : Node) (M' : Bytes) (c : UInt32) :
    F (H.randomizer prf S M' c) = (H.map F).randomizer prf S M' c :=
  (F.mmap_map _ _).trans (congrArg _ (map_query F H (Call.randomizer prf S M' c).point))

@[simp] theorem map_sibling (prf S : Node) (A : Address) :
    F (H.sibling prf S A) = (H.map F).sibling prf S A :=
  (F.mmap_map _ _).trans (congrArg _ (map_query F H (Call.sibling prf S A).point))


/-! ### Verification -/

@[simp] theorem map_forsPublicKey (S : Node) (p : Position) (roots : Vector Node 18) :
    F (forsPublicKey H S p roots) = forsPublicKey (H.map F) S p roots := by
  simp [forsPublicKey]

@[simp] theorem map_forsPublicKeyFromSig (S : Node) (p : Position) (indices : Vector Nat 18)
    (proofs : Vector ForsProof 18) :
    F (forsPublicKeyFromSig H S p indices proofs) =
      forsPublicKeyFromSig (H.map F) S p indices proofs := by
  natural [forsPublicKeyFromSig]

omit [LawfulMonad m] [LawfulMonad n] in
@[simp] theorem map_chain (S : Node) (p : Position) (index : Nat) (X : Node) (start stop : Nat) :
    F (chain H S p index X start stop) = chain (H.map F) S p index X start stop := by
  simp [chain, map_foldlM]

@[simp] theorem map_otsPublicKey (S : Node) (p : Position) (ends : Vector Node 53) :
    F (otsPublicKey H S p ends) = otsPublicKey (H.map F) S p ends := by
  simp [otsPublicKey]

@[simp] theorem map_otsPublicKeyFromSig (S : Node) (p : Position) (V : Node) (counter : UInt32)
    (values : Vector Node 53) :
    F (otsPublicKeyFromSig H S p V counter values) =
      otsPublicKeyFromSig (H.map F) S p V counter values := by
  natural [otsPublicKeyFromSig]

@[simp] theorem map_xmssRootFromSig (S : Node) (p : Position) (V : Node)
    (layer : XmssSig (height p.layer)) :
    F (xmssRootFromSig H S p V layer) = xmssRootFromSig (H.map F) S p V layer := by
  natural [xmssRootFromSig]

/-- `map_xmssRootFromSig` at `position layer J`, in the form in which `verifySignature` uses it. -/
@[simp] theorem map_xmssRootFromSig_position (S : Node) (layer : Fin 3) (J : UInt32) (V : Node)
    (sig : XmssSig (height layer)) :
    F (xmssRootFromSig H S (position layer J) V sig) =
      xmssRootFromSig (H.map F) S (position layer J) V sig :=
  map_xmssRootFromSig F H S (position layer J) V sig

@[simp] theorem map_verifySignature (pk : PublicKey) (M' : Bytes) (sig : Signature) :
    F (verifySignature H pk M' sig) = verifySignature (H.map F) pk M' sig := by
  natural [verifySignature]

@[simp] theorem map_verify (pk ctx M sig : Bytes) :
    F (verify H pk ctx M sig) = verify (H.map F) pk ctx M sig := by
  natural [verify]

/-! ### Key generation -/

@[simp] theorem map_subtree (leaf : Nat → m Node) (parent : Nat → Nat → Node → Node → m Node)
    (x h i : Nat) :
    F (subtree leaf parent x h i) =
      subtree (fun i => F (leaf i)) (fun h i L R => F (parent h i L R)) x h i := by
  induction h generalizing i with
  | zero => simp [subtree]
  | succ h ih => natural [subtree, ih]

@[simp] theorem map_prunedSubtree (leaf : Nat → m Node)
    (parent : Nat → Nat → Node → Node → m Node) (sibling : Nat → m Node) (built x h : Nat) :
    F (prunedSubtree leaf parent sibling built x h) =
      prunedSubtree (fun i => F (leaf i)) (fun h i L R => F (parent h i L R))
        (fun h => F (sibling h)) built x h := by
  induction h with
  | zero => simp [prunedSubtree]
  | succ h ih => natural [prunedSubtree, ih]

@[simp] theorem map_derivedSibling (S prf : Node) (p : Position) (h : Nat) :
    F (derivedSibling H S prf p h) = derivedSibling (H.map F) S prf p h := by
  simp [derivedSibling]

@[simp] theorem map_deriveSeeds (K : MasterKey) (mode : Mode) :
    F (deriveSeeds H K mode) = deriveSeeds (H.map F) K mode := by
  simp [deriveSeeds]

omit [LawfulMonad m] [LawfulMonad n] in
@[simp] theorem map_otsChainValue (k : Seeds) (p : Position) (index step : Nat) :
    F (otsChainValue H k p index step) = otsChainValue (H.map F) k p index step := by
  simp [otsChainValue]

@[simp] theorem map_otsLeaf (k : Seeds) (p : Position) :
    F (otsLeaf H k p) = otsLeaf (H.map F) k p := by
  natural [otsLeaf]

@[simp] theorem map_xmssTree (k : Seeds) (p : Position) :
    F (xmssTree H k p) = xmssTree (H.map F) k p := by
  simp [xmssTree]

@[simp] theorem map_xmssRoot (k : Seeds) (layer : Fin 3) (tree : UInt32) :
    F (xmssRoot H k layer tree) = xmssRoot (H.map F) k layer tree :=
  (F.mmap_map _ _).trans (congrArg _ (map_xmssTree F H k _))

@[simp] theorem map_keyGen (K : MasterKey) (S : Node) (mode : Mode) :
    F (keyGen H K S mode) = keyGen (H.map F) K S mode := by
  natural [keyGen]

/-! ### Signing -/

@[simp] theorem map_randomizerCandidate (sk : SecretKey) (M' : Bytes) (c : UInt32) :
    F (randomizerCandidate H sk M' c) = randomizerCandidate (H.map F) sk M' c := by
  simp [randomizerCandidate]

@[simp] theorem map_findRandomizer (sk : SecretKey) (M' : Bytes) :
    F (findRandomizer H sk M') = findRandomizer (H.map F) sk M' := by
  simp [findRandomizer]

@[simp] theorem map_forsTree (k : Seeds) (p : Position) (t index : Nat) :
    F (forsTree H k p t index) = forsTree (H.map F) k p t index := by
  simp [forsTree]

@[simp] theorem map_forsSign (k : Seeds) (p : Position) (indices : Vector Nat 18) :
    F (forsSign H k p indices) = forsSign (H.map F) k p indices := by
  natural [forsSign]

@[simp] theorem map_otsAttempt (S : Node) (p : Position) (V : Node) (c : UInt32) :
    F (otsAttempt H S p V c) = otsAttempt (H.map F) S p V c := by
  simp [otsAttempt]

@[simp] theorem map_otsCounter (S : Node) (p : Position) (V : Node) :
    F (otsCounter H S p V) = otsCounter (H.map F) S p V := by
  simp [otsCounter]

@[simp] theorem map_otsSign (k : Seeds) (p : Position) (V : Node) :
    F (otsSign H k p V) = otsSign (H.map F) k p V := by
  natural [otsSign]

@[simp] theorem map_xmssSign (k : Seeds) (p : Position) (V : Node) :
    F (xmssSign H k p V) = xmssSign (H.map F) k p V := by
  natural [xmssSign]

@[simp] theorem map_signedNode (k : Seeds) (p : Position) :
    F (signedNode H k p) = signedNode (H.map F) k p := by
  natural [signedNode]

@[simp] theorem map_signMessageWithContext (sk : SecretKey) (M' : Bytes) :
    F (signMessageWithContext H sk M') = signMessageWithContext (H.map F) sk M' := by
  natural [signMessageWithContext]

@[simp] theorem map_signDetail (sk : SecretKey) (ctx M : Bytes) :
    F (signDetail H sk ctx M) = signDetail (H.map F) sk ctx M := by
  natural [signDetail]

@[simp] theorem map_sign (sk : SecretKey) (ctx M : Bytes) :
    F (sign H sk ctx M) = sign (H.map F) sk ctx M := by
  simp [sign]

end Naturality

/-! ## Natural families -/

section Natural

/-- The family `g`, a computation over hash functions in every monad, commutes with monad
morphisms. For a function `fn` of the specification, `Natural fun _ _ H => fn H …` is the lemma
`map_fn` above. -/
structure Natural {α : Type} (g : (m : Type → Type) → [Monad m] → Hashes m → m α) : Prop where
  /-- `g` commutes with every morphism between lawful monads. -/
  map_eq : ∀ {m n : Type → Type} [Monad m] [Monad n] [LawfulMonad m] [LawfulMonad n]
    (F : m →ᵐ n) (H : Hashes m), F (g m H) = g n (H.map F)

theorem natural_keyGen (K : MasterKey) (S : Node) (mode : Mode) :
    Natural fun _ _ H => keyGen H K S mode :=
  ⟨fun F H => map_keyGen F H K S mode⟩

theorem natural_signMessageWithContext (sk : SecretKey) (M' : Bytes) :
    Natural fun _ _ H => signMessageWithContext H sk M' :=
  ⟨fun F H => map_signMessageWithContext F H sk M'⟩

theorem natural_sign (sk : SecretKey) (ctx M : Bytes) : Natural fun _ _ H => sign H sk ctx M :=
  ⟨fun F H => map_sign F H sk ctx M⟩

theorem natural_verify (pk ctx M sig : Bytes) : Natural fun _ _ H => verify H pk ctx M sig :=
  ⟨fun F H => map_verify F H pk ctx M sig⟩

variable {α β : Type} {g : (m : Type → Type) → [Monad m] → Hashes m → m α}

/-- Post-processing the result of a natural family gives a natural family. -/
theorem Natural.map (hg : Natural g) (φ : α → β) : Natural fun m _ H => φ <$> g m H :=
  ⟨fun F H => (F.mmap_map _ _).trans (congrArg _ (hg.map_eq F H))⟩

/-! ### The functions of the specification -/

/-- `signedNode` is natural in the monad. -/
theorem natural_signedNode (k : Seeds) (p : Position) :
    Natural fun _ _ H => signedNode H k p :=
  ⟨fun F H => map_signedNode F H k p⟩

/-- `otsCounter` is natural in the monad. -/
theorem natural_otsCounter (S : Node) (p : Position) (V : Node) :
    Natural fun _ _ H => otsCounter H S p V :=
  ⟨fun F H => map_otsCounter F H S p V⟩

/-- `forsSign` is natural in the monad. -/
theorem natural_forsSign (k : Seeds) (p : Position) (indices : Vector ℕ 18) :
    Natural fun _ _ H => forsSign H k p indices :=
  ⟨fun F H => map_forsSign F H k p indices⟩

/-- `xmssSign` is natural in the monad. -/
theorem natural_xmssSign (k : Seeds) (p : Position) (V : Node) :
    Natural fun _ _ H => xmssSign H k p V :=
  ⟨fun F H => map_xmssSign F H k p V⟩

/-- `findRandomizer` is natural in the monad. -/
theorem natural_findRandomizer (sk : SecretKey) (M' : Bytes) :
    Natural fun _ _ H => findRandomizer H sk M' :=
  ⟨fun F H => map_findRandomizer F H sk M'⟩

/-- `xmssTree` is natural in the monad. -/
theorem natural_xmssTree (k : Seeds) (p : Position) : Natural fun _ _ H => xmssTree H k p :=
  ⟨fun F H => map_xmssTree F H k p⟩

/-- `otsChainValue` is natural in the monad. -/
theorem natural_otsChainValue (k : Seeds) (p : Position) (i s : ℕ) :
    Natural fun _ _ H => otsChainValue H k p i s :=
  ⟨fun F H => map_otsChainValue F H k p i s⟩

/-- `derivedSibling` is natural in the monad. -/
theorem natural_derivedSibling (S prf : Node) (p : Position) (h : ℕ) :
    Natural fun _ _ H => derivedSibling H S prf p h :=
  ⟨fun F H => map_derivedSibling F H S prf p h⟩

end Natural

end BonsaiProof.Scheme
