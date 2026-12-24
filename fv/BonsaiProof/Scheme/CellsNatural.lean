import BonsaiProof.Scheme.Cells

/-!
# Naturality of the honest computations over cells

The cells of a key are transported along a monad morphism (`Cells.map`), and every honest
computation over cells commutes with monad morphisms: `F (Cells.fn H C …) =
Cells.fn (H.map F) (C.map F) …` (`map_cells_fn`, one simp lemma per computation). The lemmas of
`BonsaiProof/Scheme/Natural.lean` are these statements for the computations of the specification.
-/

namespace BonsaiProof.Scheme

open BonsaiSpec.Scheme

/-- The cells `C` transported along the monad morphism `F`. -/
def Cells.map {m n : Type → Type} [Monad m] [Monad n] (F : m →ᵐ n) (C : Cells m) :
    Cells n where
  chainValue p i t := F (C.chainValue p i t)
  forsSecret p x := F (C.forsSecret p x)
  forsLeaf p x := F (C.forsLeaf p x)

section Naturality

variable {m n : Type → Type} [Monad m] [Monad n] [LawfulMonad m] [LawfulMonad n] (F : m →ᵐ n)
  (H : Hashes m) (C : Cells m)

@[simp] theorem map_cells_otsLeaf (S : Node) (p : Position) :
    F (Cells.otsLeaf H C S p) = Cells.otsLeaf (H.map F) (C.map F) S p := by
  natural [Cells.otsLeaf, Cells.map]

@[simp] theorem map_cells_xmssTree (k : Seeds) (p : Position) :
    F (Cells.xmssTree H C k p) = Cells.xmssTree (H.map F) (C.map F) k p := by
  simp [Cells.xmssTree]

@[simp] theorem map_cells_xmssRoot (k : Seeds) (layer : Fin 3) (tree : UInt32) :
    F (Cells.xmssRoot H C k layer tree) = Cells.xmssRoot (H.map F) (C.map F) k layer tree :=
  (F.mmap_map _ _).trans (congrArg _ (map_cells_xmssTree F H C k _))

@[simp] theorem map_cells_forsTree (k : Seeds) (p : Position) (t index : ℕ) :
    F (Cells.forsTree H C k p t index) = Cells.forsTree (H.map F) (C.map F) k p t index := by
  simp [Cells.forsTree, Cells.map]

@[simp] theorem map_cells_forsSign (k : Seeds) (p : Position) (indices : Vector ℕ 18) :
    F (Cells.forsSign H C k p indices) = Cells.forsSign (H.map F) (C.map F) k p indices := by
  natural [Cells.forsSign, Cells.map]

@[simp] theorem map_cells_otsSign (k : Seeds) (p : Position) (V : Node) :
    F (Cells.otsSign H C k p V) = Cells.otsSign (H.map F) (C.map F) k p V := by
  natural [Cells.otsSign, Cells.map]

@[simp] theorem map_cells_xmssSign (k : Seeds) (p : Position) (V : Node) :
    F (Cells.xmssSign H C k p V) = Cells.xmssSign (H.map F) (C.map F) k p V := by
  natural [Cells.xmssSign]

@[simp] theorem map_cells_signedNode (k : Seeds) (p : Position) :
    F (Cells.signedNode H C k p) = Cells.signedNode (H.map F) (C.map F) k p := by
  natural [Cells.signedNode]

@[simp] theorem map_cells_structureAt (k : Seeds) (J : UInt32) :
    F (Cells.structureAt H C k J) = Cells.structureAt (H.map F) (C.map F) k J := by
  natural [Cells.structureAt]

/-- `Cells.structureOn` commutes with monad morphisms. -/
@[simp] theorem map_cells_structureOn (k : Seeds) (positions : List UInt32) :
    F (Cells.structureOn H C k positions) =
      Cells.structureOn (H.map F) (C.map F) k positions := by
  unfold Cells.structureOn
  rw [map_forM]
  exact congrArg _ (funext fun J => map_cells_structureAt F H C k J)

@[simp] theorem map_cells_signMessageWithContext (sk : SecretKey) (M' : Bytes) :
    F (Cells.signMessageWithContext H C sk M') =
      Cells.signMessageWithContext (H.map F) (C.map F) sk M' := by
  natural [Cells.signMessageWithContext]

@[simp] theorem map_cells_signDetail (sk : SecretKey) (ctx M : Bytes) :
    F (Cells.signDetail H C sk ctx M) = Cells.signDetail (H.map F) (C.map F) sk ctx M := by
  natural [Cells.signDetail]

/-- `Cells.sign` commutes with monad morphisms. -/
@[simp] theorem map_cells_sign (sk : SecretKey) (ctx M : Bytes) :
    F (Cells.sign H C sk ctx M) = Cells.sign (H.map F) (C.map F) sk ctx M := by
  simp [Cells.sign]

end Naturality

end BonsaiProof.Scheme
