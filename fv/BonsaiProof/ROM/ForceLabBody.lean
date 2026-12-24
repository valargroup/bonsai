import BonsaiProof.ROM.LabelCells

/-!
# Forcing SK.prf in the experiment over cell operations

The experiment over cell operations (`labBody`) with SK.prf `prf` is, up to the key recorded in
the transcript, the experiment with any other SK.prf `prf₀` whose honest queries at points with
a 20-byte key are forced to the key `prf`.

**Statements.**

- `Sim.cellsXmssRoot_eq`, `Sim.cellsStructureOn_eq`, `Sim.cellsSign_eq`: the honest
  computations over one set of cells agree for two hash families and two sets of seeds that
  simulate each other (`Sim`). The seeds may differ in SK.prf, which the computations over
  cells use only as the key of the derived siblings and of the randomizers.
- `simulateQ_force20_cellQ`: forcing the 20-byte keys leaves the cell operations.
- `exists_force20_labBody`: the forced experiment over cell operations.

**Proof.** The congruences unfold the computations over cells as `BonsaiProof/Scheme/CellsSim.lean`
does for one set of seeds, with the two-sided derived siblings and randomizers of `Sim`. Forcing
acts on the hash functions of an honest owner by the point map of the 20-byte keys
(`ownedHashes_map_force`) and leaves the cells, which are queries of `Owner.post` at points of F;
`sim_force20` is the simulation.
-/

open OracleSpec OracleComp ENNReal

namespace BonsaiProof.Scheme.Sim

open BonsaiSpec.Scheme

variable {m : Type → Type} [Monad m] {H H' : Hashes m} {k k' : Seeds} (C : Cells m)

/-! ## The computations over cells with two sets of seeds -/

theorem cellsOtsLeaf_eq (h : Sim H H' k k') (p : Position) :
    Cells.otsLeaf H' C k.S p = Cells.otsLeaf H C k.S p := by
  simp only [Cells.otsLeaf, h.otsPublicKey_eq]

theorem cellsXmssTree_eq (h : Sim H H' k k') (p : Position) :
    Cells.xmssTree H' C k' p = Cells.xmssTree H C k p := by
  simp only [Cells.xmssTree, h.mode, h.S, cellsOtsLeaf_eq C h, h.treeParent_eq,
    h.derivedSibling_eq]

/-- **The roots of the trees over cells agree.** -/
theorem cellsXmssRoot_eq (h : Sim H H' k k') (layer : Fin 3) (tree : UInt32) :
    Cells.xmssRoot H' C k' layer tree = Cells.xmssRoot H C k layer tree := by
  simp only [Cells.xmssRoot, cellsXmssTree_eq C h]

theorem cellsForsTree_eq (h : Sim H H' k k') (p : Position) (t index : ℕ) :
    Cells.forsTree H' C k' p t index = Cells.forsTree H C k p t index := by
  simp only [Cells.forsTree, h.S, h.forsParent_eq]

theorem cellsForsSign_eq (h : Sim H H' k k') (p : Position) (indices : Vector ℕ 18) :
    Cells.forsSign H' C k' p indices = Cells.forsSign H C k p indices := by
  simp only [Cells.forsSign, cellsForsTree_eq C h, h.S, h.forsPublicKey_eq]

theorem cellsOtsSign_eq (h : Sim H H' k k') (p : Position) (V : Node) :
    Cells.otsSign H' C k' p V = Cells.otsSign H C k p V := by
  simp only [Cells.otsSign, h.S, h.otsCounter_eq]

theorem cellsXmssSign_eq (h : Sim H H' k k') (p : Position) (V : Node) :
    Cells.xmssSign H' C k' p V = Cells.xmssSign H C k p V := by
  simp only [Cells.xmssSign, cellsOtsSign_eq C h, cellsXmssTree_eq C h]

theorem cellsSignedNode_eq (h : Sim H H' k k') (p : Position) :
    Cells.signedNode H' C k' p = Cells.signedNode H C k p := by
  unfold Cells.signedNode
  split <;> simp only [cellsForsSign_eq C h, cellsXmssRoot_eq C h]

theorem cellsStructureAt_eq (h : Sim H H' k k') (J : UInt32) :
    Cells.structureAt H' C k' J = Cells.structureAt H C k J := by
  simp only [Cells.structureAt, cellsForsSign_eq C h, cellsXmssTree_eq C h,
    cellsSignedNode_eq C h, h.S, h.otsCounter_eq]

/-- **The honest structures over cells agree.** -/
theorem cellsStructureOn_eq (h : Sim H H' k k') (positions : List UInt32) :
    Cells.structureOn H' C k' positions = Cells.structureOn H C k positions := by
  have hf : Cells.structureAt H' C k' = Cells.structureAt H C k :=
    funext (cellsStructureAt_eq C h)
  simp only [Cells.structureOn, hf]

theorem cellsSignMessageWithContext_eq (h : Sim H H' k k') (root : Node) (M' : Bytes) :
    Cells.signMessageWithContext H' C (keyOf k' root) M' =
      Cells.signMessageWithContext H C (keyOf k root) M' := by
  simp only [Cells.signMessageWithContext, h.findRandomizer_eq]
  simp only [keyOf, cellsForsSign_eq C h, cellsXmssSign_eq C h]

/-- **The signatures over cells agree.** -/
theorem cellsSign_eq (h : Sim H H' k k') (root : Node) (ctx M : Bytes) :
    Cells.sign H' C (keyOf k' root) ctx M = Cells.sign H C (keyOf k root) ctx M := by
  simp only [Cells.sign, Cells.signDetail, cellsSignMessageWithContext_eq C h]

end BonsaiProof.Scheme.Sim

namespace BonsaiProof.ROM

open BonsaiSpec.Scheme BonsaiSpec.Security.Oracle BonsaiSpec.Security.Games BonsaiProof.Scheme
  BonsaiProof.StandardModel
open BonsaiProof.Scheme.Encodings (zeroNode)

/- The list of all positions has `2^32` entries. No proof here evaluates it. -/
attribute [local irreducible] allPositions

variable {mode : Mode} {A : Adversary}

/-! ## Forcing leaves the cell operations -/

/-- Forcing the 20-byte keys leaves a query of `Owner.post` at a point of BLAKE2s. -/
theorem simulateQ_force20_post (prf : Node) (person : Vector UInt8 8) (i : Bytes) :
    simulateQ (forceImpl key20Class prf)
        (liftM (ownedGameSpec.query (.inr (Owner.post, .blake2s person i)))) =
      liftM (ownedGameSpec.query (.inr (Owner.post, .blake2s person i))) := by
  rw [simulateQ_spec_query]
  rfl

/-- **Forcing leaves the cell operations.** -/
theorem simulateQ_force20_cellQ (S prf : Node) (tch : Bool) (r : CellRead) :
    simulateQ (forceImpl key20Class prf) (cellQ S tch r) = cellQ S tch r := by
  have hr : ∀ A, simulateQ (forceImpl key20Class prf) (readQ S A) = readQ S A := fun A => by
    rw [readQ, simulateQ_map, simulateQ_force20_post]
  have ht : ∀ A, simulateQ (forceImpl key20Class prf) (touchQ S A) = touchQ S A := fun A => by
    rw [touchQ, simulateQ_map, simulateQ_force20_post]
  have hu : ∀ p i t, simulateQ (forceImpl key20Class prf) (touchUpTo S p i t) =
      touchUpTo S p i t := by
    intro p i t
    induction t with
    | zero => simp [touchUpTo]
    | succ t ih => simp only [touchUpTo, simulateQ_bind, ih, ht]
  cases r with
  | chain p i t => simp only [cellQ, simulateQ_bind, hu, hr]
  | secret p x => cases tch <;> simp [cellQ, hr, ht]
  | leaf p x => simp only [cellQ, simulateQ_bind, hr, ht]

/-! ## The forced experiment over cell operations -/

/-- **Forcing SK.prf in the experiment over cell operations.** The experiment over cell
operations with SK.prf `prf₀`, with the honest queries at points with a 20-byte key forced to
the key `prf`, is the experiment with SK.prf `prf`, up to the key recorded in the
transcript. -/
theorem exists_force20_labBody (S s prf prf₀ : Node) (Kl : Vector UInt8 40) :
    ∃ f : Transcript → Transcript,
      simulateQ (forceImpl key20Class prf) (labBody mode A Kl S s prf₀) =
        f <$> labBody mode A Kl S s prf := by
  set Φ := forceImpl key20Class prf with hΦ
  have hC : ∀ o tch, cellsOf (Φ ∘ₛ embImpl S o tch) = cellsOf (embImpl S o tch) := by
    intro o tch
    have hr : ∀ r, (Φ ∘ₛ embImpl S o tch) (.inr r) = embImpl S o tch (.inr r) :=
      fun r => simulateQ_force20_cellQ S prf tch r
    simp only [cellsOf, hr]
  have hH : ∀ {o : Owner} tch, o.honest = true →
      hashesOf (Φ ∘ₛ embImpl S o tch) = ownedHashesAt (key20Class.force prf) o :=
    fun _ ho => (hashesOf_compose_emb Φ S _ _).trans (ownedHashes_map_force key20Class prf ho)
  have hsim : ∀ o, Sim (ownedHashes o) (ownedHashesAt (key20Class.force prf) o)
      { mode, S, skSeed := s, skPrf := prf } { mode, S, skSeed := s, skPrf := prf₀ } :=
    fun o => sim_force20 o { mode, S, skSeed := s, skPrf := prf } prf₀
  have hroot : simulateQ Φ (simulateQ (embImpl S .keyGen false)
        (cRoot { mode, S, skSeed := s, skPrf := prf₀ })) =
      simulateQ (embImpl S .keyGen false) (cRoot { mode, S, skSeed := s, skPrf := prf }) := by
    rw [← QueryImpl.simulateQ_compose, simulateQ_cRoot, simulateQ_cRoot, hC, hH _ rfl]
    exact Sim.cellsXmssRoot_eq _ (hsim .keyGen) 2 0
  have hpre : simulateQ Φ (simulateQ (embImpl S .pre true)
        (cPre { mode, S, skSeed := s, skPrf := prf₀ })) =
      simulateQ (embImpl S .pre true) (cPre { mode, S, skSeed := s, skPrf := prf }) := by
    rw [← QueryImpl.simulateQ_compose, simulateQ_cPre, simulateQ_cPre, hC, hH _ rfl]
    exact Sim.cellsStructureOn_eq _ (hsim .pre) allPositions
  have hsign : ∀ root M, simulateQ Φ (simulateQ (embImpl S .sign false)
        (cSign (mkKey mode S s prf₀ root) M)) =
      simulateQ (embImpl S .sign false) (cSign (mkKey mode S s prf root) M) := by
    intro root M
    rw [← QueryImpl.simulateQ_compose, simulateQ_cSign, simulateQ_cSign, hC, hH _ rfl]
    exact Sim.cellsSign_eq _ (hsim .sign) root M.1 M.2
  refine ⟨fun t => { t with sk := { t.sk with skPrf := prf₀ } }, ?_⟩
  have hfix : FixesOthers Φ := fixesOthers_forceImpl key20Class prf
  simp only [labBody, simulateQ_bind, hfix.simulateQ_bodyAfter, simulateQ_map, hsign, hroot, hpre,
    map_bind]
  refine bind_congr fun root => ?_
  exact bodyAfter_map _ _ A Kl S _ (mkKey mode S s prf root) fun sk => { sk with skPrf := prf₀ }

end BonsaiProof.ROM
