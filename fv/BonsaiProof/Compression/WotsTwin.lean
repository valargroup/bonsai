import BonsaiProof.Compression.ChainShape
import BonsaiProof.Compression.ForgedCongr
import BonsaiProof.StandardModel.WotsForgeBound
import BonsaiProof.Generic.WotsHybrids

/-!
# The signer of the second stage of `redWots` with a compression oracle

The second stage of `redWots` signs from the stored answers of its first stage. As a program
over the oracles of the proof it signs with honest hash queries and reads the chain values from
a memo; under a table it is the signer of the hash family of the table. The twins of `game3`
with walks for the chains (`BonsaiProof/Compression/WalkTwin.lean`) and with the digit hash
planted (`BonsaiProof/Compression/DigitCollTwin.lean`) use it.

- `logging_map`, `simulateQ_evalAt_verifyLog`: the logged verification over compression queries
  is, under a table, the logged verification of the hash family of the table.
- `memoCellsM`, `hkX`, `rootX`, `hashes3X`, `sgnX`: the signer of the second stage with honest
  hash queries; `simulateQ_evalAt_rootX`, `evalS_sgnX`.
- `signedNode_congr_sib`, `hq_roleSim`, `hq_sibling`, `hash₀`, `allQ_ofFnM`: the first stage of
  `redWots` does not depend on the hash family off the roles that it reads.
-/

open OracleSpec OracleComp ENNReal

namespace BonsaiProof.Compression

open BonsaiSpec BonsaiSpec.Scheme BonsaiSpec.Security BonsaiSpec.Security.Notions
  BonsaiProof.Scheme BonsaiProof.Generic BonsaiProof.Generic.Wots BonsaiProof.StandardModel
  BonsaiProof.StandardModel.Collection BonsaiProof.StandardModel.Wots

section Logging

variable {m n : Type → Type} [Monad m] [Monad n] [LawfulMonad m] [LawfulMonad n]

/-- One evaluation of a logging family from a log. -/
theorem logging_run (Hm : Hashes m) (p : Point) (s : Array Scheme.Query) :
    (Hm.logging.query p).run s = Hm.query p >>= fun out => pure (out, s.push ⟨p, out⟩) := by
  simp [Hashes.logging]

/-- A monad morphism acts on the logging family through the hash family. -/
theorem logging_map (F : m →ᵐ n) (Hm : Hashes m) :
    Hm.logging.map (StateT.mapHom F) = (Hm.map F).logging := by
  refine congrArg Hashes.mk (funext fun p => ?_)
  apply StateT.ext
  intro s
  change F ((Hm.logging.query p).run s) = ((Hm.map F).logging.query p).run s
  rw [logging_run, logging_run]
  simp [Hashes.map]

end Logging

/-- The logged verification of the composed hash family under a table is the logged verification
of the hash family of the table. -/
theorem simulateQ_evalAt_verifyLog (g : Table) (pk M sig : Bytes) :
    simulateQ (evalAt g) ((verifyMsg hashesC.logging pk M sig).run #[]) =
      pure ((verifyMsg (hashesAt g).logging pk M sig).run #[]).run := by
  have h1 : StateT.mapHom (simulateQ' (evalAt g)) (verifyMsg hashesC.logging pk M sig) =
      verifyMsg (lifted (hashesAt g) : Hashes ProbComp).logging pk M sig := by
    rw [map_verifyMsg, logging_map, map_hashesC]
  have h2 : StateT.mapHom (MonadHom.pure ProbComp) (verifyMsg (hashesAt g).logging pk M sig) =
      verifyMsg (lifted (hashesAt g) : Hashes ProbComp).logging pk M sig := by
    rw [map_verifyMsg, logging_map]
    rfl
  have h3 := congrArg (fun x : StateT (Array Scheme.Query) ProbComp Bool => x.run #[]) (h1.trans h2.symm)
  exact h3

section Cells

variable {m n : Type → Type} [Monad m] [Monad n] [LawfulMonad m] [LawfulMonad n]

/-- The cells of the second stage of `redWots` for a hash family in a monad. -/
def memoCellsM (Hm : Hashes m) (S : Node) (sec : Address → Node) (memo : Memo) : Cells m where
  chainValue p i t :=
    pure (match memo p with
      | some (some (_, σ, e)) =>
        if t = chainSteps then e[i]?.getD zeroNode else σ[i]?.getD zeroNode
      | _ => zeroNode)
  forsSecret p x := pure (sec (p.forsSecret x))
  forsLeaf p x := Hm.F S (p.forsNode 0 x) (sec (p.forsSecret x))

omit [LawfulMonad m] [LawfulMonad n] in
theorem memoCellsM_map (F : m →ᵐ n) (Hm : Hashes m) (S : Node) (sec : Address → Node)
    (memo : Memo) : (memoCellsM Hm S sec memo).map F = memoCellsM (Hm.map F) S sec memo := by
  unfold Cells.map memoCellsM
  congr 1
  · funext p i t
    exact F.toFun_pure' _
  · funext p x
    exact F.toFun_pure' _

theorem memoCellsM_lifted (H : Hashes Id) (S : Node) (sec : Address → Node) (memo : Memo) :
    memoCellsM (lifted H : Hashes m) S sec memo =
      (memoCells H S sec memo).map (MonadHom.pure m) := rfl

end Cells

/-- The deterministic signer's hash family with the honest hashes as queries. -/
noncomputable def hkX (S : Node) (sec : Address → Node) (sib : Address → Vector UInt8 64) :
    Hashes (OracleComp xSpec) :=
  routedM hashesX S (fun A => pure (sec A)) fun key => k20With S sib (key20M hashesX key)

theorem hkX_map (g : Table) (S : Node) (sec : Address → Node)
    (sib : Address → Vector UInt8 64) :
    (hkX S sec sib).map (simulateQ' (evalAt g)) = lifted (hk (hashesAt g) S sec sib) := by
  rw [hkX, routedM_map, map_hashesX, routedM_lifted, lifted, hk, routed_map]
  refine congrArg₂ (routed (hashesAt g) S) (funext fun A => ?_)
    (funext fun key => funext fun input => ?_)
  · simp
  · unfold k20With
    cases sibCall S input with
    | some A => simp
    | none =>
      have h := key20M_map (simulateQ' (evalAt g)) hashesX key input
      rw [map_hashesX] at h
      exact h

/-- The root of the top tree that the second stage computes, with honest hash queries. -/
noncomputable def rootX (mode : Mode) (S : Node) (st : Wots.State) : OracleComp xSpec Node :=
  Cells.xmssRoot (hkX S st.1 st.2.1) (memoCellsM hashesX S st.1 st.2.2) (seeds0 mode S) 2 0

theorem simulateQ_evalAt_rootX (g : Table) (mode : Mode) (S : Node) (st : Wots.State) :
    simulateQ (evalAt g) (rootX mode S st) = pure (rootOf (hashesAt g) mode S st) := by
  rw [rootX, ← simulateQ'_apply, map_cells_xmssRoot, hkX_map, memoCellsM_map, map_hashesX,
    memoCellsM_lifted, lifted, ← map_cells_xmssRoot]
  rfl

/-- The signer's hash family of `game3` with the honest hashes as queries. -/
noncomputable def hashes3X (S : Node) (sec : Address → Node) (sib : Address → Vector UInt8 64) :
    Hashes (StateT prfSpec.QueryCache (OracleComp xSpec)) :=
  routedM (hashesX.map (MonadHom.ofLift (OracleComp xSpec)
    (StateT prfSpec.QueryCache (OracleComp xSpec)))) S (fun A => pure (sec A))
    fun _ => k20With S sib fun t => lazyPrf t

theorem hashes3X_map (g : Table) (S : Node) (sec : Address → Node)
    (sib : Address → Vector UInt8 64) :
    (hashes3X S sec sib).map (evalS g prfSpec.QueryCache) = hashes3 (hashesAt g) S sec sib := by
  rw [hashes3X, routedM_map, evalS_hashes g (map_hashesX g), routedM_lifted, hashes3]
  refine congrArg₂ (routed (hashesAt g) S) (funext fun A => ?_)
    (funext fun key => funext fun input => ?_)
  · simp
  · unfold k20With
    cases sibCall S input with
    | some A => simp
    | none => exact evalS_lazyPrf g input

/-- The signing oracle of the second stage of `redWots`, with honest hash queries. -/
noncomputable def sgnX (mode : Mode) (S : Node) (st : Wots.State) (root : Node) (M : Bytes) :
    StateT prfSpec.QueryCache (OracleComp xSpec) (Option Bytes) :=
  (·.map Signature.encode) <$> Cells.signMsg (hashes3X S st.1 st.2.1)
    ((memoCellsM hashesX S st.1 st.2.2).map (MonadHom.ofLift (OracleComp xSpec)
      (StateT prfSpec.QueryCache (OracleComp xSpec)))) (keyOf (seeds0 mode S) root) M

theorem evalS_sgnX (g : Table) (mode : Mode) (S : Node) (st : Wots.State) (M : Bytes) :
    evalS g prfSpec.QueryCache (sgnX mode S st (rootOf (hashesAt g) mode S st) M) =
      sgn (hashesAt g) mode S st M := by
  have hc : ((memoCellsM hashesX S st.1 st.2.2).map (MonadHom.ofLift (OracleComp xSpec)
      (StateT prfSpec.QueryCache (OracleComp xSpec)))).map (evalS g prfSpec.QueryCache) =
      (memoCells (hashesAt g) S st.1 st.2.2).map (MonadHom.pure _) := by
    unfold Cells.map memoCellsM memoCells
    congr 1
    funext p x
    refine (evalS_liftM g _).trans ?_
    have h := simulateQ_evalAt_hashesX g (Call.F S (p.forsNode 0 x) (st.1 (p.forsSecret x))).point
    change simulateQ (evalAt g) (hashesX.F S (p.forsNode 0 x) (st.1 (p.forsSecret x))) = _ at h
    rw [h]
    rfl
  have e : evalS g prfSpec.QueryCache (sgnX mode S st (rootOf (hashesAt g) mode S st) M) =
      (·.map Signature.encode) <$> ((·.map (·.signature)) <$>
        evalS g prfSpec.QueryCache (Cells.signMessageWithContext (hashes3X S st.1 st.2.1)
          ((memoCellsM hashesX S st.1 st.2.2).map (MonadHom.ofLift (OracleComp xSpec)
            (StateT prfSpec.QueryCache (OracleComp xSpec))))
          (keyOf (seeds0 mode S) (rootOf (hashesAt g) mode S st)) M)) := by
    simp only [sgnX, Cells.signMsg, bind_pure_comp, MonadHom.mmap_map]
  rw [e, map_cells_signMessageWithContext, hashes3X_map, hc]
  simp only [sgn, Cells.signMsg, bind_pure_comp]

end BonsaiProof.Compression

namespace BonsaiProof.Compression

open BonsaiSpec BonsaiSpec.Scheme BonsaiSpec.Security BonsaiSpec.Security.Notions
  BonsaiProof.Scheme BonsaiProof.Generic BonsaiProof.Generic.Wots BonsaiProof.StandardModel
  BonsaiProof.StandardModel.Collection BonsaiProof.StandardModel.Wots

/-! ## The first stage does not depend on the hash family -/

/-- The node that a one-time key signs, over cells, for two hash families that agree on the
public roles and on the derived siblings. -/
theorem signedNode_congr_sib {m : Type → Type} [Monad m] {H H' : Hashes m} {C : Cells m}
    {k : Seeds} (hR : RoleSim H H' k.S)
    (hs : ∀ A : Address, H'.sibling k.skPrf k.S A = H.sibling k.skPrf k.S A) (p : Position) :
    Cells.signedNode H' C k p = Cells.signedNode H C k p := by
  have hds : ∀ p, derivedSibling H' k.S k.skPrf p = derivedSibling H k.S k.skPrf p := fun p => by
    funext j
    simp only [derivedSibling, hs]
  simp only [Cells.signedNode, Cells.forsSign, Cells.forsTree, Cells.xmssRoot, Cells.xmssTree,
    Cells.otsLeaf, hR.otsPublicKey_eq, hR.treeParent_eq, hR.forsParent_eq, hR.forsPublicKey_eq,
    hds]

/-- The hash family of the first stage agrees with itself over another hash family on the
public roles and the derived siblings. -/
theorem hq_roleSim (H H' : Hashes Id) (sib : Address → Vector UInt8 64) (S : Node) :
    RoleSim (hq H sib) (hq H' sib) S :=
  ⟨fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ => rfl⟩

theorem hq_sibling (H : Hashes Id) (sib : Address → Vector UInt8 64) (prf S : Node)
    (A : Address) : (hq H sib).sibling prf S A = pure (first20 (sib A)) := by
  change first20 <$> pure (Plant.localK20 H sib prf siblingPersonalization
    (S.toArray ++ A.encode)) = _
  rw [Plant.localK20_sibling]
  rfl

attribute [local irreducible] Wots.choose

/-! ## The first stage as a first stage with the oracles of the proof -/

/-- A hash family and an adversary of T6 that the first stage does not read. -/
noncomputable def hash₀ : Hashes Id := ofTrace #[]

section AllQ

variable {ι ι' : Type} {spec : OracleSpec ι} {spec' : OracleSpec ι'}

/-- A vector of computations that ask only queries with `P`. -/
theorem allQ_ofFnM {α : Type} (P : ι → Prop) :
    ∀ {n : ℕ} (f : Fin n → OracleComp spec α), (∀ i, AllQueriesSatisfy (f i) P) →
      AllQueriesSatisfy (Vector.ofFnM f) P
  | 0, f, _ => by
    rw [Vector.ofFnM_zero]
    exact allQueriesSatisfy_pure _ _
  | n + 1, f, h => by
    rw [Vector.ofFnM_succ]
    exact allQueriesSatisfy_bind (allQ_ofFnM P (fun i => f i.castSucc) fun i => h _)
      fun v => allQueriesSatisfy_bind (h (Fin.last n)) fun a => allQueriesSatisfy_pure _ _

end AllQ

end BonsaiProof.Compression
