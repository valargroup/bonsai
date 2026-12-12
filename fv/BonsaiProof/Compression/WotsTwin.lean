import BonsaiProof.Compression.WotsFinish
import BonsaiProof.Compression.UdTwin

/-!
# The SM-UD adversaries of the hybrids as adversaries with a compression oracle

- `UdSt`: the state that the first stage of `udRed k (wotsRed (redWots …))` hands to the second.
- `udRed_distinguish`: the second stage in the standard model is the run of the adversary of
  `game3` against the signer over the stored answers, followed by `udFin`.
- `logging_map`, `simulateQ_evalAt_verifyLog`: the logged verification over compression queries
  is, under a table, the logged verification of the hash family of the table.
- `udFin_ofTrace`: `udFin` at the family of the trace of the verification is `udFin` at `H`.
- `memoCellsM`, `hkX`, `rootX`, `hashes3X`, `sgnX`: the signer of the second stage with honest
  hash queries; `simulateQ_evalAt_rootX`, `evalS_sgnX`.
- `udDist`, `simulateQ_evalAt_udDist`: **the second stage as a program with a compression
  oracle**. After the adversary it verifies the forgery with the logging family and computes its
  bit from the trace.
-/

open OracleSpec OracleComp ENNReal

namespace BonsaiProof.Compression

open BonsaiSpec BonsaiSpec.Scheme BonsaiSpec.Security BonsaiSpec.Security.Notions
  BonsaiProof.Scheme BonsaiProof.Generic BonsaiProof.Generic.Wots BonsaiProof.StandardModel
  BonsaiProof.StandardModel.Collection BonsaiProof.StandardModel.Wots

/-- The state between the two stages of the SM-UD adversary of a hybrid: the state of `redWots`,
the records of `wotsRed` and the records of `udRed`. -/
abbrev UdSt := (Wots.State × (List Entry × List Tweak)) × (List TwEntry × List Tweak)

theorem bind3_pure {α β γ δ : Type} (X : ProbComp α) (f : α → β) (g : β → γ) (h : γ → δ) :
    ((X >>= fun x => pure (f x)) >>= fun y => pure (g y)) >>= (fun w => pure (h w)) =
      X >>= fun x => pure (h (g (f x))) := by
  simp

/-- **The second stage of the SM-UD adversary of a hybrid**: the run of the adversary of `game3`
against the signer over the stored answers, and the bit `udFin` of its output. -/
theorem udRed_distinguish (H : Hashes Id) (k : ℕ) (mode : Mode) (A : StandardModel.Adversary)
    (l : List (Address × Node)) (st : UdSt) (S : Node) :
    ((wots H).udRed k ((wotsC H).wotsRed (redWots H mode A))).distinguish l st S =
      (fun z : ((Bytes × Bytes) × QueryLog signSpec) × prfSpec.QueryCache =>
        udFin H (verifyMsg H (PublicKey.encode ⟨S, rootOf H mode S st.1.1⟩) z.1.1.1 z.1.1.2).run
          S (rootOf H mode S st.1.1) st.1.2.1 st.2.1 st.2.2 z.1.1.1 z.1.1.2) <$>
      (forgeRun unifS H (sgn H mode S st.1.1)
        (keyOf (seeds0 mode S) (rootOf H mode S st.1.1)).publicKey.encode A).run ∅ := by
  have h1 := wotsRed_forge H (redWots H mode A) st.2.1 st.1 S
  have h2 : ((wots H).udRed k ((wotsC H).wotsRed (redWots H mode A))).distinguish l st S =
      ((wotsC H).wotsRed (redWots H mode A)).forge st.2.1 st.1 S >>= fun out =>
        pure ((wots H).Wins S st.2.1 out && (wots H).GameValid st.2.1 st.2.2) := rfl
  rw [h2, h1]
  have h3 : (redWots H mode A).forge st.1.2.1 st.1.1 S =
      (forgeRun unifS H (sgn H mode S st.1.1)
        (keyOf (seeds0 mode S) (rootOf H mode S st.1.1)).publicKey.encode A).run ∅ >>= fun z =>
        pure (extract H S (rootOf H mode S st.1.1) st.1.2.1 z.1.1.1 z.1.1.2) := by
    simp only [redWots, Wots.forge, map_eq_bind_pure_comp, Function.comp_def]
    rfl
  rw [h3, map_eq_bind_pure_comp]
  exact bind3_pure _ _ _ _

/-! ## The trace of the verification under a table -/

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

/-- **The bit of the SM-UD adversary from the trace of the verification.** With the bit and the
trace of the logged verification of the forgery, `udFin` at the family of the trace is `udFin`
at `H`. -/
theorem udFin_ofTrace (H : Hashes Id) (S root : Node) (signedC : List Entry)
    (signedTw : List TwEntry) (collTw : List Tweak) (M sig : Bytes) :
    udFin (ofTrace ((verifyMsg H.logging (PublicKey.encode ⟨S, root⟩) M sig).run #[]).run.2)
        ((verifyMsg H.logging (PublicKey.encode ⟨S, root⟩) M sig).run #[]).run.1 S root signedC
        signedTw collTw M sig =
      udFin H (verifyMsg H (PublicKey.encode ⟨S, root⟩) M sig).run S root signedC signedTw collTw
        M sig := by
  have hv : ((verifyMsg H.logging (PublicKey.encode ⟨S, root⟩) M sig).run #[]).run.1 =
      (verifyMsg H (PublicKey.encode ⟨S, root⟩) M sig).run :=
    Natural.logging_run_fst (g := fun _ _ H => verifyMsg H (PublicKey.encode ⟨S, root⟩) M sig)
      ⟨fun F H => map_verifyMsg F H _ M sig⟩ H #[]
  rw [hv]
  refine udFin_congr signedC signedTw H _ _ S root collTw M sig fun hacc => ?_
  obtain ⟨pk', σ, hpk, hσ, hver⟩ := verifyMsg_run_true H _ _ _ hacc
  rw [SpecLemmas.PublicKey.decode_encode] at hpk
  obtain rfl := Option.some.inj hpk
  refine ⟨σ, hσ, ?_⟩
  have htr : ((verifyMsg H.logging (PublicKey.encode ⟨S, root⟩) M sig).run #[]).run.2 =
      trace (verifySignature H.logging ⟨S, root⟩ M σ) := by
    unfold verifyMsg trace
    rw [SpecLemmas.PublicKey.decode_encode, hσ]
  rw [htr]
  exact agreeOn_ofTrace H ⟨S, root⟩ M σ hver

/-! ## The signer over the stored answers, with honest hash queries -/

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

/-! ## The second stage with a compression oracle -/

/-- **The second stage of the SM-UD adversary of a hybrid, as a program with a compression
oracle.** The signer hashes by honest hash queries. The forgery is verified with the logging
family over compression queries, and the bit is `udFin` at the family of the trace: the second
stage evaluates no hash function after the verification. -/
noncomputable def udDist (mode : Mode) (A : Security.Compression.Adversary)
    (_l : List (Address × Node)) (st : UdSt) (S : Node) : OracleComp xSpec Bool := do
  let root ← rootX mode S st.1.1
  let z ← (forgeRunC ⟨fun t => liftM (unifX t)⟩ ⟨fun x => liftM (compX x)⟩
    (sgnX mode S st.1.1 root) (keyOf (seeds0 mode S) root).publicKey.encode A).run ∅
  let vt ← (verifyMsg hashesC.logging (PublicKey.encode ⟨S, root⟩) z.1.1.1 z.1.1.2).run #[]
  pure (udFin (ofTrace vt.2) vt.1 S root st.1.2.1 st.2.1 st.2.2 z.1.1.1 z.1.1.2)

/-- **Under a table, `udDist` is the second stage of the SM-UD adversary of T6-B.** -/
theorem simulateQ_evalAt_udDist (g : Table) (k : ℕ) (mode : Mode)
    (A : Security.Compression.Adversary) (l : List (Address × Node)) (st : UdSt) (S : Node) :
    simulateQ (evalAt g) (udDist mode A l st S) =
      ((wots (hashesAt g)).udRed k (wotsAdv mode A g)).distinguish l st S := by
  refine Eq.trans ?_ (udRed_distinguish (hashesAt g) k mode (stdAdv g A) l st S).symm
  have hrun : simulateQ (evalAt g) ((forgeRunC ⟨fun t => liftM (unifX t)⟩
      ⟨fun x => liftM (compX x)⟩ (sgnX mode S st.1.1 (rootOf (hashesAt g) mode S st.1.1))
      (keyOf (seeds0 mode S) (rootOf (hashesAt g) mode S st.1.1)).publicKey.encode A).run ∅) =
      (forgeRun unifS (hashesAt g) (sgn (hashesAt g) mode S st.1.1)
        (keyOf (seeds0 mode S) (rootOf (hashesAt g) mode S st.1.1)).publicKey.encode
        (stdAdv g A)).run ∅ := by
    have h := map_forgeRunC (evalS g prfSpec.QueryCache) ⟨fun t => liftM (unifX t)⟩
      ⟨fun x => liftM (compX x)⟩ (sgnX mode S st.1.1 (rootOf (hashesAt g) mode S st.1.1))
      (keyOf (seeds0 mode S) (rootOf (hashesAt g) mode S st.1.1)).publicKey.encode A
    change _ = forgeRunC ⟨fun t => evalS g prfSpec.QueryCache (liftM (unifX t))⟩
      ⟨fun x => evalS g prfSpec.QueryCache (liftM (compX x))⟩ _ _ A at h
    rw [evalS_unif, evalS_comp, funext (evalS_sgnX g mode S st.1.1), ← forgeRun_stdAdv] at h
    exact congrArg (fun x : StateT prfSpec.QueryCache ProbComp _ => x.run ∅) h
  simp only [udDist, simulateQ_bind, simulateQ_evalAt_rootX, pure_bind, simulateQ_pure,
    simulateQ_evalAt_verifyLog, hrun, map_eq_bind_pure_comp, Function.comp_def]
  refine bind_congr fun z => congrArg pure ?_
  exact udFin_ofTrace (hashesAt g) S _ _ _ _ _ _

/- The program is not unfolded outside its lemmas: unfolding it evaluates the sampler of a table
of all addresses. -/
attribute [irreducible] udDist

end BonsaiProof.Compression
