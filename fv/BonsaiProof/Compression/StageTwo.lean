import BonsaiProof.Compression.HopUdWeight

/-!
# The recorded second stage under a table

Every second stage of a reduction of T6-B computes a root, runs the adversary against a signer
and verifies its output. With a compression oracle the root and the signer hash by honest hash
queries, and the program records the compression queries of the adversary and of the
verification. Under a table the recorded run depends on the root and on the signer only through
their values under the table: two second stages whose roots and signers agree under a table
record the same compression queries.

- `recAt`, `run_recAt`, `recAt_of_noDir`, `mapHom_recAt_of_noDir`: the handler of a table with
  the record, and a program without compression queries under it.
- `stage2`, `recStage`, `recAt_stage2`: the second stage, and its recorded run under a table
  from the root and the signer under the table.
- `udDist_eq_stage2`: the second stage of the SM-UD adversaries is a second stage.
-/

open OracleSpec OracleComp ENNReal

namespace BonsaiProof.Compression

open BonsaiSpec BonsaiSpec.Scheme BonsaiSpec.Security BonsaiSpec.Security.Notions
  BonsaiProof.Scheme BonsaiProof.Generic BonsaiProof.Generic.Wots BonsaiProof.StandardModel
  BonsaiProof.StandardModel.Collection BonsaiProof.StandardModel.Wots BonsaiProof.ROM

/-- The recorded compression queries. -/
abbrev RecL := List Security.Compression.Query

/-- The handler of a table after the record of the compression queries. -/
def recAt (g : Table) : OracleComp xSpec →ᵐ StateT RecL ProbComp :=
  (evalS g RecL).comp (simulateQ' recImpl)

theorem run_recAt (g : Table) {α : Type} (Y : OracleComp xSpec α) :
    (recAt g Y).run [] = simulateQ (evalAt g) (recd Y) := rfl

/-- **A program without compression queries records nothing.** -/
theorem recAt_of_noDir (g : Table) {α : Type} {y : OracleComp xSpec α}
    (h : IsQueryBoundP y (isDirect · = true) 0) :
    recAt g y = (liftM (simulateQ (evalAt g) y) : StateT RecL ProbComp α) := by
  induction y using OracleComp.inductionOn with
  | pure a => simp
  | query_bind t k ih =>
    rw [isQueryBoundP_query_bind_iff] at h
    have ht : ¬ isDirect t = true := fun e => absurd (h.1.resolve_left (not_not.2 e)) (lt_irrefl 0)
    have hk : ∀ u, IsQueryBoundP (k u) (isDirect · = true) 0 := fun u => by
      have := h.2 u
      rwa [ite_eq_right_of_eq_false _ _ (eq_false ht)] at this
    have e1 : recAt g (liftM (xSpec.query t)) =
        (liftM (simulateQ (evalAt g) (liftM (xSpec.query t))) : StateT RecL ProbComp _) := by
      have e : simulateQ recImpl (liftM (xSpec.query t)) =
          (liftM (liftM (xSpec.query t) : OracleComp xSpec _) :
            StateT RecL (OracleComp xSpec) _) := by
        rw [simulateQ_spec_query]
        apply StateT.ext
        intro L
        rw [run_recImpl]
        have hs : recStep t L = L := by
          rcases t with n | p | x
          · rfl
          · rfl
          · exact absurd rfl ht
        simp [hs]
      change evalS g RecL (simulateQ recImpl (liftM (xSpec.query t))) = _
      rw [e, evalS_liftM]
    rw [MonadHom.mmap_bind, e1, simulateQ_bind, liftM_bind]
    exact bind_congr fun u => ih u (hk u)

/-- A program without compression queries under a state records nothing. -/
theorem mapHom_recAt_of_noDir (g : Table) {σ α : Type} {y : StateT σ (OracleComp xSpec) α}
    (h : ∀ s, IsQueryBoundP (y.run s) (isDirect · = true) 0) :
    StateT.mapHom (recAt g) y =
      StateT.mapHom (MonadHom.ofLift ProbComp (StateT RecL ProbComp)) (evalS g σ y) := by
  apply StateT.ext
  intro s
  change recAt g (y.run s) = (liftM (simulateQ (evalAt g) (y.run s)) : StateT RecL ProbComp _)
  exact recAt_of_noDir g (h s)

/-! ## The second stage -/

/-- The data of a second stage: the root, the run of the adversary, and the bit and the trace of
the verification of its output. -/
abbrev Stage2Out :=
  Node × (((Bytes × Bytes) × QueryLog signSpec) × prfSpec.QueryCache) ×
    (Bool × Array Scheme.Query)

/-- **A second stage with a compression oracle**: the root, the run of the adversary against the
signer, and the logged verification of its output over compression queries. -/
noncomputable def stage2 (rootP : OracleComp xSpec Node)
    (sgnP : Node → Bytes → StateT prfSpec.QueryCache (OracleComp xSpec) (Option Bytes))
    (mode : Mode) (A : Security.Compression.Adversary) (S : Node) :
    OracleComp xSpec Stage2Out := do
  let root ← rootP
  let z ← (forgeRunC ⟨fun t => liftM (unifX t)⟩ ⟨fun x => liftM (compX x)⟩ (sgnP root)
    (keyOf (seeds0 mode S) root).publicKey.encode A).run ∅
  let vt ← (verifyMsg hashesC.logging (PublicKey.encode ⟨S, root⟩) z.1.1.1 z.1.1.2).run #[]
  pure (root, z, vt)

/-- **A second stage makes at most as many compression queries as the adversary costs**, if its
root and its signer make none. -/
theorem isQueryBoundP_stage2 {rootP : OracleComp xSpec Node}
    {sgnP : Node → Bytes → StateT prfSpec.QueryCache (OracleComp xSpec) (Option Bytes)}
    (hroot : IsQueryBoundP rootP (isDirect · = true) 0)
    (hsgn : ∀ root M s, IsQueryBoundP ((sgnP root M).run s) (isDirect · = true) 0)
    {A : Security.Compression.Adversary} {q qs : ℕ} (hA : A.QueryBound q qs) (mode : Mode)
    (S : Node) : IsQueryBoundP (stage2 rootP sgnP mode A S) (isDirect · = true) q := by
  rw [← direct_iff]
  unfold stage2
  refine direct.zero_bind hroot fun root => ?_
  let b := direct.stateT prfSpec.QueryCache
  have hC : (@Hashes.compression (StateT prfSpec.QueryCache (OracleComp xSpec)) _
      ⟨fun x => (liftM (compX x) : StateT prfSpec.QueryCache (OracleComp xSpec) _)⟩) =
      hashesC.map (MonadHom.ofLift (OracleComp xSpec)
        (StateT prfSpec.QueryCache (OracleComp xSpec))) :=
    (compression_map _ ⟨fun x => compX x⟩ _ fun _ => rfl).symm
  have h := b.forgeVerify ⟨fun t => liftM (unifX t)⟩ ⟨fun x => liftM (compX x)⟩
    (sgnP root) (fun t => direct.stateT_liftM (direct_unifX t))
    (fun x => direct.stateT_liftM (direct_compX x)) (fun M => hsgn root M)
    (hA.comp (keyOf (seeds0 mode S) root).publicKey.encode)
    (fun z v => (z, v)) ∅
  rw [hC] at h
  simp only [← map_verifyMsg, StateT.run_bind, StateT.run_map] at h
  rw [direct_iff] at h ⊢
  rw [← isQueryBoundP_map_iff _ (fun _ => ()) _, map_bind] at h ⊢
  refine IsQueryBoundP.bind_mono_right h fun z _ k hk => ?_
  rw [isQueryBoundP_map_iff] at hk ⊢
  rw [isQueryBoundP_map_iff] at hk
  change IsQueryBoundP ((liftM (verifyMsg hashesC (keyOf (seeds0 mode S) root).publicKey.encode
    z.1.1.1 z.1.1.2) : StateT prfSpec.QueryCache (OracleComp xSpec) Bool).run z.2) _ k at hk
  rw [StateT.run_liftM, bind_pure_comp, isQueryBoundP_map_iff, ← Natural.fst_run_logging
    (g := fun _ _ H => verifyMsg H (keyOf (seeds0 mode S) root).publicKey.encode z.1.1.1 z.1.1.2)
    ⟨fun F H => map_verifyMsg F H _ _ _⟩ hashesC #[], isQueryBoundP_map_iff] at hk
  rw [bind_pure_comp, isQueryBoundP_map_iff]
  exact hk

/-- The recorded second stage under a table after the root, from the signer under the table. -/
noncomputable def recBody (g : Table) (root : Node)
    (sg : Bytes → StateT prfSpec.QueryCache ProbComp (Option Bytes))
    (mode : Mode) (A : Security.Compression.Adversary) (S : Node) :
    StateT RecL ProbComp Stage2Out := do
  let z ← (forgeRunC
    ⟨fun t => StateT.mapHom (recAt g) (liftM (unifX t) :
      StateT prfSpec.QueryCache (OracleComp xSpec) _)⟩
    ⟨fun x => StateT.mapHom (recAt g) (liftM (compX x) :
      StateT prfSpec.QueryCache (OracleComp xSpec) _)⟩
    (fun M => StateT.mapHom (MonadHom.ofLift ProbComp (StateT RecL ProbComp)) (sg M))
    (keyOf (seeds0 mode S) root).publicKey.encode A).run ∅
  let vt ← recAt g
    ((verifyMsg hashesC.logging (PublicKey.encode ⟨S, root⟩) z.1.1.1 z.1.1.2).run #[])
  pure (root, z, vt)

/-- **The recorded second stage under a table**, from the root and the signer under the
table. -/
noncomputable def recStage (g : Table) (rootV : ProbComp Node)
    (sg : Node → Bytes → StateT prfSpec.QueryCache ProbComp (Option Bytes))
    (mode : Mode) (A : Security.Compression.Adversary) (S : Node) :
    StateT RecL ProbComp Stage2Out := do
  let root ← (liftM rootV : StateT RecL ProbComp Node)
  recBody g root (sg root) mode A S

theorem recStage_pure (g : Table) (r : Node)
    (sg : Node → Bytes → StateT prfSpec.QueryCache ProbComp (Option Bytes))
    (mode : Mode) (A : Security.Compression.Adversary) (S : Node) :
    recStage g (pure r) sg mode A S = recBody g r (sg r) mode A S := by
  simp [recStage]

/-- **The recorded run of a second stage under a table** depends on the root and the signer
through their values under the table. -/
theorem recAt_stage2 (g : Table) {rootP : OracleComp xSpec Node}
    {sgnP : Node → Bytes → StateT prfSpec.QueryCache (OracleComp xSpec) (Option Bytes)}
    (hroot : IsQueryBoundP rootP (isDirect · = true) 0)
    (hsgn : ∀ root M s, IsQueryBoundP ((sgnP root M).run s) (isDirect · = true) 0)
    (mode : Mode) (A : Security.Compression.Adversary) (S : Node) :
    recAt g (stage2 rootP sgnP mode A S) =
      recStage g (simulateQ (evalAt g) rootP) (fun root M => evalS g _ (sgnP root M)) mode A S := by
  unfold stage2 recStage recBody
  rw [MonadHom.mmap_bind, recAt_of_noDir g hroot]
  refine bind_congr fun root => ?_
  rw [MonadHom.mmap_bind]
  have hs : (fun M => StateT.mapHom (recAt g) (sgnP root M)) =
      fun M => StateT.mapHom (MonadHom.ofLift ProbComp (StateT RecL ProbComp))
        (evalS g _ (sgnP root M)) :=
    funext fun M => mapHom_recAt_of_noDir g (hsgn root M)
  have e : recAt g ((forgeRunC ⟨fun t => liftM (unifX t)⟩ ⟨fun x => liftM (compX x)⟩ (sgnP root)
      (keyOf (seeds0 mode S) root).publicKey.encode A).run ∅) =
      (forgeRunC
        ⟨fun t => StateT.mapHom (recAt g) (liftM (unifX t) :
          StateT prfSpec.QueryCache (OracleComp xSpec) _)⟩
        ⟨fun x => StateT.mapHom (recAt g) (liftM (compX x) :
          StateT prfSpec.QueryCache (OracleComp xSpec) _)⟩
        (fun M => StateT.mapHom (MonadHom.ofLift ProbComp (StateT RecL ProbComp))
          (evalS g _ (sgnP root M)))
        (keyOf (seeds0 mode S) root).publicKey.encode A).run ∅ := by
    change (StateT.mapHom (recAt g) (forgeRunC ⟨fun t => liftM (unifX t)⟩
      ⟨fun x => liftM (compX x)⟩ (sgnP root)
      (keyOf (seeds0 mode S) root).publicKey.encode A)).run ∅ = _
    rw [map_forgeRunC, hs]
  rw [e]
  refine bind_congr fun z => ?_
  rw [MonadHom.mmap_bind]
  refine bind_congr fun vt => ?_
  exact MonadHom.mmap_pure _ _

/-- The recorded run of a second stage under a table whose root is a value under the table. -/
theorem simulateQ_evalAt_recd_stage2 (g : Table) {rootP : OracleComp xSpec Node}
    {sgnP : Node → Bytes → StateT prfSpec.QueryCache (OracleComp xSpec) (Option Bytes)}
    (hroot : IsQueryBoundP rootP (isDirect · = true) 0)
    (hsgn : ∀ root M s, IsQueryBoundP ((sgnP root M).run s) (isDirect · = true) 0)
    (mode : Mode) (A : Security.Compression.Adversary) (S : Node) {r : Node}
    (hr : simulateQ (evalAt g) rootP = pure r)
    {sg : Bytes → StateT prfSpec.QueryCache ProbComp (Option Bytes)}
    (hsg : ∀ M, evalS g _ (sgnP r M) = sg M) :
    simulateQ (evalAt g) (recd (stage2 rootP sgnP mode A S)) = (recBody g r sg mode A S).run [] := by
  rw [← run_recAt, recAt_stage2 g hroot hsgn, hr, recStage_pure]
  exact congrArg (fun f => (recBody g r f mode A S).run []) (funext hsg)

/-- A function of a recorded program. -/
theorem recd_map {α β : Type} (f : α → β) (Y : OracleComp xSpec α) :
    recd (f <$> Y) = Prod.map f id <$> recd Y := by
  simp [recd, simulateQ_map]
  rfl

/-! ## The second stage of the SM-UD adversaries -/

/-- **The second stage of the SM-UD adversary of a hybrid is a second stage** with the root and
the signer over the stored answers, and the bit `udFin`. -/
theorem udDist_eq_stage2 (mode : Mode) (A : Security.Compression.Adversary)
    (l : List (Address × Node)) (st : UdSt) (S : Node) :
    udDist mode A l st S =
      (fun y : Stage2Out => udFin (ofTrace y.2.2.2) y.2.2.1 S y.1 st.1.2.1 st.2.1 st.2.2
        y.2.1.1.1.1 y.2.1.1.1.2) <$>
        stage2 (rootX mode S st.1.1) (sgnX mode S st.1.1) mode A S := by
  unfold udDist stage2
  simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def]

/-- **The recorded compression queries of the second stage of the SM-UD adversary under a
table**, from the root and the signer of the stored answers at the hash family of the table. -/
theorem recd_udDist_snd (g : Table) (mode : Mode) (A : Security.Compression.Adversary)
    (l : List (Address × Node)) (st : UdSt) (S : Node) :
    Prod.snd <$> simulateQ (evalAt g) (recd (udDist mode A l st S)) =
      Prod.snd <$> (recBody g (rootOf (hashesAt g) mode S st.1.1)
        (sgn (hashesAt g) mode S st.1.1) mode A S).run [] := by
  rw [udDist_eq_stage2, recd_map, simulateQ_map, Functor.map_map,
    simulateQ_evalAt_recd_stage2 g
      (direct.rootX (fun p _ => direct_hashesX p) mode S st.1.1 (okRoles_true S))
      (fun root M => direct.sgnX (fun p _ => direct_hashesX p) (fun x => direct_liftM x) mode S
        st.1.1 root M (okRoles_true S))
      mode A S (simulateQ_evalAt_rootX g mode S st.1.1) (evalS_sgnX g mode S st.1.1)]
  rfl

end BonsaiProof.Compression
