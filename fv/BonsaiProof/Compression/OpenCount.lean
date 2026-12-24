import BonsaiProof.Compression.Prefix
import BonsaiProof.Compression.OpenHop

/-!
# T-openPRE in the compression model: the count of the hop

To transfer the FORS count, test each tail on a prefix of the twin. Whether the record
contains more than `j` queries of this class is determined before the next such query.
The reverse hop on that prefix costs at most `j / 2^160`. Summing the tails gives an
explicit triangular sum.

- `isDirectO`, `directO`, `directO_iff`, `directO_liftO`, `isQueryBoundP_stage2O`,
  `direct_searchX`, `direct_tailCX`, `directO_openN`, `directO_mapM`, `directO_sgnOX`: the
  compression queries of the twin; its signer makes none.
- `recO_run`, `length_recStepO`, `mem_support_recO_step`, `length_recO_le`, `countP_recStepO`,
  `count_le_recO`, `clsCount_idealO_step`: the recorded queries under every handler.
- `rcO`, `pcO`, `pcO_eq_clsCount`, `openRunI_spec`: on the support of the ideal end the logged
  compression queries of the program of the class are at most the recorded ones, at most `q`.
- `prEvent_rc_inner`, `openCountI`, `openErr_eq`, `prEvent_rc_tail`: the reverse direction of the
  hop on the tails of the recorded count.
- `opStG`, `opRealG_step`, `fst_run_opRealG`, `recWith`, `simulateQ_recO_run`, `recWith_liftO`,
  `recStepO_of_not_direct`, `recWith_of_noDir`, `opStG_liftO`, `opStG_openMapM`,
  `sgnOX_stateless`, `recWith_stage2O`, `rec_real_eq`, `evalAt_rc_evalDistEq`: under a table,
  once every leaf is challenged the marks of the real end are not read, the signer of the twin is
  the signer of `game3`, and the recorded queries of the real end are those of `game3`.
- `openCountR_eq`, `openErr_le`: the comparison with the recorded count of `game3`.
-/

open OracleSpec OracleComp ENNReal

namespace BonsaiProof.Compression

open BonsaiSpec BonsaiSpec.Scheme BonsaiSpec.Concrete.Blake2 BonsaiSpec.Security
  BonsaiSpec.Security.Compression BonsaiSpec.Security.Notions BonsaiProof.Scheme
  BonsaiProof.StandardModel BonsaiProof.StandardModel.Fors BonsaiProof.ROM

/-! ## The compression queries of the twin -/

/-- Whether a query of the twin is a compression query. -/
def isDirectO : xoSpec.Domain → Bool
  | .inl t => isDirect t
  | .inr _ => false

/-- The budget of a program of the twin: its compression queries. -/
def directO : Budget (OracleComp xoSpec) where
  B n x := IsQueryBoundP x (isDirectO · = true) n
  pure' _ := isQueryBoundP_pure _ _ _
  bind' h hf := isQueryBoundP_bind h fun a _ => hf a
  mono hnk h := h.mono hnk

theorem directO_iff {α : Type} (x : OracleComp xoSpec α) (n : ℕ) :
    directO.B n x ↔ IsQueryBoundP x (isDirectO · = true) n := Iff.rfl

theorem directO_liftO {α : Type} {x : OracleComp xSpec α} {n : ℕ} (h : direct.B n x) :
    directO.B n (liftO x) := by
  change IsQueryBoundP (liftM x : OracleComp xoSpec α) _ n
  change IsQueryBoundP x _ n at h
  induction x using OracleComp.inductionOn generalizing n with
  | pure a => exact isQueryBoundP_pure _ _ _
  | query_bind t k ih =>
    rw [isQueryBoundP_query_bind_iff] at h
    rw [liftM_bind]
    change IsQueryBoundP (liftM (xoSpec.query (.inl t)) >>= fun u => liftM (k u)) _ n
    rw [isQueryBoundP_query_bind_iff]
    refine ⟨h.1, fun u => ?_⟩
    have := ih u (h.2 u)
    change IsQueryBoundP (liftM (k u) : OracleComp xoSpec _) _ (if isDirect t = true then n - 1 else n)
    exact this

/-- **The second stage of the twin makes at most as many compression queries as the adversary
costs**, if its root and its signer make none. -/
theorem isQueryBoundP_stage2O {rootP : OracleComp xSpec Node}
    {sgnP : Node → Bytes → StateT prfSpec.QueryCache (OracleComp xoSpec) (Option Bytes)}
    (hroot : direct.B 0 rootP) (hsgn : ∀ root M s, directO.B 0 ((sgnP root M).run s))
    {A : Security.Compression.Adversary} {q qs : ℕ} (hA : A.QueryBound q qs) (mode : Mode)
    (S : Node) : directO.B q (stage2O rootP sgnP mode A S) := by
  unfold stage2O
  refine directO.zero_bind (directO_liftO hroot) fun root => ?_
  let b := directO.stateT prfSpec.QueryCache
  let Ψ : OracleComp xSpec →ᵐ StateT prfSpec.QueryCache (OracleComp xoSpec) :=
    (MonadHom.ofLift (OracleComp xoSpec) (StateT prfSpec.QueryCache (OracleComp xoSpec))).comp liftO
  have hC : (@Hashes.compression (StateT prfSpec.QueryCache (OracleComp xoSpec)) _
      ⟨fun x => (liftM (liftO (compX x)) : StateT prfSpec.QueryCache (OracleComp xoSpec) _)⟩) =
      hashesC.map Ψ :=
    (compression_map _ ⟨fun x => compX x⟩ _ fun _ => rfl).symm
  have h := b.forgeVerify ⟨fun t => liftM (liftO (unifX t))⟩ ⟨fun x => liftM (liftO (compX x))⟩
    (sgnP root) (fun t => directO.stateT_liftM (directO_liftO (direct_unifX t)))
    (fun x => directO.stateT_liftM (directO_liftO (direct_compX x))) (fun M => hsgn root M)
    (hA.comp (keyOf (seeds0 mode S) root).publicKey.encode)
    (fun z v => (z, v)) ∅
  rw [hC] at h
  simp only [← map_verifyMsg, StateT.run_bind, StateT.run_map] at h
  change IsQueryBoundP _ _ q at h ⊢
  generalize hX : (forgeRunC ⟨fun t => liftM (liftO (unifX t))⟩
    ⟨fun x => liftM (liftO (compX x))⟩ (sgnP root) (keyOf (seeds0 mode S) root).publicKey.encode
      A).run ∅ = X at h ⊢
  rw [← isQueryBoundP_map_iff _ (fun _ => ()) _, map_bind] at h ⊢
  refine IsQueryBoundP.bind_mono_right h fun z _ k hk => ?_
  rw [isQueryBoundP_map_iff, isQueryBoundP_map_iff] at hk
  change IsQueryBoundP ((liftM (liftO (verifyMsg hashesC
    (keyOf (seeds0 mode S) root).publicKey.encode z.1.1.1 z.1.1.2)) :
      StateT prfSpec.QueryCache (OracleComp xoSpec) Bool).run z.2) (isDirectO · = true) k at hk
  rw [StateT.run_liftM, bind_pure_comp, isQueryBoundP_map_iff, ← Natural.fst_run_logging
    (g := fun _ _ H => verifyMsg H (keyOf (seeds0 mode S) root).publicKey.encode z.1.1.1 z.1.1.2)
    ⟨fun F H => map_verifyMsg F H _ _ _⟩ hashesC #[]] at hk
  rw [map_bind]
  simp only [map_pure]
  rw [bind_pure_comp, isQueryBoundP_map_iff]
  change IsQueryBoundP (liftM (Prod.fst <$> _) : OracleComp xoSpec _) (isDirectO · = true) k at hk
  rw [liftM_map, isQueryBoundP_map_iff] at hk
  exact hk

theorem direct_searchX (mode : Mode) (S : Node) (pk : PublicKey) (M : Bytes) :
    (direct.stateT prfSpec.QueryCache).B 0 (searchX mode S pk M) := by
  unfold searchX
  generalize (2 ^ 32 : ℕ) = n
  generalize (0 : UInt32) = c
  induction n generalizing c with
  | zero => exact (direct.stateT _).pure' _
  | succ n ih =>
    rw [searchFrom]
    refine (direct.stateT _).zero_bind ?_ fun r => ?_
    · refine (direct.stateT _).zero_bind
        (direct.withCaching _ (fun t => direct_liftM _) _) fun v => ?_
      refine direct.stateT_liftM ?_
      unfold attNX
      exact direct.map _ (direct.natural (g := fun _ _ H => messageDigest H _ pk M)
        ⟨fun F H => map_messageDigest F H _ _ _⟩ _ fun p => direct_hashesX p)
    · split
      · exact (direct.stateT _).pure' _
      · exact ih _

theorem direct_tailCX (mode : Mode) (S : Node) (sec : Address → Node)
    (sib : Address → Vector UInt8 64) (leaf fs : Address → Node) (root R : Node)
    (D : Vector UInt8 64) : direct.B 0 (tailCX mode S sec sib leaf fs root R D) := by
  have hH : ∀ p, direct.B 0 ((guardS OkF (hkX S sec sib)).query p) :=
    direct.guardS _ fun p _ =>
      direct.hkX (fun p _ => direct_hashesX p) S sec sib (okRoles_true S) p trivial
  unfold tailCX
  refine direct.map _ ?_
  rw [← Cells.detailTail_congr_at (H := hkX S sec sib) (H' := guardS OkF (hkX S sec sib))
    (C := cellsOX mode S sec sib leaf fs) (C' := cellsOX mode S sec sib leaf fs) _ 0 R D
    (pubSim_guardF _ _ _) (fun _ _ _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl)]
  refine direct.cells
    (fun n _ H C => Cells.detailTail H C (keyOf (seeds0 mode S) root) 0 R D)
    (fun G => map_cells_detailTailO (simulateQ' G) hcHashes hcCells _ 0 R D)
    (guardS OkF (hkX S sec sib)) (cellsOX mode S sec sib leaf fs) hH
    (fun p i t => ?_) (fun _ _ => direct.pure' _) (fun _ _ => direct.pure' _)
  unfold cellsOX
  dsimp only
  rw [← (treeSim_guardF (hkX S sec sib) (seeds0 mode S)).otsChainValue_eq]
  exact direct.natural (g := fun _ _ H => otsChainValue H (seeds0 mode S) p i t)
    ⟨fun F H => map_otsChainValue F H _ _ _ _⟩ _ hH

theorem directO_openN (k : ℕ) : directO.B 0 (openN k) := by
  unfold openN
  split
  · rw [directO_iff]
    exact (isQueryBoundP_query_iff _ _ _).2 fun h => by simp [isDirectO] at h
  · exact directO.pure' _

theorem directO_mapM {α β : Type} (f : α → OracleComp xoSpec β) (hf : ∀ a, directO.B 0 (f a))
    (l : List α) : directO.B 0 (l.mapM f) := by
  induction l with
  | nil => exact directO.pure' _
  | cons a l ih =>
    rw [List.mapM_cons]
    exact directO.zero_bind (hf a) fun x => directO.zero_bind ih fun xs => directO.pure' _

/-- **The signer of the twin makes no compression query.** -/
theorem directO_sgnOX (mode : Mode) (S : Node) (sec : Address → Node)
    (sib : Address → Vector UInt8 64) (leaf : Address → Node) (root : Node) (M : Bytes)
    (c : prfSpec.QueryCache) : directO.B 0 ((sgnOX mode S sec sib leaf root M).run c) := by
  change directO.B 0 (liftO ((searchX mode S ⟨S, root⟩ M).run c) >>= _)
  refine directO.zero_bind (directO_liftO (direct_searchX _ _ _ _ c)) fun w => ?_
  split
  · exact directO.pure' _
  · refine directO.map _ ?_
    unfold tailOX
    refine directO.zero_bind (directO_liftO (direct.natural
      (g := fun _ _ H => messageDigest H _ _ M) ⟨fun F H => map_messageDigest F H _ _ _⟩ _
      fun p => direct_hashesX p)) fun D => ?_
    refine directO.zero_bind (directO_liftO (direct_tailCX _ _ _ _ _ _ _ _ _)) fun d => ?_
    split
    · exact directO.zero_bind (directO_mapM _ (fun _ => directO_openN _) _)
        fun zs => directO_liftO (direct_tailCX _ _ _ _ _ _ _ _ _)
    · exact directO.pure' _

/-! ## The recorded queries of the twin under any handler -/

theorem recO_run (t : xoSpec.Domain) (L : RecL) :
    (recO t).run L = (fun u => (u, recStepO t L)) <$>
      (liftM (xoSpec.query t) : OracleComp xoSpec _) := rfl

theorem length_recStepO (t : xoSpec.Domain) (L : RecL) :
    (recStepO t L).length = L.length + if isDirectO t = true then 1 else 0 := by
  rcases t with t | t
  · exact length_recStep t L
  · simp [recStepO, isDirectO]

/-- One query of a recorded program under a handler. -/
theorem mem_support_recO_step {σ α : Type} (H : QueryImpl xoSpec (StateT σ ProbComp))
    (t : xoSpec.Domain) (k : xoSpec.Range t → OracleComp xoSpec α) (L : RecL) (st : σ)
    {z : (α × RecL) × σ}
    (hz : z ∈ support ((simulateQ H ((simulateQ recO (liftM (xoSpec.query t) >>= k)).run L)).run
      st)) :
    ∃ u st', (u, st') ∈ support ((H t).run st) ∧
      z ∈ support ((simulateQ H ((simulateQ recO (k u)).run (recStepO t L))).run st') := by
  rw [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, recO_run, bind_map_left,
    simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hz
  obtain ⟨y, hy, hz⟩ := hz
  rw [simulateQ_spec_query] at hy
  exact ⟨y.1, y.2, hy, hz⟩

/-- **The recorded list has at most as many entries as the program makes compression
queries**, under every handler. -/
theorem length_recO_le {σ α : Type} (H : QueryImpl xoSpec (StateT σ ProbComp))
    {Y : OracleComp xoSpec α} {n : ℕ} (hq : directO.B n Y) (L : RecL) (st : σ)
    {z : (α × RecL) × σ}
    (hz : z ∈ support ((simulateQ H ((simulateQ recO Y).run L)).run st)) :
    z.1.2.length ≤ L.length + n := by
  induction Y using OracleComp.inductionOn generalizing L st n with
  | pure a =>
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    rw [hz]
    exact Nat.le_add_right _ _
  | query_bind t k ih =>
    rw [directO_iff, isQueryBoundP_query_bind_iff] at hq
    obtain ⟨u, st', -, hz⟩ := mem_support_recO_step H t k L st hz
    have h1 := ih u (hq.2 u) _ _ hz
    rw [length_recStepO] at h1
    cases ht : isDirectO t
    · simp only [ht, Bool.false_eq_true, ↓reduceIte] at h1
      omega
    · have hpos := hq.1.resolve_left (not_not.2 ht)
      simp only [ht, ↓reduceIte] at h1
      omega

theorem countP_recStepO (cls : Security.Compression.Query → Bool) (t : xoSpec.Domain)
    (L : RecL) : (recStepO t L).countP cls = L.countP cls + (recStepO t []).countP cls := by
  rcases t with t | t
  · exact countP_recStep cls t L
  · simp [recStepO]

/-- **A count of the state that grows at most by the recorded queries of each step** grows at
most by the recorded list, under every handler. -/
theorem count_le_recO {σ α : Type} (H : QueryImpl xoSpec (StateT σ ProbComp))
    (cls : Security.Compression.Query → Bool) (f : σ → ℕ)
    (hstep : ∀ t st u st', (u, st') ∈ support ((H t).run st) →
      f st' ≤ f st + (recStepO t []).countP cls)
    (Y : OracleComp xoSpec α) (L : RecL) (st : σ) {z : (α × RecL) × σ}
    (hz : z ∈ support ((simulateQ H ((simulateQ recO Y).run L)).run st)) :
    f z.2 + L.countP cls ≤ f st + z.1.2.countP cls := by
  induction Y using OracleComp.inductionOn generalizing L st with
  | pure a =>
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    rw [hz]
  | query_bind t k ih =>
    obtain ⟨u, st', hu, hz⟩ := mem_support_recO_step H t k L st hz
    have h1 := ih u _ _ hz
    have h2 := hstep t st u st' hu
    rw [countP_recStepO] at h1
    omega

section Ideal

variable (cv : Vector UInt32 8) (sec : LIdx → Node)

/-- One step of the ideal end logs compression queries of the program only at its compression
queries. -/
theorem clsCount_idealO_step (cls : Security.Compression.Query → Bool) (t : xoSpec.Domain)
    (st : OState LIdx) (u : xoSpec.Range t) (st' : OState LIdx)
    (hu : (u, st') ∈ support (((idealO (ptO cv) sec ∘ₛ wrapO) t).run st)) :
    clsCount cls st'.1.1 ≤ clsCount cls st.1.1 + (recStepO t []).countP cls := by
  rcases t with t | i | i
  · change (u, st') ∈ support ((simulateQ (idealO (ptO cv) sec) (liftM (rhoO t))).run st) at hu
    rw [run_simulateQ_idealO_liftM, support_map] at hu
    obtain ⟨y, hy, hyz⟩ := hu
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hyz
    rw [← runO_query] at hy
    exact clsCount_query cls t st.1.1 hy
  · change (u, st') ∈ support ((simulateQ (idealO (ptO cv) sec)
      (first20s <$> liftM ((ooSpec LIdx Node).query (.inr (.inl i))))).run st) at hu
    rw [simulateQ_map, simulateQ_spec_query, StateT.run_map, idealO_run_hid] at hu
    split_ifs at hu
    · simp only [Functor.map_map, support_map] at hu
      obtain ⟨v, -, hv⟩ := hu
      obtain ⟨-, rfl⟩ := Prod.mk.inj hv
      exact Nat.le_add_right _ _
    · simp only [map_pure, support_pure, Set.mem_singleton_iff] at hu
      obtain ⟨-, rfl⟩ := Prod.mk.inj hu
      exact Nat.le_add_right _ _
  · change (u, st') ∈ support ((simulateQ (idealO (ptO cv) sec)
      (liftM ((ooSpec LIdx Node).query (.inr (.inr i))))).run st) at hu
    rw [simulateQ_spec_query, idealO_run_open] at hu
    split_ifs at hu <;> rw [support_pure, Set.mem_singleton_iff] at hu <;>
      obtain ⟨-, rfl⟩ := Prod.mk.inj hu
    · unfold openStep
      split_ifs <;> exact Nat.le_add_right _ _
    all_goals exact Nat.le_add_right _ _

end Ideal

/-- The recorded count of the class of the FORS leaves of an output of the twin. -/
noncomputable def rcO (o : OpenOut) : ℕ := o.2.2.2.countP fShape

/-- The logged compression queries of the program of the class of the FORS leaves. -/
noncomputable def pcO (st : OState LIdx) : ℕ := st.1.1.log.countP fun e => !e.1 && fShape e.2

theorem pcO_eq_clsCount (st : OState LIdx) : pcO st = clsCount fShape st.1.1 := by
  rw [pcO, clsCount, pF, List.countP_filter]
  refine List.countP_congr fun e _ => ?_
  simp [Bool.and_comm]

/-- **On the support of the ideal end**, the logged compression queries of the program of the
class are at most the recorded ones, and these are at most the cost of the adversary. -/
theorem openRunI_spec (mode : Mode) {A : Security.Compression.Adversary} {q qs : ℕ}
    (hA : A.QueryBound q qs) {z : OpenOut × OState LIdx} (hz : z ∈ support (openRunI mode A)) :
    pcO z.2 ≤ rcO z.1 ∧ rcO z.1 ≤ q := by
  unfold openRunI at hz
  simp only [mem_support_bind_iff] at hz
  obtain ⟨S, -, z₁, hz₁, sec, -, hz⟩ := hz
  set cv := cvOf S z₁.2
  have h0 : clsCount fShape z₁.2 = 0 :=
    Nat.le_zero.mp (clsCount_le_of_noDir fShape (noDir_honQ _) hz₁)
  unfold openBody at hz
  generalize ($ᵗ (Address → Node) : ProbComp (Address → Node)) = pT at hz
  generalize ($ᵗ (Address → Vector UInt8 64) : ProbComp (Address → Vector UInt8 64)) = pS at hz
  simp only [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hz
  obtain ⟨w1, hw1, w2, hw2, w3, hw3, w4, hw4, hz⟩ := hz
  simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
  subst hz
  obtain ⟨e1, -⟩ := chalMapM_ideal cv sec _ (List.nodup_finRange _) _ (fun _ _ => rfl) hw1
  rw [run_idealO_liftO, runO_liftM, Functor.map_map, support_map] at hw2 hw3
  obtain ⟨_, -, rfl⟩ := hw2
  obtain ⟨_, -, rfl⟩ := hw3
  rw [← QueryImpl.simulateQ_compose] at hw4
  have hw4' := hw4
  have hc := count_le_recO _ fShape (fun st => clsCount fShape st.1.1)
    (clsCount_idealO_step cv sec fShape) _ [] _ hw4'
  have hl := length_recO_le _ (isQueryBoundP_stage2O (direct_root3X _ _ _ _)
    (fun root M s => directO_sgnOX _ _ _ _ _ root M s) hA mode S) [] _ hw4'
  dsimp only at hc hl e1
  rw [e1, h0] at hc
  refine ⟨?_, ?_⟩
  · rw [pcO_eq_clsCount]
    simpa [rcO] using hc
  · exact (List.countP_le_length).trans (by simpa using hl)

/-! ## The reverse direction of the hop on the recorded count -/

section Reverse

variable (mode : Mode) (A : Security.Compression.Adversary)

noncomputable def costO (t : xoSpec.Domain) : ℕ := (recStepO t []).countP fShape

theorem prefixO (S : Node) (j : ℕ) :
    HasPrefix costO (openBody mode A S) (fun o => j < rcO o) j := by
  have unif {α : Type} (p : ProbComp α) :
      AllQueriesSatisfy (liftO (liftM p)) (fun t => costO t = 0) := by
    induction p using OracleComp.inductionOn with
    | pure a => exact allQueriesSatisfy_pure _ _
    | query_bind n k ih =>
      rw [liftM_bind, MonadHom.mmap_bind]
      refine allQueriesSatisfy_bind ?_ ih
      change AllQueriesSatisfy (liftM (xoSpec.query (.inl (.inl n)))) _
      exact (allQueriesSatisfy_query_iff _ _).2 rfl
  have hc : AllQueriesSatisfy chals (fun t => costO t = 0) := by
    unfold chals
    generalize List.finRange leafAddrs.length = l
    induction l with
    | nil => exact allQueriesSatisfy_pure _ _
    | cons i l ih =>
      rw [List.mapM_cons]
      exact allQueriesSatisfy_bind ((allQueriesSatisfy_query_iff _ _).2 rfl)
        fun _ => allQueriesSatisfy_bind ih fun _ => allQueriesSatisfy_pure _ _
  unfold openBody
  generalize ($ᵗ (Address → Node) : ProbComp _) = pT
  generalize ($ᵗ (Address → Vector UInt8 64) : ProbComp _) = pS
  refine HasPrefix.free hc fun ys => HasPrefix.free (unif pT) fun sec =>
    HasPrefix.free (unif pS) fun sib => ?_
  exact prefix_record recStepO fShape (countP_recStepO fShape) recO recO_run
    (stage2O (root3X mode S (otsOnly sec) sib)
      (sgnOX mode S (otsOnly sec) sib (leafOfYs ys)) mode A S) []
      (fun y => (S, ys, y)) (fun o => j < rcO o) j (fun _ => Iff.rfl)

theorem prEvent_rc_inner (S : Node) {cv : Vector UInt32 8} {s₁ : OCache} (j : ℕ)
    (hcv : s₁.cache (.blake2s (seedQuery S)) = some cv)
    (hcov : s₁.Covered) (hout : LogOutside fShape s₁) (h0 : clsCount fShape s₁ = 0) :
    Pr{let z ← (($ᵗ (LIdx → Node) : ProbComp _) >>= fun sec =>
        (simulateQ (idealO (ptO cv) sec) (simulateQ wrapO (openBody mode A S))).run
          ((s₁, ∅), fun _ => none, false))}[j < rcO z.1] ≤
      Pr{let z ← (($ᵗ (LIdx → Node) : ProbComp _) >>= fun sec =>
        runO ((simulateQ (opReal S sec) (openBody mode A S)).run fun _ => none) s₁)}[
          j < rcO z.1.1] + 1 / 2 ^ 160 * j := by
  obtain ⟨r, hr, he, hc⟩ := prefixO mode A S j
  have hinj : ∀ (i i' : LIdx) (s s' : Node), ptO cv i s = ptO cv i' s' → i = i' :=
    fun _ _ _ _ h => (ptO_inj h).1
  have h := prEvent_idealO_le_realO_add (pt := ptO cv) hinj (ε := 1 / 2 ^ 160)
    (prEvent_ptO_le cv) fShape (fShape_ptO cv) (simulateQ wrapO r) s₁ hcov (fun w => w.1)
  rw [prEvent_two, prEvent_two] at h
  refine le_trans ?_ (h.trans ?_)
  · rw [prEvent_bind_eq_tsum, prEvent_bind_eq_tsum]
    refine tsum_le_tsum fun sec => mul_le_mul_right ?_ _
    rw [← QueryImpl.simulateQ_compose, ← QueryImpl.simulateQ_compose, he]
  · refine add_le_add ?_ (mul_le_mul_right (tsum_prEvent_mul_le_of_forall_mem_support _ ?_) _)
    · rw [prEvent_bind_eq_tsum, prEvent_bind_eq_tsum]
      refine tsum_le_tsum fun sec => mul_le_mul_right ?_ _
      rw [← QueryImpl.simulateQ_compose, he, QueryImpl.simulateQ_compose]
      have heq := (real_evalDistEqO S sec cv (openBody mode A S) s₁ (fun _ => none) hcv).prEvent_eq
        fun w => j < rcO w.1
      rw [prEvent_map, prEvent_map] at heq
      exact heq.le
    · intro z hz
      obtain ⟨sec, -, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
      rw [countP_of_logOutside (logOutside_idealO
        (safeOO_wrapO (hr _ (safeO_openBody mode A S))) hout hz)]
      rw [← QueryImpl.simulateQ_compose] at hz
      have hb := hc _ (fun st => clsCount fShape st.1.1)
        (fun t s y hy => clsCount_idealO_step cv sec fShape t s y.1 y.2 hy)
        ((s₁, ∅), fun _ => none, false) z hz
      rw [h0, zero_add] at hb
      exact Nat.cast_le.mpr ((pcO_eq_clsCount z.2).le.trans hb)

noncomputable def openCountI : ℝ≥0∞ :=
  ∑' z, Pr{let u ← openRunI mode A}[u = z] * (pcO z.2 : ℝ≥0∞)

theorem openErr_eq : openErr mode A = 1 / 2 ^ 160 * openCountI mode A := rfl

theorem prEvent_rc_tail (j : ℕ) :
    Pr{let z ← openRunI mode A}[j < rcO z.1] ≤
      Pr{let z ← runO (gameOR mode A) OwnedCache.empty}[j < rcO z.1.1] + 1 / 2 ^ 160 * j := by
  rw [runO_gameOR]
  unfold openRunI
  refine tail_bind _ _ _ _ _ fun S _ => tail_bind _ _ _ _ _ fun z₁ hz₁ => ?_
  obtain ⟨⟨cv, hcv⟩, hcov⟩ := probe_spec S hz₁
  rw [show cvOf S z₁.2 = cv by rw [cvOf, hcv]; rfl]
  exact prEvent_rc_inner mode A S j hcv hcov (logOutside_probe_F S hz₁)
    (Nat.le_zero.mp (clsCount_le_of_noDir _ (noDir_honQ _) hz₁))

end Reverse

/-! ## The recorded count of the real end is that of `game3` -/

section Rec

variable (g : Table)

/-- The real end of the twin under a table once every leaf is challenged, without the marks. -/
noncomputable def opStG (secO : LIdx → Node) : QueryImpl xoSpec ProbComp :=
  ⟨fun t => match t with
    | .inl t => evalAt g t
    | .inr (.inl _) => pure junkN
    | .inr (.inr i) => pure (some (secO i))⟩

theorem opRealG_step (S : Node) (secO : LIdx → Node) (t : xoSpec.Domain) (m : OMarks LIdx)
    (hm : ∀ i, m i ≠ none) : ∃ upd : xoSpec.Range t → OMarks LIdx, (∀ u i, upd u i ≠ none) ∧
      (opRealG g S secO t).run m = (fun u => (u, upd u)) <$> opStG g secO t := by
  rcases t with t | i | i
  · refine ⟨fun _ => m, fun _ => hm, ?_⟩
    change (evalS g _ (StateT.mk fun m => (fun a => (a, m)) <$>
      (liftM (xSpec.query t) : OracleComp xSpec _))).run m = _
    rw [evalS, StateT.run_mapHom]
    change simulateQ (evalAt g) ((fun a => (a, m)) <$> (liftM (xSpec.query t) : OracleComp xSpec _)) = _
    rw [simulateQ_map, simulateQ_spec_query]
    rfl
  · refine ⟨fun _ => m, fun _ => hm, ?_⟩
    change (evalS g _ (opReal S secO (.inr (.inl i)))).run m = _
    rw [evalS, StateT.run_mapHom]
    change simulateQ (evalAt g) (if m i = none then
        (fun y => (y, Function.update m i (some false))) <$> hashesX.F S (leafAddrs.get i) (secO i)
      else pure (junkN, m)) = _
    simp only [hm i, ↓reduceIte, simulateQ_pure]
    rfl
  · refine ⟨fun _ => Function.update m i (some true), fun _ j => ?_, ?_⟩
    · by_cases e : j = i
      · subst e
        simp
      · simp only [Function.update_of_ne e]
        exact hm j
    · change (evalS g _ (opReal S secO (.inr (.inr i)))).run m = _
      rw [evalS, StateT.run_mapHom]
      change simulateQ (evalAt g) (if m i = some false then
          pure (some (secO i), Function.update m i (some true))
        else pure (if m i = some true then some (secO i) else none, m)) = _
      rcases hmi : m i with _ | _ | _
      · exact absurd hmi (hm i)
      · simp
        rfl
      · simp only [↓reduceIte]
        rw [Function.update_eq_self_iff.mpr hmi.symm]
        rfl

/-- **Once every leaf is challenged, the marks are not read.** -/
theorem fst_run_opRealG (S : Node) (secO : LIdx → Node) {α : Type} (X : OracleComp xoSpec α)
    (m : OMarks LIdx) (hm : ∀ i, m i ≠ none) :
    Prod.fst <$> (simulateQ (opRealG g S secO) X).run m = simulateQ (opStG g secO) X := by
  induction X using OracleComp.inductionOn generalizing m with
  | pure a => simp
  | query_bind t k ih =>
    obtain ⟨upd, hupd, e⟩ := opRealG_step g S secO t m hm
    rw [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, e, bind_map_left, map_bind,
      simulateQ_bind, simulateQ_spec_query]
    exact bind_congr fun u => ih u _ (hupd u)

/-- A handler without a state, with the record of the compression queries. -/
def recWith (H : QueryImpl xoSpec ProbComp) : QueryImpl xoSpec (StateT RecL ProbComp) :=
  ⟨fun t => StateT.mk fun L => (fun u => (u, recStepO t L)) <$> H t⟩

theorem simulateQ_recO_run (H : QueryImpl xoSpec ProbComp) {α : Type} (Y : OracleComp xoSpec α)
    (L : RecL) : simulateQ H ((simulateQ recO Y).run L) = (simulateQ (recWith H) Y).run L := by
  induction Y using OracleComp.inductionOn generalizing L with
  | pure a => simp
  | query_bind t k ih =>
    rw [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, recO_run, bind_map_left,
      simulateQ_bind, simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
    rw [simulateQ_spec_query]
    change _ = (((fun u => (u, recStepO t L)) <$> H t) >>= _)
    rw [bind_map_left]
    exact bind_congr fun u => ih u _

theorem recWith_liftO (secO : LIdx → Node) {α : Type} (x : OracleComp xSpec α) :
    simulateQ (recWith (opStG g secO)) (liftO x) = recAt g x := by
  have e1 : simulateQ (recWith (opStG g secO)) (liftM x : OracleComp xoSpec α) =
      simulateQ (⟨fun t => recWith (opStG g secO) (.inl t)⟩ :
        QueryImpl xSpec (StateT RecL ProbComp)) x :=
    QueryImpl.simulateQ_liftM_eq_of_query _ _ (fun t => simulateQ_spec_query _ (Sum.inl t)) x
  have e2 : recAt g x = simulateQ (⟨fun t => evalS g RecL (recImpl t)⟩ :
      QueryImpl xSpec (StateT RecL ProbComp)) x := by
    rw [recAt]
    exact simulateQ_natural recImpl (evalS g RecL) x
  rw [show liftO x = (liftM x : OracleComp xoSpec α) from rfl, e1, e2]
  congr 1
  ext t : 1
  apply StateT.ext
  intro L
  change (fun u => (u, recStep t L)) <$> evalAt g t =
    simulateQ (evalAt g) ((fun u => (u, recStep t L)) <$> (liftM (xSpec.query t) : OracleComp xSpec _))
  rw [simulateQ_map, simulateQ_spec_query]

theorem recStepO_of_not_direct {t : xoSpec.Domain} (ht : isDirectO t = false) (L : RecL) :
    recStepO t L = L := by
  rcases t with (n | p | x) | t
  · rfl
  · rfl
  · cases ht
  · rfl

/-- **A program of the twin without compression queries records nothing.** -/
theorem recWith_of_noDir (secO : LIdx → Node) {α : Type} {X : OracleComp xoSpec α}
    (h : directO.B 0 X) :
    simulateQ (recWith (opStG g secO)) X =
      (liftM (simulateQ (opStG g secO) X) : StateT RecL ProbComp α) := by
  induction X using OracleComp.inductionOn with
  | pure a => simp
  | query_bind t k ih =>
    rw [directO_iff, isQueryBoundP_query_bind_iff] at h
    have ht : isDirectO t = false := by
      cases e : isDirectO t
      · rfl
      · exact absurd (h.1.resolve_left (not_not.2 e)) (lt_irrefl 0)
    have hk : ∀ u, directO.B 0 (k u) := fun u => by
      have := h.2 u
      rwa [ht] at this
    rw [simulateQ_bind, simulateQ_spec_query, simulateQ_bind, simulateQ_spec_query, liftM_bind]
    have e : recWith (opStG g secO) t = (liftM (opStG g secO t) : StateT RecL ProbComp _) := by
      apply StateT.ext
      intro L
      change (fun u => (u, recStepO t L)) <$> opStG g secO t = _
      rw [recStepO_of_not_direct ht]
      simp
    rw [e]
    exact bind_congr fun u => ih u (hk u)

theorem opStG_liftO (secO : LIdx → Node) {α : Type} (x : OracleComp xSpec α) :
    simulateQ (opStG g secO) (liftO x) =
      MonadHom.ofLift ProbComp ProbComp (simulateQ (evalAt g) x) :=
  QueryImpl.simulateQ_liftM_eq_of_query _ _ (fun t => simulateQ_spec_query _ (Sum.inl t)) x

theorem opStG_openMapM (secO : LIdx → Node) (l : List Address) (hl : ∀ A ∈ l, A ∈ leafAddrs) :
    (l.mapM fun A => simulateQ (opStG g secO) (openN (leafAddrs.idxOf A))) =
      pure (l.map fun A => some (secIdx secO (leafAddrs.idxOf A))) := by
  induction l with
  | nil => simp
  | cons A l ih =>
    have hA : leafAddrs.idxOf A < leafAddrs.length :=
      List.idxOf_lt_length_iff.2 (hl A (List.mem_cons_self ..))
    rw [List.mapM_cons, ih fun B hB => hl B (List.mem_cons_of_mem _ hB), openN,
      dite_eq_left_of_eq_true (eq_true hA), simulateQ_spec_query]
    simp [opStG, secIdx, hA]

/-- **The signer of the twin under a table, without the marks**, is the signer of `game3`. -/
theorem sgnOX_stateless (mode : Mode) (S : Node) (secO : LIdx → Node) (sec : Address → Node)
    (hsec : ∀ k, secO k = sec (secAddr (leafAddrs.get k))) (sib : Address → Vector UInt8 64)
    (M : Bytes) :
    StateT.mapHom (simulateQ' (opStG g secO)) (sgnOX mode S (otsOnly sec) sib
      (leafOf (hashesAt g) S sec) (Itsr.rootOf (hashesAt g) mode S (otsOnly sec) sib) M) =
      Itsr.sgn3 (hashesAt g) mode S sec sib M := by
  apply StateT.ext
  intro c
  rw [StateT.run_mapHom, simulateQ'_apply,
    simulateQ_sgnOX_run (opStG g secO) _ g (opStG_liftO g secO), rootOf_otsOnly, Itsr.sgn3_eq,
    StateT.run_map]
  change (Itsr.lazySearch _ _ _ _).run c >>= _ = _
  rw [map_eq_bind_pure_comp]
  refine bind_congr fun w => ?_
  rcases w with ⟨_ | ⟨rc, R⟩, c'⟩
  · simp
  · simp only [Function.comp_apply, Option.map_some, Option.bind_some]
    rw [← rootOf_otsOnly (hashesAt g) mode S sec sib,
      simulateQ_tailOX (opStG g secO) _ g (opStG_liftO g secO), rootOf_otsOnly, tailC_isSome]
    by_cases h : (Itsr.tailAns (hashesAt g) mode S sec sib M R).isSome = true
    · simp only [h, ↓reduceIte]
      rw [opStG_openMapM g secO _ (openAddrs_subset _), map_pure, tailC_eq_tailAns]
      · rfl
      intro A hA
      rw [fsOf, lookup_zip_map _ _ hA]
      have hA' : leafAddrs.idxOf A < leafAddrs.length :=
        List.idxOf_lt_length_iff.2 (openAddrs_subset _ A hA)
      simp only [Option.join, secIdx, hA', ↓reduceDIte, hsec]
      rw [show leafAddrs.get ⟨_, hA'⟩ = A from List.getElem_idxOf hA']
      rfl
    · have h' : Itsr.tailAns (hashesAt g) mode S sec sib M R = none := by simpa using h
      simp [h']

/-- **The recorded second stage of the twin under a table, without the marks**, is the recorded
second stage of `game3`. -/
theorem recWith_stage2O (mode : Mode) (A : Security.Compression.Adversary) (S : Node)
    (secO : LIdx → Node) (sec : Address → Node)
    (hsec : ∀ k, secO k = sec (secAddr (leafAddrs.get k))) (sib : Address → Vector UInt8 64) :
    simulateQ (recWith (opStG g secO)) (stage2O (root3X mode S (otsOnly sec) sib)
      (sgnOX mode S (otsOnly sec) sib (leafOf (hashesAt g) S sec)) mode A S) =
      recBody g (Itsr.rootOf (hashesAt g) mode S (otsOnly sec) sib)
        (Itsr.sgn3 (hashesAt g) mode S sec sib) mode A S := by
  set r := Itsr.rootOf (hashesAt g) mode S (otsOnly sec) sib with hr
  have hroot : simulateQ (recWith (opStG g secO)) (liftO (root3X mode S (otsOnly sec) sib)) =
      pure r := by
    rw [recWith_liftO, recAt_of_noDir g (direct_root3X _ _ _ _),
      simulateQ_evalAt_root3X]
    simp
    rfl
  have hu : (⟨fun t => StateT.mapHom (simulateQ' (recWith (opStG g secO)))
      (liftM (liftO (unifX t)) : StateT prfSpec.QueryCache (OracleComp xoSpec) _)⟩ :
        QueryImpl unifSpec (StateT prfSpec.QueryCache (StateT RecL ProbComp))) =
      ⟨fun t => StateT.mapHom (recAt g) (liftM (unifX t) :
        StateT prfSpec.QueryCache (OracleComp xSpec) _)⟩ := by
    ext t : 1
    change StateT.mapHom (simulateQ' (recWith (opStG g secO)))
      (liftM (liftO (unifX t)) : StateT prfSpec.QueryCache (OracleComp xoSpec) _) =
      StateT.mapHom (recAt g) (liftM (unifX t) : StateT prfSpec.QueryCache (OracleComp xSpec) _)
    rw [mapHom_liftM, mapHom_liftM, simulateQ'_apply, recWith_liftO]
  have hc : (⟨fun x => StateT.mapHom (simulateQ' (recWith (opStG g secO)))
      (liftM (liftO (compX x)) : StateT prfSpec.QueryCache (OracleComp xoSpec) _)⟩ :
        QueryImpl Security.Compression.compSpec (StateT prfSpec.QueryCache (StateT RecL ProbComp))) =
      ⟨fun x => StateT.mapHom (recAt g) (liftM (compX x) :
        StateT prfSpec.QueryCache (OracleComp xSpec) _)⟩ := by
    ext x : 1
    change StateT.mapHom (simulateQ' (recWith (opStG g secO)))
      (liftM (liftO (compX x)) : StateT prfSpec.QueryCache (OracleComp xoSpec) _) =
      StateT.mapHom (recAt g) (liftM (compX x) : StateT prfSpec.QueryCache (OracleComp xSpec) _)
    rw [mapHom_liftM, mapHom_liftM, simulateQ'_apply, recWith_liftO]
  have hs : (fun M => StateT.mapHom (simulateQ' (recWith (opStG g secO)))
      (sgnOX mode S (otsOnly sec) sib (leafOf (hashesAt g) S sec) r M)) =
      fun M => StateT.mapHom (MonadHom.ofLift ProbComp (StateT RecL ProbComp))
        (Itsr.sgn3 (hashesAt g) mode S sec sib M) := by
    funext M
    apply StateT.ext
    intro c
    rw [StateT.run_mapHom, StateT.run_mapHom, simulateQ'_apply,
      recWith_of_noDir g secO (directO_sgnOX _ _ _ _ _ _ _ c), ← simulateQ'_apply,
      ← StateT.run_mapHom, sgnOX_stateless g mode S secO sec hsec sib M]
    rfl
  unfold stage2O recBody
  rw [simulateQ_bind, hroot, pure_bind, simulateQ_bind, ← simulateQ'_apply,
    ← StateT.run_mapHom, map_forgeRunC, hu, hc, hs]
  refine bind_congr fun z => ?_
  rw [simulateQ_bind, recWith_liftO]
  rfl

/-- **The recorded queries of the second stage of the real end of the twin under a table** are
those of `game3`, with the table of the secrets of the twin. -/
theorem rec_real_eq (mode : Mode) (A : Security.Compression.Adversary) (S : Node)
    (secO : LIdx → Node) (secT : Address → Node) (sib : Address → Vector UInt8 64) :
    (fun p => p.1.2) <$> (simulateQ (opRealG g S secO) (recdO (stage2O
      (root3X mode S (otsOnly secT) sib) (sgnOX mode S (otsOnly secT) sib
        (leafOfYs (chalVals g S secO))) mode A S))).run (fun _ => some false) =
      rec3 g mode A S (secOf secO secT) sib := by
  rw [← otsOnly_secOf secO secT, leafOfYs_chalVals g S secO secT]
  have e : (fun p : (Stage2Out × RecL) × OMarks LIdx => p.1.2) = Prod.snd ∘ Prod.fst := rfl
  rw [e, comp_map, fst_run_opRealG g S secO _ _ fun _ => by simp, recdO,
    simulateQ_recO_run, recWith_stage2O g mode A S secO _ (secOf_secAddr secO secT) sib,
    rootOf_otsOnly]
  rfl

/-- **Under a table, the recorded count of the real end of the twin is that of `game3`.** -/
theorem evalAt_rc_evalDistEq (mode : Mode) (A : Security.Compression.Adversary) :
    (fun o => rcO o.1) <$> simulateQ (evalAt g) (gameOR mode A) =ᵈ
      (fun z => z.2.countP fShape) <$> simulateQ (evalAt g) (g3O mode A) := by
  have e2 : (fun z : Stage2Out × RecL => z.2.countP fShape) <$> simulateQ (evalAt g) (g3O mode A) =
      (fun L : RecL => L.countP fShape) <$> (Prod.snd <$> simulateQ (evalAt g) (g3O mode A)) := by
    rw [Functor.map_map]
  rw [e2, snd_evalAt_g3O, evalAt_gameOR]
  simp only [map_bind]
  refine EvalDistEq.bind_right _ fun S => ?_
  have e3 : ∀ secO, (fun o : OpenOut × OMarks LIdx => rcO o.1) <$>
      (simulateQ (opRealG g S secO) (openBody mode A S)).run (fun _ => none) = (do
        let secT ← ($ᵗ (Address → Node) : ProbComp _)
        let sib ← ($ᵗ (Address → Vector UInt8 64) : ProbComp _)
        (fun L : RecL => L.countP fShape) <$> rec3 g mode A S (secOf secO secT) sib) := by
    intro secO
    rw [run_opRealG_openBody]
    simp only [map_bind]
    refine bind_congr fun secT => bind_congr fun sib => ?_
    rw [← rec_real_eq g mode A S secO secT sib, Functor.map_map, Functor.map_map]
    rfl
  simp only [e3]
  exact secOf_evalDistEq fun sec => (do
    let sib ← ($ᵗ (Address → Vector UInt8 64) : ProbComp _)
    (fun L : RecL => L.countP fShape) <$> rec3 g mode A S sec sib)

end Rec

section Final

variable (mode : Mode) (A : Security.Compression.Adversary)

/-- **The recorded count of the real end of the twin is the recorded count of `game3`.** -/
theorem openCountR_eq :
    ∑' z, Pr{let u ← runO (gameOR mode A) OwnedCache.empty}[u = z] * (rcO z.1.1 : ℝ≥0∞) =
      g3CountW mode A (fun x => if fShape x = true then 1 else 0) := by
  have hW : (fun z : (OpenOut × OMarks LIdx) × OCache => rcO z.1.1) <$>
      runO (gameOR mode A) OwnedCache.empty =ᵈ
      (fun z : Stage2Out × RecL => z.2.countP fShape) <$> out3 mode A := by
    have e1 : (fun z : (OpenOut × OMarks LIdx) × OCache => rcO z.1.1) <$>
        runO (gameOR mode A) OwnedCache.empty =
        (fun o : OpenOut × OMarks LIdx => rcO o.1) <$> (simulateQ implR (gameOR mode A)).run' ∅ := by
      rw [run'_implR_eq, Functor.map_map]
    rw [e1, out3]
    refine ((evalAt_average _).map _).trans ?_
    refine EvalDistEq.trans ?_ ((evalAt_average _).map _).symm
    simp only [map_bind]
    exact EvalDistEq.bind_right _ fun g => evalAt_rc_evalDistEq g mode A
  rw [tsum_prEvent_mul_congr_of_evalDistEq hW (fun n : ℕ => (n : ℝ≥0∞)), g3CountW]
  refine tsum_congr fun z => ?_
  rw [wtSum_ind]

/-- Moving the FORS count costs the sum of all prefix lengths, scaled twice. -/
theorem openErr_le {q qs : ℕ} (hA : A.QueryBound q qs) :
    openErr mode A ≤ 1 / 2 ^ 160 * g3CountW mode A (fun x => if fShape x = true then 1 else 0) +
      (1 / 2 ^ 160) * (1 / 2 ^ 160 * ((∑ j ∈ Finset.range q, j : ℕ) : ℝ≥0∞)) := by
  have h1 : openCountI mode A ≤ ∑' z, Pr{let u ← openRunI mode A}[u = z] * (rcO z.1 : ℝ≥0∞) :=
    tsum_prEvent_mul_le_tsum_of_support _ fun z hz =>
      Nat.cast_le.2 (openRunI_spec mode hA hz).1
  have h2 := count_le_of_prefix (openRunI mode A) (runO (gameOR mode A)
    OwnedCache.empty) (fun z => rcO z.1) (fun z => rcO z.1.1) q
    (fun z hz => (openRunI_spec mode hA hz).2) (1 / 2 ^ 160) 0
    (fun j => by simpa using prEvent_rc_tail mode A j)
  rw [openCountR_eq, mul_zero, add_zero] at h2
  rw [openErr_eq, ← mul_add]
  exact mul_le_mul_right (h1.trans h2) _

end Final

end BonsaiProof.Compression
