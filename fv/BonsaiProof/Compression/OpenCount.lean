import BonsaiProof.Compression.OpenHop

/-!
# T-openPRE in the compression model: the count of the hop

The bound `openErr` of the hop with openings bounds itself (`openErr_le`): the count of the ideal
end is at most the recorded count of the real end, plus the cost of the adversary times the bound
of the hop, and the recorded count of the real end is the recorded count of `game3`.

- `isDirectO`, `directO`, `directO_iff`, `directO_liftO`, `isQueryBoundP_stage2O`,
  `direct_searchX`, `direct_tailCX`, `directO_openN`, `directO_mapM`, `directO_sgnOX`: the
  compression queries of the twin; its signer makes none.
- `recO_run`, `length_recStepO`, `mem_support_recO_step`, `length_recO_le`, `countP_recStepO`,
  `count_le_recO`, `clsCount_idealO_step`: the recorded queries under every handler.
- `rcO`, `pcO`, `pcO_eq_clsCount`, `openRunI_spec`: on the support of the ideal end the logged
  compression queries of the program of the class are at most the recorded ones, at most `q`.
- `prEvent_rc_inner`, `openCountI`, `openErr_eq`, `prEvent_rc_tail`: the reverse direction of the
  hop on the tails of the recorded count.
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

theorem prEvent_rc_inner (S : Node) {cv : Vector UInt32 8} {s₁ : OCache} (j : ℕ)
    (hcv : s₁.cache (.blake2s (seedQuery S)) = some cv)
    (hcov : s₁.Covered) (hout : LogOutside fShape s₁) :
    Pr{let z ← (($ᵗ (LIdx → Node) : ProbComp _) >>= fun sec =>
        (simulateQ (idealO (ptO cv) sec) (simulateQ wrapO (openBody mode A S))).run
          ((s₁, ∅), fun _ => none, false))}[j < rcO z.1] ≤
      Pr{let z ← (($ᵗ (LIdx → Node) : ProbComp _) >>= fun sec =>
        runO ((simulateQ (opReal S sec) (openBody mode A S)).run fun _ => none) s₁)}[
          j < rcO z.1.1] +
      1 / 2 ^ 160 * ∑' z, Pr{let u ← (($ᵗ (LIdx → Node) : ProbComp _) >>= fun sec =>
          (simulateQ (idealO (ptO cv) sec) (simulateQ wrapO (openBody mode A S))).run
            ((s₁, ∅), fun _ => none, false))}[u = z] * (pcO z.2 : ℝ≥0∞) := by
  have hinj : ∀ (i i' : LIdx) (s s' : Node), ptO cv i s = ptO cv i' s' → i = i' :=
    fun _ _ _ _ h => (ptO_inj h).1
  set oa := simulateQ wrapO (openBody mode A S) with hoa
  have h2 := prEvent_idealO_le_realO_add (pt := ptO cv) hinj (ε := 1 / 2 ^ 160)
    (prEvent_ptO_le cv) fShape (fShape_ptO cv) oa s₁ hcov (fun w => j < rcO w.1)
  have h1 : Pr{let sec ← ($ᵗ (LIdx → Node) : ProbComp _); let z ← ((simulateQ (realO (ptO cv) sec)
      oa).run (s₁, fun _ => none))}[j < rcO z.1] =
      Pr{let z ← (($ᵗ (LIdx → Node) : ProbComp _) >>= fun sec =>
        runO ((simulateQ (opReal S sec) (openBody mode A S)).run fun _ => none) s₁)}[
          j < rcO z.1.1] := by
    rw [prEvent_two, prEvent_bind_eq_tsum, prEvent_bind_eq_tsum]
    refine tsum_congr fun sec => congrArg _ ?_
    have h := (real_evalDistEqO S sec cv (openBody mode A S) s₁ (fun _ => none) hcv).prEvent_eq
      fun w => j < rcO w.1
    rw [prEvent_map, prEvent_map] at h
    exact h
  have h5 : ∑' z, Pr{let u ← (($ᵗ (LIdx → Node) : ProbComp _) >>= fun sec =>
      (simulateQ (idealO (ptO cv) sec) oa).run (initD (I := LIdx) (Sct := Node) s₁).1)}[u = z] *
        ((z.2.1.1.log.countP fun e => fShape e.2 : ℕ) : ℝ≥0∞) =
      ∑' z, Pr{let u ← (($ᵗ (LIdx → Node) : ProbComp _) >>= fun sec =>
        (simulateQ (idealO (ptO cv) sec) oa).run ((s₁, ∅), fun _ => none, false))}[u = z] *
          (pcO z.2 : ℝ≥0∞) := by
    refine tsum_prEvent_mul_congr_of_support _ fun z hz => ?_
    rw [mem_support_bind_iff] at hz
    obtain ⟨sec, -, hz⟩ := hz
    rw [countP_of_logOutside (logOutside_idealO (safeOO_wrapO (safeO_openBody mode A S)) hout hz)]
    rfl
  rw [prEvent_two, h1, h5] at h2
  exact h2

/-- The expected number of logged compression queries of the program of the class in the ideal
end; `openErr = 2^-160 · openCountI`. -/
noncomputable def openCountI : ℝ≥0∞ :=
  ∑' z, Pr{let u ← openRunI mode A}[u = z] * (pcO z.2 : ℝ≥0∞)

theorem openErr_eq : openErr mode A = 1 / 2 ^ 160 * openCountI mode A := rfl

/-- **The reverse direction of the hop on the tails of the recorded count.** -/
theorem prEvent_rc_tail (j : ℕ) :
    Pr{let z ← openRunI mode A}[j < rcO z.1] ≤
      Pr{let z ← runO (gameOR mode A) OwnedCache.empty}[j < rcO z.1.1] +
        1 / 2 ^ 160 * openCountI mode A := by
  rw [runO_gameOR, openCountI]
  unfold openRunI
  refine prEvent_bind_le_add_tsum₃ _ _ _ _ _ _ _ _ fun S _ => ?_
  refine prEvent_bind_le_add_tsum₃ _ _ _ _ _ _ _ _ fun z₁ hz₁ => ?_
  obtain ⟨⟨cv, hcv⟩, hcov⟩ := probe_spec S hz₁
  have hcv' : cvOf S z₁.2 = cv := by rw [cvOf, hcv]; rfl
  have h := prEvent_rc_inner mode A S j hcv hcov (logOutside_probe_F S hz₁)
  rw [hcv']
  exact h

end Reverse

end BonsaiProof.Compression
