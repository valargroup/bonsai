import BonsaiProof.Compression.OpenBody
import BonsaiProof.Compression.SibSafe

/-!
# T-openPRE in the compression model: the honest hashes of the twin

The honest hashes of the twin make no final compression of F at a FORS address (`fShape`): the
signer reads the FORS leaves from the challenges, and the root, the chains, the trees, the
digests and the randomizer search evaluate F only at other addresses. As for the root of the
one-time keys (`Budget.rootX`), the computations are rewritten over the family guarded at the safe
points of `fShape`, with which they agree on every role they use.

- `safePtF_call`, `OkF`, `pubSim_guardF`, `treeSim_guardF`: a call other than F at a FORS
  address is at a safe point, and the guarded family agrees with the family on the public roles
  and on the trees.
- `safe_guardF_hkX`, `safe_root3X_F`, `safe_tailCX`, `safe_digestX`, `safe_searchX`: the honest
  computations over `hkX` and `hashesX`.
- `SafeXO`, `safeO`, `safeO_liftO`, `safeO_liftO_prob`, `safeO_mapM`, `safeO_openN`,
  `safeO_tailOX`, `safeO_sgnOX`, `safeO_recdO`, `safeO_stage2O`, `safeO_openBody`: the budget of
  the programs of the twin with honest hashes at safe points, and **the twin within it**.
- `allQueriesSatisfy_liftM_ooSpec`, `safeOO_wrapO`: over single compressions, **the wrapped twin
  makes no compression of the class with the honest owner** (`SafeOO fShape`).
-/

open OracleSpec OracleComp ENNReal

namespace BonsaiProof.Compression

open BonsaiSpec BonsaiSpec.Scheme BonsaiSpec.Concrete.Blake2 BonsaiSpec.Security
  BonsaiSpec.Security.Compression BonsaiSpec.Security.Notions BonsaiProof.Scheme
  BonsaiProof.StandardModel BonsaiProof.StandardModel.Fors BonsaiProof.ROM

/-! ## The honest hashes outside F at the FORS addresses -/

/-- A call other than F at a FORS address is at a safe point of `fShape`. -/
theorem safePtF_call (c : Call) (h : ∀ S A X, c = .F S A X → A.type ≠ .fors) :
    SafePt fShape c.point := by
  refine safePtF_of_clsF c ?_
  unfold clsF
  refine @decide_eq_false _ (Classical.propDecidable _) ?_
  rintro ⟨c', e, S, A, X, rfl, hA⟩
  obtain rfl := Encodings.point_injective e
  exact h S A X rfl hA

/-- The safe points of `fShape`. -/
abbrev OkF : Point → Prop := SafePt fShape

section Guard

variable {m : Type → Type} [Monad m]

theorem pubSim_guardF (Hm : Hashes m) (S prf : Node) : PubSim Hm (guardS OkF Hm) S prf where
  roleG A V c := guardS_query Hm (safePtF_call (.G S A V c) fun _ _ _ e => by cases e)
  roleH A L R := guardS_query Hm (safePtF_call (.H S A L R) fun _ _ _ e => by cases e)
  roleT A X := congrArg (first20 <$> ·)
    (guardS_query Hm (p := (Call.T S A X).point) (safePtF_call _ fun _ _ _ e => by cases e))
  roleI R pk M' := guardS_query Hm (p := (Call.I R pk M').point)
    (safePtF_call _ fun _ _ _ e => by cases e)
  roleD R d := guardS_query Hm (p := (Call.D R S d).point)
    (safePtF_call _ fun _ _ _ e => by cases e)
  sibling A := congrArg (first20 <$> ·) (guardS_query Hm (p := (Call.sibling prf S A).point)
    (safePtF_call _ fun _ _ _ e => by cases e))
  randomizer M' c := congrArg (first20 <$> ·)
    (guardS_query Hm (p := (Call.randomizer prf S M' c).point)
      (safePtF_call _ fun _ _ _ e => by cases e))

theorem treeSim_guardF (Hm : Hashes m) (k : Seeds) : TreeSim Hm (guardS OkF Hm) k k where
  toRoleSim := (pubSim_guardF Hm k.S k.skPrf).toRoleSim
  mode := rfl
  S := rfl
  chainStep p i s X := guardS_query Hm (safePtF_call (.F k.S (p.chainStep i s) X)
    fun _ A _ e hA => by
      injection e with _ eA
      subst eA
      simp [Position.chainStep, Position.address] at hA)
  otsSecret p i := guardS_query Hm (safePtF_call (.F k.S (p.otsSecret i) k.skSeed)
    fun _ A _ e hA => by
      injection e with _ eA
      subst eA
      simp [Position.otsSecret, Position.address] at hA)
  sibling A := (pubSim_guardF Hm k.S k.skPrf).sibling A

end Guard

/-! ## The honest hashes of the signer of the twin -/

theorem safe_guardF_hkX (S : Node) (sec : Address → Node) (sib : Address → Vector UInt8 64)
    (p : Point) : (safe fShape).B 0 ((guardS OkF (hkX S sec sib)).query p) :=
  (safe fShape).guardS _ (fun p hp => safe_hkX fShape_blake2b S sec sib p hp) p

/-- **The root that the twin computes** makes no compression of the class of the FORS leaves. -/
theorem safe_root3X_F (mode : Mode) (S : Node) (sec : Address → Node)
    (sib : Address → Vector UInt8 64) : (safe fShape).B 0 (root3X mode S sec sib) := by
  unfold root3X
  rw [← (treeSim_guardF (hkX S sec sib) (seeds0 mode S)).xmssRoot_eq]
  exact (safe fShape).natural (g := fun _ _ H => xmssRoot H (seeds0 mode S) 2 0)
    ⟨fun F H => map_xmssRoot F H _ _ _⟩ _ (safe_guardF_hkX S sec sib)

theorem safe_tailCX (mode : Mode) (S : Node) (sec : Address → Node)
    (sib : Address → Vector UInt8 64) (leaf fs : Address → Node) (root R : Node)
    (D : Vector UInt8 64) : (safe fShape).B 0 (tailCX mode S sec sib leaf fs root R D) := by
  unfold tailCX
  refine (safe fShape).map _ ?_
  rw [← Cells.detailTail_congr_at (H := hkX S sec sib) (H' := guardS OkF (hkX S sec sib))
    (C := cellsOX mode S sec sib leaf fs) (C' := cellsOX mode S sec sib leaf fs) _ 0 R D
    (pubSim_guardF _ _ _) (fun _ _ _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl)]
  refine (safe fShape).cells
    (fun n _ H C => Cells.detailTail H C (keyOf (seeds0 mode S) root) 0 R D)
    (fun G => map_cells_detailTailO (simulateQ' G) hcHashes hcCells _ 0 R D)
    (guardS OkF (hkX S sec sib)) (cellsOX mode S sec sib leaf fs) (safe_guardF_hkX S sec sib)
    (fun p i t => ?_) (fun _ _ => (safe fShape).pure' _) (fun _ _ => (safe fShape).pure' _)
  unfold cellsOX
  dsimp only
  rw [← (treeSim_guardF (hkX S sec sib) (seeds0 mode S)).otsChainValue_eq]
  exact (safe fShape).natural (g := fun _ _ H => otsChainValue H (seeds0 mode S) p i t)
    ⟨fun F H => map_otsChainValue F H _ _ _ _⟩ _ (safe_guardF_hkX S sec sib)

theorem safe_digestX (R : Node) (pk : PublicKey) (M : Bytes) :
    (safe fShape).B 0 (messageDigest hashesX R pk M) := by
  unfold messageDigest
  refine (safe fShape).zero_bind (safe_honQ ?_) fun d => safe_honQ ?_
  · exact safePtF_call (.I R pk M) fun _ _ _ e => by cases e
  · exact safePtF_call (.D R pk.S d) fun _ _ _ e => by cases e

theorem safe_searchX (mode : Mode) (S : Node) (pk : PublicKey) (M : Bytes) :
    ((safe fShape).stateT prfSpec.QueryCache).B 0 (searchX mode S pk M) := by
  unfold searchX
  generalize (2 ^ 32 : ℕ) = n
  generalize (0 : UInt32) = c
  induction n generalizing c with
  | zero => exact ((safe fShape).stateT _).pure' _
  | succ n ih =>
    rw [searchFrom]
    refine ((safe fShape).stateT _).zero_bind ?_ fun r => ?_
    · refine ((safe fShape).stateT _).zero_bind
        ((safe fShape).withCaching _ (fun t => safe_liftM _) _) fun v => ?_
      refine (safe fShape).stateT_liftM ?_
      unfold attNX
      exact (safe fShape).map _ (safe_digestX _ _ _)
    · split
      · exact ((safe fShape).stateT _).pure' _
      · exact ih _

/-! ## The honest hashes of the twin -/

variable (cls : Security.Compression.Query → Bool)

/-- An honest hash of the twin is at a safe point. -/
def SafeXO : xoSpec.Domain → Prop := fun t => ∀ p, t = .inl (.inr (.inl p)) → SafePt cls p

/-- The budget of the programs of the twin whose honest hashes are at safe points. The number is
not used. -/
def safeO : Budget (OracleComp xoSpec) where
  B _ x := AllQueriesSatisfy x (SafeXO cls)
  pure' _ := allQueriesSatisfy_pure _ _
  bind' h hf := allQueriesSatisfy_bind h hf
  mono _ h := h

variable {cls}

theorem safeO_liftO {α : Type} {x : OracleComp xSpec α} {n : ℕ} (h : (safe cls).B n x) :
    (safeO cls).B 0 (liftO x) := by
  change AllQueriesSatisfy (liftM x : OracleComp xoSpec α) (SafeXO cls)
  change AllQueriesSatisfy x (SafeX cls) at h
  induction x using OracleComp.inductionOn with
  | pure a => exact allQueriesSatisfy_pure _ _
  | query_bind t k ih =>
    rw [allQueriesSatisfy_query_bind_iff] at h
    rw [liftM_bind]
    refine allQueriesSatisfy_bind ?_ fun u => ih u (h.2 u)
    change AllQueriesSatisfy (liftM (xoSpec.query (.inl t))) _
    exact (allQueriesSatisfy_query_iff _ _).2 fun p hp => h.1 p (Sum.inl.inj hp)

theorem safeO_liftO_prob {α : Type} (p : ProbComp α) :
    (safeO cls).B 0 (liftO (liftM p : OracleComp xSpec α)) :=
  safeO_liftO (safe_liftM p)

theorem safeO_mapM {α β : Type} {b : Budget (OracleComp xoSpec)}
    (f : α → OracleComp xoSpec β) (hf : ∀ a, b.B 0 (f a)) (l : List α) : b.B 0 (l.mapM f) := by
  induction l with
  | nil => exact b.pure' _
  | cons a l ih =>
    rw [List.mapM_cons]
    exact b.zero_bind (hf a) fun x => b.zero_bind ih fun xs => b.pure' _

theorem safeO_openN (k : ℕ) : (safeO cls).B 0 (openN k) := by
  unfold openN
  split
  · exact (allQueriesSatisfy_query_iff _ _).2 fun p hp => by cases hp
  · exact (safeO cls).pure' _

theorem safeO_tailOX (mode : Mode) (S : Node) (sec : Address → Node)
    (sib : Address → Vector UInt8 64) (leaf : Address → Node) (root : Node) (M : Bytes)
    (R : Node) : (safeO fShape).B 0 (tailOX mode S sec sib leaf root M R) := by
  unfold tailOX
  refine (safeO fShape).zero_bind (safeO_liftO (safe_digestX _ _ _)) fun D => ?_
  refine (safeO fShape).zero_bind (safeO_liftO (safe_tailCX _ _ _ _ _ _ _ _ _)) fun d => ?_
  split
  · exact (safeO fShape).zero_bind (safeO_mapM _ (fun _ => safeO_openN _) _)
      fun zs => safeO_liftO (safe_tailCX _ _ _ _ _ _ _ _ _)
  · exact (safeO fShape).pure' _

theorem safeO_sgnOX (mode : Mode) (S : Node) (sec : Address → Node)
    (sib : Address → Vector UInt8 64) (leaf : Address → Node) (root : Node) (M : Bytes) :
    ((safeO fShape).stateT prfSpec.QueryCache).B 0 (sgnOX mode S sec sib leaf root M) := by
  intro c
  change (safeO fShape).B 0 (liftO ((searchX mode S ⟨S, root⟩ M).run c) >>= _)
  refine (safeO fShape).zero_bind (safeO_liftO (safe_searchX _ _ _ _ c)) fun w => ?_
  split
  · exact (safeO fShape).pure' _
  · exact (safeO fShape).map _ (safeO_tailOX _ _ _ _ _ _ _ _)

theorem safeO_recdO {α : Type} {Y : OracleComp xoSpec α} {P : xoSpec.Domain → Prop}
    (h : AllQueriesSatisfy Y P) (L : RecL) :
    AllQueriesSatisfy ((simulateQ recO Y).run L) P :=
  h.simulateQ_run (fun _ ht _ => (allQueriesSatisfy_map_iff _ _ _).2
    ((allQueriesSatisfy_query_iff _ _).2 ht)) L

/-- **The honest hashes of the second stage of the twin** make no compression of the class of
the FORS leaves. -/
theorem safeO_stage2O (mode : Mode) (A : Security.Compression.Adversary) (S : Node)
    (sec : Address → Node) (sib : Address → Vector UInt8 64) (leaf : Address → Node) :
    (safeO fShape).B 0 (stage2O (root3X mode S sec sib) (sgnOX mode S sec sib leaf) mode A S) := by
  unfold stage2O
  refine (safeO fShape).zero_bind (safeO_liftO (safe_root3X_F mode S sec sib)) fun root => ?_
  refine (safeO fShape).zero_bind (((safeO fShape).stateT prfSpec.QueryCache).forgeRunC_zero _ _ _
    (fun t => (safeO fShape).stateT_liftM (safeO_liftO (safe_unifX t)))
    (fun x => (safeO fShape).stateT_liftM (safeO_liftO (safe_compX x)))
    (fun M => safeO_sgnOX mode S sec sib leaf root M) _ A ∅) fun z => ?_
  exact (safeO fShape).zero_bind (safeO_liftO (safe_verifyLog _ _ _)) fun _ => (safeO fShape).pure' _

/-- **The honest hashes of the twin** make no compression of the class of the FORS leaves. -/
theorem safeO_openBody (mode : Mode) (A : Security.Compression.Adversary) (S : Node) :
    AllQueriesSatisfy (openBody mode A S) (SafeXO fShape) := by
  change (safeO fShape).B 0 (openBody mode A S)
  unfold openBody
  refine (safeO fShape).zero_bind (safeO_mapM _ (fun i => ?_) _) fun ys => ?_
  · exact (allQueriesSatisfy_query_iff _ _).2 fun p hp => by cases hp
  generalize ($ᵗ (Address → Node) : ProbComp (Address → Node)) = pT
  generalize ($ᵗ (Address → Vector UInt8 64) : ProbComp (Address → Vector UInt8 64)) = pS
  refine (safeO fShape).zero_bind (safeO_liftO_prob _) fun secT => ?_
  refine (safeO fShape).zero_bind (safeO_liftO_prob _) fun sib => ?_
  exact (safeO fShape).zero_bind (safeO_recdO (safeO_stage2O mode A S _ sib _) [])
    fun _ => (safeO fShape).pure' _

/-- A program of the oracle compressions whose honest compressions are outside the class, over
single compressions with challenges and openings. -/
theorem allQueriesSatisfy_liftM_ooSpec {I Sct : Type} {α : Type} {y : OracleComp oSpec α}
    (h : AllQueriesSatisfy y (SafeO cls)) :
    AllQueriesSatisfy (liftM y : OracleComp (ooSpec I Sct) α) (SafeOO (I := I) (Sct := Sct) cls) := by
  induction y using OracleComp.inductionOn with
  | pure a => exact allQueriesSatisfy_pure _ _
  | query_bind t k ih =>
    rw [allQueriesSatisfy_query_bind_iff] at h
    rw [liftM_bind]
    refine allQueriesSatisfy_bind ?_ fun u => ih u (h.2 u)
    change AllQueriesSatisfy (liftM ((ooSpec I Sct).query (.inl t))) _
    exact (allQueriesSatisfy_query_iff _ _).2 fun x hx => h.1 x (Sum.inl.inj hx)

/-- **The wrapped twin makes no compression of the class with the honest owner.** -/
theorem safeOO_wrapO {α : Type} {x : OracleComp xoSpec α} (h : AllQueriesSatisfy x (SafeXO cls)) :
    AllQueriesSatisfy (simulateQ wrapO x) (SafeOO (I := LIdx) (Sct := Node) cls) := by
  refine h.simulateQ fun t ht => ?_
  rcases t with (n | p | y) | i | i
  · exact allQueriesSatisfy_liftM_ooSpec
      ((allQueriesSatisfy_query_iff _ _).2 fun x hx => by cases hx)
  · exact allQueriesSatisfy_liftM_ooSpec (ht p rfl)
  · exact allQueriesSatisfy_liftM_ooSpec
      ((allQueriesSatisfy_query_iff _ _).2 fun x hx => by cases hx)
  · exact (allQueriesSatisfy_map_iff _ _ _).2
      ((allQueriesSatisfy_query_iff _ _).2 fun x hx => by cases hx)
  · exact (allQueriesSatisfy_query_iff _ _).2 fun x hx => by cases hx

end BonsaiProof.Compression
