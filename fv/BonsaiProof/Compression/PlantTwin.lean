import BonsaiProof.Compression.PlantMemo
import BonsaiProof.Compression.SibTwin

/-!
# The twin of the SM-TCR experiments of `plantRed` with a compression oracle

The first stage samples the public seed and the two tables of `game3` and evaluates the honest
structure of every position (`allStructure`) with honest hash queries, keeping the trace. The
second stage is the recorded second stage of `game3`, with the calls of a class (the calls of H,
or of F at the FORS leaves) answered from that trace (`memoM`). So the second stage makes no
honest hash of the class, and under a table it is the second stage of `game3`.

- `PFirst`, `plantFirst`, `rootM`, `sgnM`, `plantStage`, `plantTwin`: the twin.
- `simulateQ_evalAt_plantFirst`: under a table the first stage is the trace of `allStructure`
  under the deterministic signer's family.
- `simulateQ_evalAt_recd_plantStage`: under a table, with that trace, the recorded second stage is
  the recorded second stage of `game3`.
-/

open OracleSpec OracleComp ENNReal

namespace BonsaiProof.Compression

open BonsaiSpec BonsaiSpec.Scheme BonsaiSpec.Concrete.Blake2 BonsaiSpec.Security
  BonsaiSpec.Security.Compression BonsaiSpec.Security.Notions BonsaiProof.Scheme
  BonsaiProof.StandardModel BonsaiProof.ROM

/-! ## The twin -/

/-- The result of the first stage: the public seed, the two tables and the trace of the honest
structure. -/
abbrev PFirst := Node × (Address → Node) × (Address → Vector UInt8 64) × Array Scheme.Query

/-- **The first stage of the twin.** -/
noncomputable def plantFirst (mode : Mode) : OracleComp xSpec PFirst := do
  let S ← liftM ($ᵗ Node : ProbComp Node)
  let sec ← liftM ($ᵗ (Address → Node) : ProbComp (Address → Node))
  let sib ← liftM ($ᵗ (Address → Vector UInt8 64) : ProbComp (Address → Vector UInt8 64))
  let z ← (allStructure (hkX S sec sib).logging (seeds0 mode S)).run #[]
  pure (S, sec, sib, z.2)

/-- The root of the second stage, over the memo. -/
noncomputable def rootM (cls : Point → Bool) (mode : Mode) (a : PFirst) : OracleComp xSpec Node :=
  xmssRoot (memoM cls a.2.2.2 (hkX a.1 a.2.1 a.2.2.1)) (seeds0 mode a.1) 2 0

/-- The signing oracle of the second stage, over the memo. -/
noncomputable def sgnM (cls : Point → Bool) (mode : Mode) (a : PFirst) (root : Node) (M : Bytes) :
    StateT prfSpec.QueryCache (OracleComp xSpec) (Option Bytes) :=
  (·.map Signature.encode) <$> signMsg (memoM cls a.2.2.2 (hashes3X a.1 a.2.1 a.2.2.1))
    (keyOf (seeds0 mode a.1) root) M

/-- **The second stage of the twin.** -/
noncomputable def plantStage (cls : Point → Bool) (mode : Mode)
    (A : Security.Compression.Adversary) (a : PFirst) : OracleComp xSpec Stage2Out :=
  stage2 (rootM cls mode a) (sgnM cls mode a) mode A a.1

/-- **The twin.** -/
noncomputable def plantTwin (cls : Point → Bool) (mode : Mode)
    (A : Security.Compression.Adversary) : OracleComp xSpec (PFirst × (Stage2Out × RecL)) :=
  plantFirst mode >>= fun a => (fun b => (a, b)) <$> recd (plantStage cls mode A a)

/-! ## No direct compression in the root and the signer -/

theorem direct_memoX (cls : Point → Bool) (tr : Array Scheme.Query) (S : Node)
    (sec : Address → Node) (sib : Address → Vector UInt8 64) (p : Point) :
    direct.B 0 ((memoM cls tr (hkX S sec sib)).query p) := by
  unfold memoM
  dsimp only
  split
  · exact direct.pure' _
  · exact direct.hkX (fun p _ => direct_hashesX p) S sec sib (okRoles_true S) p trivial

theorem direct_rootM (cls : Point → Bool) (mode : Mode) (a : PFirst) :
    IsQueryBoundP (rootM cls mode a) (isDirect · = true) 0 :=
  direct.natural ⟨fun F H => map_xmssRoot F H (seeds0 mode a.1) 2 0⟩ _
    (direct_memoX cls a.2.2.2 a.1 a.2.1 a.2.2.1)

theorem direct_sgnM (cls : Point → Bool) (mode : Mode) (a : PFirst) (root : Node) (M : Bytes)
    (s : prfSpec.QueryCache) :
    IsQueryBoundP ((sgnM cls mode a root M).run s) (isDirect · = true) 0 := by
  have hq : ∀ p, (direct.stateT prfSpec.QueryCache).B 0
      ((memoM cls a.2.2.2 (hashes3X a.1 a.2.1 a.2.2.1)).query p) := fun p => by
    unfold memoM
    dsimp only
    split
    · exact (direct.stateT _).pure' _
    · exact direct.hashes3X (Ok := fun _ => True) (fun p _ => direct_hashesX p)
        (fun x => direct_liftM x) a.1 a.2.1 a.2.2.1 p trivial
  exact (direct.stateT prfSpec.QueryCache).map _ ((direct.stateT prfSpec.QueryCache).natural
    ⟨fun F H => map_signMsg F H (keyOf (seeds0 mode a.1) root) M⟩ _ hq) s

/-! ## Under a table -/

section Table

variable (g : Table) (mode : Mode) (A : Security.Compression.Adversary)

/-- The trace of the honest structure of every position under a table. -/
noncomputable abbrev trOf (S : Node) (sec : Address → Node) (sib : Address → Vector UInt8 64) :
    Array Scheme.Query :=
  trace (allStructure (hk (hashesAt g) S sec sib).logging (seeds0 mode S))

theorem memoM_lifted {m : Type → Type} [Monad m] [LawfulMonad m] (cls : Point → Bool)
    (tr : Array Scheme.Query) (H : Hashes Id) :
    memoM cls tr (lifted H : Hashes m) = lifted (memoM cls tr H) := by
  rw [lifted, lifted, memoM_map]

theorem simulateQ_evalAt_allStructure (S : Node) (sec : Address → Node)
    (sib : Address → Vector UInt8 64) :
    simulateQ (evalAt g) ((allStructure (hkX S sec sib).logging (seeds0 mode S)).run #[]) =
      pure ((allStructure (hk (hashesAt g) S sec sib).logging (seeds0 mode S)).run #[]).run := by
  have h1 : StateT.mapHom (simulateQ' (evalAt g))
      (allStructure (hkX S sec sib).logging (seeds0 mode S)) =
      allStructure (lifted (hk (hashesAt g) S sec sib) : Hashes ProbComp).logging
        (seeds0 mode S) := by
    rw [map_allStructure, logging_map, hkX_map]
  have h2 : StateT.mapHom (MonadHom.pure ProbComp)
      (allStructure (hk (hashesAt g) S sec sib).logging (seeds0 mode S)) =
      allStructure (lifted (hk (hashesAt g) S sec sib) : Hashes ProbComp).logging
        (seeds0 mode S) := by
    rw [map_allStructure, logging_map]
    rfl
  exact congrArg (fun x : StateT (Array Scheme.Query) ProbComp Unit => x.run #[]) (h1.trans h2.symm)

/-- **The first stage under a table.** -/
theorem simulateQ_evalAt_plantFirst :
    simulateQ (evalAt g) (plantFirst mode) = (do
      let S ← ($ᵗ Node : ProbComp Node)
      let sec ← ($ᵗ (Address → Node) : ProbComp _)
      let sib ← ($ᵗ (Address → Vector UInt8 64) : ProbComp _)
      pure ((S, sec, sib, trOf g mode S sec sib) : PFirst)) := by
  unfold plantFirst
  simp only [simulateQ_bind, simulateQ_evalAt_liftM, simulateQ_evalAt_allStructure,
    simulateQ_pure, pure_bind]
  rfl

variable {cls : Point → Bool}
  (hT : ∀ p, cls p = true → ∃ c : Call, p = c.point ∧ IsTweaked c)
  (hE : ∀ (S : Node) (sec : Address → Node) (sib : Address → Vector UInt8 64) (c : Call),
    cls c.point = true → HonestCall (hk (hashesAt g) S sec sib) (seeds0 mode S) c →
      Evaluated (trOf g mode S sec sib) c)
include hT hE

/-- The root of the second stage under a table is the root of `game3`. -/
theorem simulateQ_evalAt_rootM (S : Node) (sec : Address → Node)
    (sib : Address → Vector UInt8 64) :
    simulateQ (evalAt g) (rootM cls mode (S, sec, sib, trOf g mode S sec sib)) =
      pure (root3 g mode S sec sib) := by
  rw [rootM, ← simulateQ'_apply, map_xmssRoot, memoM_map, hkX_map, memoM_lifted, lifted,
    ← map_xmssRoot]
  change pure (xmssRoot (memoM cls (trOf g mode S sec sib) (hk (hashesAt g) S sec sib))
    (seeds0 mode S) 2 0).run = _
  rw [xmssRoot_memo _ _ cls hT (hE S sec sib)]

/-- The signing oracle of the second stage under a table is that of `game3`. -/
theorem evalS_sgnM (S : Node) (sec : Address → Node) (sib : Address → Vector UInt8 64)
    (root : Node) (M : Bytes) :
    evalS g prfSpec.QueryCache (sgnM cls mode (S, sec, sib, trOf g mode S sec sib) root M) =
      (·.map Signature.encode) <$> signMsg (hashes3 (hashesAt g) S sec sib)
        (keyOf (seeds0 mode S) root) M := by
  rw [sgnM, MonadHom.mmap_map, map_signMsg, memoM_map, hashes3X_map]
  exact congrArg _ (signMsg_memo (hashesAt g) S sec sib hT (keyOf (seeds0 mode S) root) rfl
    (hE S sec sib) M)

/-- **The recorded second stage under a table** is the recorded second stage of `game3`. -/
theorem simulateQ_evalAt_recd_plantStage (S : Node) (sec : Address → Node)
    (sib : Address → Vector UInt8 64) :
    simulateQ (evalAt g) (recd (plantStage cls mode A (S, sec, sib, trOf g mode S sec sib))) =
      simulateQ (evalAt g) (recd (g3Stage mode A sec sib S)) := by
  rw [plantStage, simulateQ_evalAt_recd_stage2 g (direct_rootM cls mode _) (direct_sgnM cls mode _)
      mode A S (simulateQ_evalAt_rootM g mode hT hE S sec sib)
      (evalS_sgnM g mode hT hE S sec sib _),
    g3Stage, simulateQ_evalAt_recd_stage2 g (direct_root3X mode S sec sib)
      (direct_sgn3X mode S sec sib) mode A S (simulateQ_evalAt_root3X g mode S sec sib)
      (evalS_sgn3X g mode S sec sib _)]

end Table

/-! ## The class of the member H and the honest hashes of the second stage -/

/-- **The class of the member H**: the final compressions of BLAKE2s with the counter 126 whose
block is that of an address and two nodes. -/
noncomputable def hShape : Security.Compression.Query → Bool
  | .blake2s x => x.f && decide (x.t = counter 126) &&
      @decide (∃ (A : Address) (L R : Node), x.m = hBlock A L R) (Classical.propDecidable _)
  | .blake2b _ => false

theorem hShape_blake2b (y : Input UInt64) : hShape (.blake2b y) = false := rfl

theorem hShape_of_not_final {x : Input UInt32} (h : x.f = false) : hShape (.blake2s x) = false := by
  simp [hShape, h]

theorem hShape_of_counter_ne {x : Input UInt32} (h : x.t ≠ counter 126) :
    hShape (.blake2s x) = false := by
  simp [hShape, h]

theorem hShape_hBlock (cv : Vector UInt32 8) (A : Address) (L R : Node) :
    hShape (.blake2s ⟨cv, hBlock A L R, counter 126, true⟩) = true := by
  unfold hShape
  rw [Bool.and_eq_true, Bool.and_eq_true]
  exact ⟨⟨rfl, decide_eq_true rfl⟩, @decide_eq_true _ (Classical.propDecidable _) ⟨A, L, R, rfl⟩⟩

theorem safePtH_F (S : Node) (A : Address) (X : Node) : SafePt hShape (Call.F S A X).point := by
  change AllQueriesSatisfy (tagged true ((Hashes.compression :
    Hashes (OracleComp Security.Compression.gameSpec)).F S A X)) _
  rw [F_compression]
  exact safe_two _ _ _ (hShape_of_not_final rfl) fun h => hShape_of_counter_ne counter_106_ne_126

theorem safePtH_G (S : Node) (A : Address) (V : Node) (c : UInt32) :
    SafePt hShape (Call.G S A V c).point := by
  change AllQueriesSatisfy (tagged true ((Hashes.compression :
    Hashes (OracleComp Security.Compression.gameSpec)).G S A V c)) _
  rw [G_compression]
  exact safe_two _ _ _ (hShape_of_not_final rfl) fun h => hShape_of_counter_ne counter_66_ne_126

/-- A call that is not of H is outside the class `clsH`. -/
theorem clsH_of_ne {c : Call} (hc : ∀ S A L R, c ≠ .H S A L R) : clsH c.point = false := by
  cases h : clsH c.point
  · rfl
  · obtain ⟨c', e, S, A, L, R, rfl⟩ := @of_decide_eq_true _ (Classical.propDecidable _) h
    exact absurd (Encodings.point_injective e) (hc S A L R)

theorem clsH_H (S : Node) (A : Address) (L R : Node) : clsH (Call.H S A L R).point = true :=
  @decide_eq_true _ (Classical.propDecidable _) ⟨_, rfl, S, A, L, R, rfl⟩

theorem safe_memoX (tr : Array Scheme.Query) (S : Node) (sec : Address → Node)
    (sib : Address → Vector UInt8 64) (p : Point) (hp : clsH p = false → SafePt hShape p) :
    (safe hShape).B 0 ((memoM clsH tr (hkX S sec sib)).query p) := by
  cases h : clsH p
  · rw [memoM_query_of_false _ _ h]
    exact safe_hkX hShape_blake2b S sec sib p (hp h)
  · rw [memoM_query_of_true _ _ h]
    exact (safe _).pure' _

theorem safe_memo3X (tr : Array Scheme.Query) (S : Node) (sec : Address → Node)
    (sib : Address → Vector UInt8 64) (p : Point) (hp : clsH p = false → SafePt hShape p) :
    ((safe hShape).stateT prfSpec.QueryCache).B 0
      ((memoM clsH tr (hashes3X S sec sib)).query p) := by
  cases h : clsH p
  · rw [memoM_query_of_false _ _ h]
    exact (safe _).hashes3X (fun _ hp => safe_honQ hp) (fun x => safe_liftM x) S sec sib p (hp h)
  · rw [memoM_query_of_true _ _ h]
    exact ((safe _).stateT _).pure' _

theorem safePtH_blake2b (p : Point) (hp : ∀ person input, p ≠ .blake2s person input) :
    SafePt hShape p := safePt_blake2b hShape_blake2b p hp

/-- The memo over the deterministic signer's family costs nothing in the class. -/
theorem callsS_memoX (tr : Array Scheme.Query) (mode : Mode) (S : Node) (sec : Address → Node)
    (sib : Address → Vector UInt8 64) :
    CallsS (safeC hShape) (memoM clsH tr (hkX S sec sib)) (seeds0 mode S) (fun _ => False) where
  roleF A X := safeC_of_safe (safe_memoX tr S sec sib _ fun _ => safePtH_F S A X)
  roleG A V c := safeC_of_safe (safe_memoX tr S sec sib _ fun _ => safePtH_G S A V c)
  roleH A L R _ := safeC_of_safe (safe_memoX tr S sec sib _ fun h => by
    rw [clsH_H] at h
    cases h)
  roleT A X := (safeC _).map (safeC_of_safe (safe_memoX tr S sec sib _ fun _ =>
    safePtH_blake2b _ fun _ _ e => by cases e)) fun _ _ => trivial
  roleI R pk M := safeC_of_safe (safe_memoX tr S sec sib _ fun _ =>
    safePtH_blake2b _ fun _ _ e => by cases e)
  roleD R d := safeC_of_safe (safe_memoX tr S sec sib _ fun _ =>
    safePtH_blake2b _ fun _ _ e => by cases e)
  sibling A := (safeC _).map (safeC_of_safe (safe_memoX tr S sec sib _ fun _ =>
    safePtH_blake2b _ fun _ _ e => by cases e)) fun _ _ => trivial
  randomizer M c := (safeC _).map (safeC_of_safe (safe_memoX tr S sec sib _ fun _ =>
    safePtH_blake2b _ fun _ _ e => by cases e)) fun _ _ => trivial
  treeNode _ _ _ _ _ _ := id
  forsNode _ _ _ := id

/-- The memo over the signer's family of `game3` costs nothing in the class. -/
theorem callsS_memo3X (tr : Array Scheme.Query) (mode : Mode) (S : Node) (sec : Address → Node)
    (sib : Address → Vector UInt8 64) :
    CallsS ((safeC hShape).stateT (σ := prfSpec.QueryCache)) (memoM clsH tr (hashes3X S sec sib))
      (seeds0 mode S) (fun _ => False) := by
  have hq : ∀ p, (clsH p = false → SafePt hShape p) →
      ((safeC hShape).stateT (σ := prfSpec.QueryCache)).J 0
        ((memoM clsH tr (hashes3X S sec sib)).query p) fun _ => True := fun p hp =>
    safeCS_of_safe (safe_memo3X tr S sec sib p hp)
  have hB : ∀ p : Point, (∀ person input, p ≠ .blake2s person input) →
      clsH p = false → SafePt hShape p := fun p hp _ => safePtH_blake2b p hp
  exact
    { roleF := fun A X => hq _ fun _ => safePtH_F S A X
      roleG := fun A V c => hq _ fun _ => safePtH_G S A V c
      roleH := fun A L R _ => hq _ fun h => by
        rw [clsH_H] at h
        cases h
      roleT := fun A X => ((safeC hShape).stateT (σ := prfSpec.QueryCache)).map (hq _ (hB _ fun _ _ e => by cases e))
        fun _ _ => trivial
      roleI := fun R pk M => hq _ (hB _ fun _ _ e => by cases e)
      roleD := fun R d => hq _ (hB _ fun _ _ e => by cases e)
      sibling := fun A => ((safeC hShape).stateT (σ := prfSpec.QueryCache)).map (hq _ (hB _ fun _ _ e => by cases e))
        fun _ _ => trivial
      randomizer := fun M c => ((safeC hShape).stateT (σ := prfSpec.QueryCache)).map (hq _ (hB _ fun _ _ e => by cases e))
        fun _ _ => trivial
      treeNode := fun _ _ _ _ _ _ => id
      forsNode := fun _ _ _ => id }

/-- **The honest hashes of the second stage of the twin make no compression of the class.** -/
theorem safe_plantStage (mode : Mode) (A : Security.Compression.Adversary) (a : PFirst) :
    AllQueriesSatisfy (plantStage clsH mode A a) (SafeX hShape) := by
  change (safe hShape).B 0 (plantStage clsH mode A a)
  unfold plantStage stage2
  refine (safe _).zero_bind (safe_of_safeC (costS_xmssRoot (callsS_memoX a.2.2.2 mode a.1 a.2.1
    a.2.2.1) 2 0)) fun root => ?_
  refine (safe _).zero_bind (((safe _).stateT prfSpec.QueryCache).forgeRunC_zero _ _ _
    (fun t => (safe _).stateT_liftM (safe_unifX t))
    (fun x => (safe _).stateT_liftM (safe_compX x))
    (fun M => ((safe _).stateT _).map _ (safe_of_safeCS
      (costS_signMsg (callsS_memo3X a.2.2.2 mode a.1 a.2.1 a.2.2.1)
        (keyOf (seeds0 mode a.1) root) rfl M))) _ A ∅) fun z => ?_
  exact (safe _).zero_bind (safe_verifyLog _ _ _) fun _ => (safe _).pure' _

end BonsaiProof.Compression
