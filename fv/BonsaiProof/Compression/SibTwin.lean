import BonsaiProof.Compression.SibSafe
import BonsaiProof.Compression.G3Count
import BonsaiProof.Compression.FBlock

/-!
# `game3` split after the tables, and the deterministic signer's family

- `G3First`, `g3First`, `g3Second`, `sibTwin`, `g3O_eq_sibTwin`: `game3` with its recorded second
  stage, split after the public seed and the two tables.
- `classCount_map`, `classCount_sibTwin_le`: the class count of the split is at most the recorded
  count of `game3`.
- `agreeOn_hk_forged`, `agreeOn_hk_digit`, `treeParentFn_hk`, `treeChildren_hk`: the
  deterministic signer's family and the hash family give the same forged calls.
- `root3`, `run3`, `simulateQ_evalAt_g3Stage`, `seedsRun_hashes3_run`, `x3`, `out3x`,
  `game3_eq_x3`: the second stage and the run of `game3` under a table, as functions of one run of
  the adversary.
-/

open OracleSpec OracleComp ENNReal

namespace BonsaiProof.Compression

open BonsaiSpec BonsaiSpec.Scheme BonsaiSpec.Concrete.Blake2 BonsaiSpec.Security
  BonsaiSpec.Security.Compression BonsaiSpec.Security.Notions BonsaiProof.Scheme
  BonsaiProof.StandardModel BonsaiProof.StandardModel.Sib BonsaiProof.ROM

/-! ## The split of `game3` after the tables -/

/-- The result of the first stage: the public seed and the two tables. -/
abbrev G3First := Node × (Address → Node) × (Address → Vector UInt8 64)

/-- **The first stage of the split**: the public seed, the honest hash under it, and the two
tables. -/
noncomputable def g3First : OracleComp xSpec G3First := do
  let S ← liftM ($ᵗ Node : ProbComp Node)
  let _ ← probe S
  let sec ← liftM ($ᵗ (Address → Node) : ProbComp (Address → Node))
  let sib ← liftM ($ᵗ (Address → Vector UInt8 64) : ProbComp (Address → Vector UInt8 64))
  pure (S, sec, sib)

/-- **The second stage of the split**: the recorded second stage of `game3`. -/
noncomputable def g3Second (mode : Mode) (A : Security.Compression.Adversary) (a : G3First) :
    OracleComp xSpec (Stage2Out × RecL) :=
  recd (g3Stage mode A a.2.1 a.2.2 a.1)

/-- **`game3` split after the tables.** -/
noncomputable def sibTwin (mode : Mode) (A : Security.Compression.Adversary) :
    OracleComp xSpec (G3First × (Stage2Out × RecL)) :=
  g3First >>= fun a => (fun b => (a, b)) <$> g3Second mode A a

theorem g3O_eq_sibTwin (mode : Mode) (A : Security.Compression.Adversary) :
    g3O mode A = Prod.snd <$> sibTwin mode A := by
  unfold g3O sibTwin g3First g3Second
  simp only [bind_assoc, pure_bind, map_bind, Functor.map_map, id_map']

/-! ## The class count -/

/-- The class count of a program does not change under a map of its output. -/
theorem classCount_map {α β : Type} (cls : Security.Compression.Query → Bool) (f : α → β)
    (X : OracleComp xSpec α) : classCount cls (f <$> X) = classCount cls X := by
  rw [classCount, classCount, runO_map, tsum_prEvent_map_mul]

/-- **The class count of the split is at most the recorded count of `game3`.** -/
theorem classCount_sibTwin_le (mode : Mode) (A : Security.Compression.Adversary)
    (cls : Security.Compression.Query → Bool) :
    classCount cls (sibTwin mode A) ≤
      g3CountW mode A (fun x => if cls x = true then 1 else 0) := by
  have e : classCount cls (sibTwin mode A) = classCount cls (g3O mode A) := by
    rw [g3O_eq_sibTwin, classCount_map]
  rw [e, g3CountW, out3, run'_implR_eq, tsum_prEvent_map_mul, classCount]
  refine tsum_prEvent_mul_le_tsum_of_support _ fun z hz => ?_
  rw [freshClassCount_pF, wtSum_ind]
  exact Nat.cast_le.2 (clsCount_g3O_le mode A cls hz)

/-! ## The deterministic signer's family at the forged calls -/

section Agree

variable (H : Hashes Id) (S : Node) (sec : Address → Node) (sib : Address → Vector UInt8 64)

theorem agreeOn_hk_forged (J : UInt32) (indices : Vector ℕ 18) (σ : Signature) :
    AgreeOn H (hk H S sec sib) (ForgedCall H S J indices σ) := fun c hc => by
  cases hc with
  | tree ℓ j => exact hk_roleH H S sec sib _ _ _
  | otsKey ℓ => rfl
  | chain ℓ i s _ _ =>
    exact Wots.hk_chainStep (H := H) (S := S) (secs := sec) (sib := sib) _ _ _ _
  | forsTree t j => exact hk_roleH H S sec sib _ _ _
  | forsLeaf t =>
    exact Wots.hk_F_forsLeaf (H := H) (S := S) (secs := sec) (sib := sib) _ _ _
  | forsRoots => rfl

theorem agreeOn_hk_digit (J : UInt32) (indices : Vector ℕ 18) (σ : Signature) :
    AgreeOn H (hk H S sec sib) (DigitCall H S J indices σ) := fun c hc => by
  obtain ⟨ℓ, rfl⟩ := hc
  exact routed_G H S _ _ _ _ _

theorem treeParentFn_hk (p : Position) : treeParentFn (hk H S sec sib) S p = treeParentFn H S p := by
  funext h i L R
  exact congrArg Id.run (hk_roleH H S sec sib _ L R)

/-- **The children of a forged call of a tree** are the same under the deterministic signer's
family. -/
theorem treeChildren_hk (J : UInt32) (indices : Vector ℕ 18) (σ : Signature) (ℓ : Fin 3)
    (j : Fin (height ℓ)) :
    Forged.treeChildren (hk H S sec sib) S (pathPos J ℓ)
        (Forged.signed (hk H S sec sib) S J indices σ ℓ) (sigLayer σ ℓ) j =
      Forged.treeChildren H S (pathPos J ℓ) (Forged.signed H S J indices σ ℓ) (sigLayer σ ℓ) j := by
  have hf := agreeOn_hk_forged H S sec sib J indices σ
  have hg := agreeOn_hk_digit H S sec sib J indices σ
  have hV := signed_congr hf hg ℓ
  have he := chainEnds_congr hf hg ℓ hV
  have hl : Forged.otsLeaf (hk H S sec sib) S (pathPos J ℓ)
      (Forged.signed (hk H S sec sib) S J indices σ ℓ) (sigLayer σ ℓ) =
      Forged.otsLeaf H S (pathPos J ℓ) (Forged.signed H S J indices σ ℓ) (sigLayer σ ℓ) := by
    unfold Forged.otsLeaf
    rw [he]
    exact congrArg (fun x : Id Digest512 => (first20 <$> x).run) (hf _ (.otsKey ℓ))
  unfold Forged.treeChildren Forged.treeNode
  rw [hl, treeParentFn_hk]

end Agree

/-! ## Under a table -/

section Table

variable (g : Table) (mode : Mode) (A : Security.Compression.Adversary)

/-- The root of the key of `game3` under a table. -/
noncomputable abbrev root3 (S : Node) (sec : Address → Node) (sib : Address → Vector UInt8 64) :
    Node :=
  (xmssRoot (hk (hashesAt g) S sec sib) (seeds0 mode S) 2 0).run

/-- The run of the adversary of T6 for the table against the signer of `game3`. -/
noncomputable abbrev run3 (S : Node) (sec : Address → Node) (sib : Address → Vector UInt8 64) :
    ProbComp (((Bytes × Bytes) × QueryLog signSpec) × prfSpec.QueryCache) :=
  (forgeRun unifS (hashesAt g) (fun M => (·.map Signature.encode) <$>
      signMsg (hashes3 (hashesAt g) S sec sib) (keyOf (seeds0 mode S) (root3 g mode S sec sib)) M)
    (keyOf (seeds0 mode S) (root3 g mode S sec sib)).publicKey.encode (stdAdv g A)).run ∅

/-- **The second stage of `game3` under a table.** -/
theorem simulateQ_evalAt_g3Stage (sec : Address → Node) (sib : Address → Vector UInt8 64)
    (S : Node) :
    simulateQ (evalAt g) (g3Stage mode A sec sib S) =
      (fun z : ((Bytes × Bytes) × QueryLog signSpec) × prfSpec.QueryCache =>
        (root3 g mode S sec sib, z, ((verifyMsg (hashesAt g).logging
          (PublicKey.encode ⟨S, root3 g mode S sec sib⟩) z.1.1.1 z.1.1.2).run #[]).run)) <$>
      run3 g mode A S sec sib := by
  have hrun : simulateQ (evalAt g) ((forgeRunC ⟨fun t => liftM (unifX t)⟩
      ⟨fun x => liftM (compX x)⟩ (sgn3X mode S sec sib (root3 g mode S sec sib))
      (keyOf (seeds0 mode S) (root3 g mode S sec sib)).publicKey.encode A).run ∅) =
      run3 g mode A S sec sib := by
    have h := map_forgeRunC (evalS g prfSpec.QueryCache) ⟨fun t => liftM (unifX t)⟩
      ⟨fun x => liftM (compX x)⟩ (sgn3X mode S sec sib (root3 g mode S sec sib))
      (keyOf (seeds0 mode S) (root3 g mode S sec sib)).publicKey.encode A
    change _ = forgeRunC ⟨fun t => evalS g prfSpec.QueryCache (liftM (unifX t))⟩
      ⟨fun x => evalS g prfSpec.QueryCache (liftM (compX x))⟩ _ _ A at h
    rw [evalS_unif, evalS_comp, funext (evalS_sgn3X g mode S sec sib (root3 g mode S sec sib)),
      ← forgeRun_stdAdv] at h
    exact congrArg (fun x : StateT prfSpec.QueryCache ProbComp _ => x.run ∅) h
  simp only [g3Stage, stage2, simulateQ_bind, simulateQ_evalAt_root3X, pure_bind, simulateQ_pure,
    simulateQ_evalAt_verifyLog, hrun, map_eq_bind_pure_comp, Function.comp_def]

/-- **The run of `game3` under a table** from the run of the adversary. -/
theorem seedsRun_hashes3_run (S : Node) (sec : Address → Node)
    (sib : Address → Vector UInt8 64) :
    (seedsRun unifS (hashesAt g) (hashes3 (hashesAt g) S sec sib) (stdAdv g A)
        (seeds0 mode S)).run ∅ =
      (fun z : ((Bytes × Bytes) × QueryLog signSpec) × prfSpec.QueryCache =>
        ((⟨root3 g mode S sec sib, z.1.1.1, z.1.1.2, z.1.2,
          (verifyMsg (hashesAt g) (PublicKey.encode ⟨S, root3 g mode S sec sib⟩) z.1.1.1
            z.1.1.2).run && !z.1.2.wasQueried z.1.1.1⟩ : Run), z.2)) <$>
      run3 g mode A S sec sib := by
  simp only [seedsRun, xmssRoot_hashes3, StateT.run_bind, StateT.run_pure, pure_bind,
    map_eq_bind_pure_comp, Function.comp_def]
  rfl

/-- The run of the adversary with the public seed and the tables. -/
noncomputable def x3 : ProbComp (Node × (Address → Node) × (Address → Vector UInt8 64) ×
    (((Bytes × Bytes) × QueryLog signSpec) × prfSpec.QueryCache)) := do
  let S ← ($ᵗ Node : ProbComp Node)
  let sec ← ($ᵗ (Address → Node) : ProbComp _)
  let sib ← ($ᵗ (Address → Vector UInt8 64) : ProbComp _)
  let z ← run3 g mode A S sec sib
  pure (S, sec, sib, z)

/-- The outcome of `game3` from the run with the public seed and the tables. -/
noncomputable def out3x (x : Node × (Address → Node) × (Address → Vector UInt8 64) ×
    (((Bytes × Bytes) × QueryLog signSpec) × prfSpec.QueryCache)) : Outcome3 :=
  ⟨x.1, x.2.1, x.2.2.1, ⟨root3 g mode x.1 x.2.1 x.2.2.1, x.2.2.2.1.1.1, x.2.2.2.1.1.2,
    x.2.2.2.1.2, (verifyMsg (hashesAt g) (PublicKey.encode ⟨x.1, root3 g mode x.1 x.2.1 x.2.2.1⟩)
      x.2.2.2.1.1.1 x.2.2.2.1.1.2).run && !x.2.2.2.1.2.wasQueried x.2.2.2.1.1.1⟩, x.2.2.2.2⟩

theorem game3_eq_x3 : game3 (hashesAt g) mode (stdAdv g A) = out3x g mode <$> x3 g mode A := by
  unfold game3 x3
  simp only [seedsRun_hashes3_run, map_bind, bind_map_left, map_pure]
  rfl

end Table

end BonsaiProof.Compression
