import BonsaiProof.Compression.OpenSigner

/-!
# T-openPRE in the compression model: the twin

The twin of the T-openPRE experiments of `redOpen`, as a program over the oracles of the proof
with challenges and openings.

- `recStepO`, `recO`, `recdO`, `fst_run_recO`, `fst_recdO`: a program of the twin with the list
  of its compression queries.
- `stage2O`: the second stage `stage2` with a signer that may open challenges.
- `leafOfYs`, `chalO`, `chals`, `OpenOut`, `openBody`: the twin after the public seed: a
  challenge at every leaf, the tables of the one-time secrets and of the derived siblings, and
  the recorded second stage with the signer `sgnOX`, which reads the FORS leaves from the
  challenges.
- `gameOR`: **the real end**, after an honest hash under the public seed, with the hidden FORS
  secrets a uniform table on the positions of the leaves.
- `WinO`: **the win of the twin**: a challenge that is not opened, whose value is the value of an
  evaluation of F at its leaf in the trace of the verification.
-/

open OracleSpec OracleComp ENNReal

namespace BonsaiProof.Compression

open BonsaiSpec BonsaiSpec.Scheme BonsaiSpec.Concrete.Blake2 BonsaiSpec.Security
  BonsaiSpec.Security.Compression BonsaiSpec.Security.Notions BonsaiProof.Scheme
  BonsaiProof.StandardModel BonsaiProof.StandardModel.Fors BonsaiProof.ROM

/-! ## The recorded compression queries of the twin -/

/-- The recorded compression queries after a query of the twin. -/
def recStepO (t : xoSpec.Domain) (L : RecL) : RecL :=
  match t with
  | .inl t => recStep t L
  | .inr _ => L

/-- The handler that passes every query on and records the compression queries. -/
def recO : QueryImpl xoSpec (StateT RecL (OracleComp xoSpec)) :=
  ⟨fun t => StateT.mk fun L => (fun u => (u, recStepO t L)) <$> liftM (xoSpec.query t)⟩

/-- **A program of the twin with the list of its compression queries.** -/
def recdO {α : Type} (Y : OracleComp xoSpec α) : OracleComp xoSpec (α × RecL) :=
  (simulateQ recO Y).run []

theorem fst_run_recO {α : Type} (Y : OracleComp xoSpec α) (L : RecL) :
    Prod.fst <$> (simulateQ recO Y).run L = Y := by
  induction Y using OracleComp.inductionOn generalizing L with
  | pure a => simp
  | query_bind t k ih =>
    rw [simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
    change (Prod.fst <$> (((fun u => (u, recStepO t L)) <$>
      (liftM (xoSpec.query t) : OracleComp xoSpec _)) >>= _)) = _
    rw [bind_map_left, map_bind]
    exact bind_congr fun u => ih u _

theorem fst_recdO {α : Type} (Y : OracleComp xoSpec α) : Prod.fst <$> recdO Y = Y :=
  fst_run_recO Y []

/-! ## The twin -/

/-- **The second stage of the twin**: as `stage2`, with a signer that may open challenges. -/
noncomputable def stage2O (rootP : OracleComp xSpec Node)
    (sgnP : Node → Bytes → StateT prfSpec.QueryCache (OracleComp xoSpec) (Option Bytes))
    (mode : Mode) (A : Security.Compression.Adversary) (S : Node) :
    OracleComp xoSpec Stage2Out := do
  let root ← liftO rootP
  let z ← (forgeRunC ⟨fun t => liftM (liftO (unifX t))⟩ ⟨fun x => liftM (liftO (compX x))⟩
    (sgnP root) (keyOf (seeds0 mode S) root).publicKey.encode A).run ∅
  let vt ← liftO ((verifyMsg hashesC.logging (PublicKey.encode ⟨S, root⟩) z.1.1.1 z.1.1.2).run #[])
  pure (root, z, vt)

/-- The FORS leaves by address, read from the challenges. -/
noncomputable def leafOfYs (ys : List Node) : Address → Node :=
  fun B => ((leafAddrs.zip ys).lookup B).getD zeroNode

/-- The challenge at the leaf of position `i`. -/
def chalO (i : LIdx) : OracleComp xoSpec Node := liftM (xoSpec.query (.inr (.inl i)))

/-- The challenges at all leaves. -/
noncomputable def chals : OracleComp xoSpec (List Node) := (List.finRange leafAddrs.length).mapM chalO

/-- The output of the twin: the public seed, the challenges, and the second stage with its
recorded compression queries. -/
abbrev OpenOut := Node × List Node × (Stage2Out × RecL)

/-- **The twin of `redOpen`** after the public seed: a challenge at every leaf, the tables of the
one-time secrets and of the derived siblings, and the recorded second stage, whose signer reads
the FORS leaves from the challenges and opens the FORS secrets. -/
noncomputable def openBody (mode : Mode) (A : Security.Compression.Adversary) (S : Node) :
    OracleComp xoSpec OpenOut := do
  let ys ← chals
  let secT ← liftO (liftM ($ᵗ (Address → Node) : ProbComp _))
  let sib ← liftO (liftM ($ᵗ (Address → Vector UInt8 64) : ProbComp _))
  let y ← recdO (stage2O (root3X mode S (otsOnly secT) sib)
    (sgnOX mode S (otsOnly secT) sib (leafOfYs ys)) mode A S)
  pure (S, ys, y)

/-- **The real end of the twin**: the public seed, an honest hash under it, the hidden FORS
secrets, and the twin under `opReal`, with the final marks. -/
noncomputable def gameOR (mode : Mode) (A : Security.Compression.Adversary) :
    OracleComp xSpec (OpenOut × OMarks LIdx) := do
  let S ← liftM ($ᵗ Node : ProbComp Node)
  let _ ← probe S
  let sec ← liftM ($ᵗ (LIdx → Node) : ProbComp _)
  (simulateQ (opReal S sec) (openBody mode A S)).run fun _ => none

/-- **The win of the twin**: a leaf whose challenge is not opened, and an evaluation of F at its
address in the trace of the verification whose value is the challenge. -/
def WinO (o : OpenOut × OMarks LIdx) : Prop :=
  ∃ (j : LIdx) (x' y : Node), o.1.2.1[j.val]? = some y ∧ o.2 j ≠ some true ∧
    lookupF o.1.2.2.1.2.2.2 o.1.1 (leafAddrs.get j) x' = some y

end BonsaiProof.Compression
