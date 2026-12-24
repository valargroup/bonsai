import BonsaiProof.ROM.LabelGames
import BonsaiProof.Scheme.CellsNatural
import BonsaiProof.Scheme.CellsSim
import BonsaiProof.ROM.CellReads

/-!
# The experiment over cell operations

The honest parts of the experiment as programs over hash queries and reads of cells, their
translation into the cell operations of the label games, and the equality of the runs in the
faithful game.

- `cellSpec` has the hash queries and one query per `CellRead`; `cRoot`, `cPre` and
  `cSign` are key generation, the honest structure and signing over it. `cSign` takes a query of
  the signing oracle, a context and a message, and refuses a context of more than 255 bytes
  without a hash query or a read, as `sign` does.
- `embImpl S o tch` translates them into owner-tagged queries: a hash query gets the owner `o`; a
  read of a chain at step `t` touches the cells below `t` and reads the cell at `t`; a read of a
  FORS leaf touches its secret and reads the leaf; a read of a FORS secret reads it, or only
  touches it if `tch` is set (the honest structure drops these values).
- `labBody` is the experiment after the seed derivations over cell operations.
- `simulateQ_faith_labBody`: in the faithful game, `labBody` runs as the experiment does.
- `simulateQ_dropCells_labBody`, `labBody_seed`, `isQueryBoundP_labBody`: `labBody` makes no
  honest query at a point of F except the cell operations, depends on SK.seed only through the
  key that the transcript records, and makes at most `q` hash queries with non-honest owners.
-/

open OracleSpec OracleComp ENNReal

namespace BonsaiProof.ROM

open BonsaiSpec.Scheme BonsaiSpec.Security.Oracle BonsaiSpec.Security.Games BonsaiProof.Scheme
  BonsaiProof.StandardModel
open BonsaiProof.Scheme.Encodings (zeroNode)

/- The list of all positions has `2^32` entries. No proof here evaluates it. -/
attribute [local irreducible] allPositions

/-! ## Programs over hash queries and reads of cells -/

/-- Hash queries and reads of cells. -/
abbrev cellSpec : OracleSpec (Point ⊕ CellRead) := hashSpec + (CellRead →ₒ Node)

/-- The hash functions as queries of `cellSpec`. -/
def cHashes : Hashes (OracleComp cellSpec) :=
  Hashes.ofImpl ⟨fun t => liftM (cellSpec.query (.inl t))⟩

/-- The cells as queries of `cellSpec`. -/
def cCells : Cells (OracleComp cellSpec) where
  chainValue p i t := liftM (cellSpec.query (.inr (.chain p i t)))
  forsSecret p x := liftM (cellSpec.query (.inr (.secret p x)))
  forsLeaf p x := liftM (cellSpec.query (.inr (.leaf p x)))

/-- The root of the top tree over cells. -/
def cRoot (k : Seeds) : OracleComp cellSpec Node := Cells.xmssRoot cHashes cCells k 2 0

/-- The honest structure of all positions over cells. -/
def cPre (k : Seeds) : OracleComp cellSpec Unit :=
  Cells.structureOn cHashes cCells k allPositions

/-- Signing over cells, on a query of the signing oracle: a context and a message. A context of
more than 255 bytes is refused without a hash query or a read. -/
def cSign (sk : SecretKey) (query : Bytes × Bytes) :
    OracleComp cellSpec (Except SignError Signature) :=
  Cells.sign cHashes cCells sk query.1 query.2

/-- The hash functions of a handler of `cellSpec`. -/
def hashesOf {n : Type → Type} (G : QueryImpl cellSpec n) : Hashes n :=
  Hashes.ofImpl ⟨fun t => G (.inl t)⟩

/-- The cells of a handler of `cellSpec`. -/
def cellsOf {n : Type → Type} (G : QueryImpl cellSpec n) : Cells n where
  chainValue p i t := G (.inr (.chain p i t))
  forsSecret p x := G (.inr (.secret p x))
  forsLeaf p x := G (.inr (.leaf p x))

section Simulate

variable {n : Type → Type} [Monad n] [LawfulMonad n] (G : QueryImpl cellSpec n)

theorem cHashes_map : cHashes.map (simulateQ' G) = hashesOf G := by
  simp only [Hashes.map, cHashes, hashesOf, Hashes.ofImpl]
  exact congrArg Hashes.mk (funext fun _ => simulateQ_spec_query G (.inl _))

theorem cCells_map : cCells.map (simulateQ' G) = cellsOf G := by
  simp only [Cells.map, cCells, cellsOf]
  congr 1 <;> (repeat (refine funext fun _ => ?_)) <;> exact simulateQ_spec_query G (.inr _)

theorem simulateQ_cRoot (k : Seeds) :
    simulateQ G (cRoot k) = Cells.xmssRoot (hashesOf G) (cellsOf G) k 2 0 := by
  have h := map_cells_xmssRoot (simulateQ' G) cHashes cCells k 2 0
  rwa [cHashes_map, cCells_map] at h

theorem simulateQ_cPre (k : Seeds) :
    simulateQ G (cPre k) = Cells.structureOn (hashesOf G) (cellsOf G) k allPositions := by
  have h := map_cells_structureOn (simulateQ' G) cHashes cCells k allPositions
  rwa [cHashes_map, cCells_map] at h

theorem simulateQ_cSign (sk : SecretKey) (query : Bytes × Bytes) :
    simulateQ G (cSign sk query) = Cells.sign (hashesOf G) (cellsOf G) sk query.1 query.2 := by
  have h := map_cells_sign (simulateQ' G) cHashes cCells sk query.1 query.2
  rwa [cHashes_map, cCells_map] at h

end Simulate

/-! ## The translation into cell operations -/

/-- A payload other than the zero node. -/
def touchNode : Node := Vector.replicate 20 1

theorem touchNode_ne : touchNode ≠ zeroNode := by decide

/-- The query that reads the cell at `A`. -/
def readQ (S : Node) (A : Address) : OracleComp ownedGameSpec Node :=
  ofOut (fBytes S A zeroNode) <$>
    liftM (ownedGameSpec.query
      (.inr (Owner.post, .blake2s noPersonalization (fBytes S A zeroNode))))

/-- The query that touches the cell at `A`. -/
def touchQ (S : Node) (A : Address) : OracleComp ownedGameSpec Unit :=
  (fun _ => ()) <$>
    (liftM (ownedGameSpec.query
        (.inr (Owner.post, .blake2s noPersonalization (fBytes S A touchNode)))) :
      OracleComp ownedGameSpec _)

/-- Touches the cells of chain `i` at the steps below `t`. -/
def touchUpTo (S : Node) (p : Position) (i : ℕ) : ℕ → OracleComp ownedGameSpec Unit
  | 0 => pure ()
  | t + 1 => touchUpTo S p i t >>= fun _ => touchQ S (chainCell p i t)

/-- The cell operations of a read. -/
def cellQ (S : Node) (tch : Bool) : CellRead → OracleComp ownedGameSpec Node
  | .chain p i t => touchUpTo S p i t >>= fun _ => readQ S (chainCell p i t)
  | .secret p x =>
    if tch then (fun _ => zeroNode) <$> touchQ S (p.forsSecret x) else readQ S (p.forsSecret x)
  | .leaf p x => touchQ S (p.forsSecret x) >>= fun _ => readQ S (p.forsNode 0 x)

/-- **The translation** of the programs over `cellSpec` into the owner-tagged queries of the
experiment: hash queries get the owner `o`, and reads become cell operations. -/
def embImpl (S : Node) (o : Owner) (tch : Bool) :
    QueryImpl cellSpec (OracleComp ownedGameSpec) :=
  ⟨fun
    | .inl t => liftM (ownedGameSpec.query (.inr (o, t)))
    | .inr r => cellQ S tch r⟩

theorem embImpl_inl (S : Node) (o : Owner) (tch : Bool) (t : Point) :
    embImpl S o tch (.inl t) = liftM (ownedGameSpec.query (.inr (o, t))) := rfl

theorem embImpl_inr (S : Node) (o : Owner) (tch : Bool) (r : CellRead) :
    embImpl S o tch (.inr r) = cellQ S tch r := rfl

/-- The signing key with the given parts. -/
def mkKey (mode : Mode) (S s prf root : Node) : SecretKey :=
  { mode, S, skSeed := s, skPrf := prf, root }

/-- **The experiment after the seed derivations, over cell operations.** -/
def labBody (mode : Mode) (A : Adversary) (Kl : Vector UInt8 40) (S s prf : Node) :
    OracleComp ownedGameSpec Transcript :=
  simulateQ (embImpl S .keyGen false) (cRoot { mode, S, skSeed := s, skPrf := prf }) >>= fun root =>
    bodyAfter
      (simulateQ (embImpl S .pre true) (cPre { mode, S, skSeed := s, skPrf := prf }))
      (fun query => (·.map Signature.encode) <$>
        simulateQ (embImpl S .sign false) (cSign (mkKey mode S s prf root) query))
      A Kl S (mkKey mode S s prf root).publicKey (mkKey mode S s prf root)

/-! ## Congruence of the part after key generation -/

/-- The run of the tagged adversary under a handler depends on the signing oracle only through
its runs. -/
theorem simulateQ_adversary_congr {n : Type → Type} [Monad n] [LawfulMonad n]
    (G : QueryImpl ownedGameSpec n)
    {sgn sgn' : Bytes × Bytes → OracleComp ownedGameSpec (Except SignError Bytes)}
    (h : ∀ M, simulateQ G (sgn M) = simulateQ G (sgn' M)) {α : Type}
    (oa : OracleComp (ownedGameSpec + signSpec) α) :
    simulateQ G (runWithLoggedOracle ⟨sgn⟩ oa) = simulateQ G (runWithLoggedOracle ⟨sgn'⟩ oa) := by
  rw [runWithLoggedOracle_def, runWithLoggedOracle_def, QueryImpl.simulateQ_writerTMapBase_run,
    QueryImpl.simulateQ_writerTMapBase_run]
  congr 2
  ext t : 1
  apply WriterT.ext
  rcases t with t | M
  · simp
  · simp [h M]

theorem simulateQ_bodyAfter_congr {n : Type → Type} [Monad n] [LawfulMonad n]
    (G : QueryImpl ownedGameSpec n) {pre pre' : OracleComp ownedGameSpec Unit}
    {sgn sgn' : Bytes × Bytes → OracleComp ownedGameSpec (Except SignError Bytes)}
    (hpre : simulateQ G pre = simulateQ G pre')
    (h : ∀ M, simulateQ G (sgn M) = simulateQ G (sgn' M)) (A : Adversary)
    (Kl : Vector UInt8 40) (S : Node) (pk : PublicKey) (sk : SecretKey) :
    simulateQ G (bodyAfter pre sgn A Kl S pk sk) =
      simulateQ G (bodyAfter pre' sgn' A Kl S pk sk) := by
  simp only [bodyAfter, simulateQ_bind, hpre, simulateQ_adversary_congr G h]

/-- A rewriting that fixes the non-honest queries acts on the two honest parts. -/
theorem FixesOthers.simulateQ_bodyAfter {Φ : QueryImpl ownedGameSpec (OracleComp ownedGameSpec)}
    (hΦ : FixesOthers Φ) (pre : OracleComp ownedGameSpec Unit)
    (sgn : Bytes × Bytes → OracleComp ownedGameSpec (Except SignError Bytes)) (A : Adversary)
    (Kl : Vector UInt8 40) (S : Node) (pk : PublicKey) (sk : SecretKey) :
    simulateQ Φ (bodyAfter pre sgn A Kl S pk sk) =
      bodyAfter (simulateQ Φ pre) (fun M => simulateQ Φ (sgn M)) A Kl S pk sk := by
  simp only [bodyAfter, simulateQ_bind, simulateQ_pure, hΦ.simulateQ_adversary,
    hΦ.simulateQ_tagged (o := Owner.verify) rfl]

/-! ## The chain lemma: cells in the faithful game -/

section Faith

variable (S s : Node)

/-- A draw of a label, on the state of the faithful game. -/
def drawL (A : Address) : StateT (LState Unit) ProbComp Node :=
  StateT.mk fun st => (fun z => (z.1, (z.2, st.2))) <$> (drawOp A).run st.1

theorem drawL_run (A : Address) (st : LState Unit) :
    (drawL A).run st = (fun z => (z.1, (z.2, st.2))) <$> (drawOp A).run st.1 := rfl

theorem simulateQ_faith_readQ (A : Address) :
    simulateQ (labImpl S (faithOps s)) (readQ S A) = drawL A := by
  refine StateT.ext fun st => ?_
  rw [readQ, simulateQ_map, simulateQ_spec_query, StateT.run_map, labImpl_run_inr,
    labStep_cell_post_read, qlogStep_of_honest rfl, StateT.run_map, Functor.map_map,
    Functor.map_map]
  rfl

theorem simulateQ_faith_touchQ (A : Address) :
    simulateQ (labImpl S (faithOps s)) (touchQ S A) = (fun _ => ()) <$> drawL A := by
  refine StateT.ext fun st => ?_
  rw [touchQ, simulateQ_map, simulateQ_spec_query, StateT.run_map, labImpl_run_inr,
    labStep_cell_post_touch S _ A touchNode_ne, qlogStep_of_honest rfl]
  simp only [faithOps, StateT.run_map, Functor.map_map, drawL_run]

/-- In the faithful game, a call of F by an honest owner with the honest payload draws the
label. -/
theorem faith_F_run {o : Owner} (ho : o.honest = true) (hp : o ≠ .post) {A : Address} {X : Node}
    {st : LState Unit} (hE : Expected s st.1.2.1 A X) :
    (((ownedHashes o).map (simulateQ' (labImpl S (faithOps s)))).F S A X).run st =
      (drawL A).run st := by
  have h1 : ((ownedHashes o).map (simulateQ' (labImpl S (faithOps s)))).F S A X =
      labImpl S (faithOps s) (.inr (o, .blake2s noPersonalization (fBytes S A X))) :=
    simulateQ_spec_query (labImpl S (faithOps s))
      (.inr (o, .blake2s noPersonalization (fBytes S A X)))
  have hrun : ((faithOps s).cls o A X (fBytes S A X)).run st.1 =
      (toOut (fBytes S A X) <$> drawOp A).run st.1 := by
    simp only [faithOps, StateT.run_mk, hE, ↓reduceIte]
  refine (congrArg (fun x => StateT.run x st) h1).trans
    ((labImpl_run_inr S (faithOps s) o (.blake2s noPersonalization (fBytes S A X)) st).trans ?_)
  rw [labStep_cell S _ hp, hrun, qlogStep_of_honest ho, StateT.run_map, Functor.map_map,
    drawL_run]
  rfl

/-- Two continuations that agree on the reachable outputs give the same computation. -/
theorem bind_congr_support {ι : Type} {spec : OracleSpec.{0, 0} ι} {α β : Type}
    (oa : OracleComp spec α)
    {f g : α → OracleComp spec β} (h : ∀ a ∈ support oa, f a = g a) : oa >>= f = oa >>= g := by
  induction oa using OracleComp.inductionOn with
  | pure a => simpa only [pure_bind] using h a (by simp)
  | query_bind t k ih =>
    rw [bind_assoc, bind_assoc]
    exact bind_congr fun u => ih u fun a ha =>
      h a ((mem_support_bind_iff _ _ _).2 ⟨u, by simp, ha⟩)

/-- After a computation that leaves the cell at `c` drawn with its result, the call of F at a
child of `c` with that result draws the label of the child. -/
theorem faith_bind_F {o : Owner} (ho : o.honest = true) (hp : o ≠ .post) {A c : Address}
    (hc : par A = some c) (x : StateT (LState Unit) ProbComp Node)
    (hx : ∀ st, ∀ z ∈ support (x.run st), z.2.1.2.1 c = some z.1) :
    (x >>= fun v => ((ownedHashes o).map (simulateQ' (labImpl S (faithOps s)))).F S A v) =
      x >>= fun _ => drawL A := by
  refine StateT.ext fun st => ?_
  rw [StateT.run_bind, StateT.run_bind]
  exact bind_congr_support _ fun z hz =>
    faith_F_run S s ho hp (Linked.expected ⟨c, hc, hx st z hz⟩)

theorem lab_of_mem_support_drawL {A : Address} {st : LState Unit} {z : Node × LState Unit}
    (hz : z ∈ support ((drawL A).run st)) : z.2.1.2.1 A = some z.1 := by
  rw [drawL_run, support_map] at hz
  obtain ⟨w, hw, rfl⟩ := hz
  exact lab_of_mem_support_drawOp hw

variable {o : Owner} (ho : o.honest = true) (hp : o ≠ .post) (tch : Bool)

/-- The translated programs in the faithful game. -/
abbrev faithEmb (o : Owner) : QueryImpl cellSpec (StateT (LState Unit) ProbComp) :=
  labImpl S (faithOps s) ∘ₛ embImpl S o tch

theorem cellsOf_faith_chain_zero (p : Position) (i : ℕ) :
    (cellsOf (faithEmb S s tch o)).chainValue p i 0 = drawL (chainCell p i 0) := by
  show simulateQ _ (touchUpTo S p i 0 >>= fun _ => readQ S (chainCell p i 0)) = _
  rw [touchUpTo, pure_bind, simulateQ_faith_readQ]

theorem cellsOf_faith_chain_succ (p : Position) (i t : ℕ) :
    (cellsOf (faithEmb S s tch o)).chainValue p i (t + 1) =
      (cellsOf (faithEmb S s tch o)).chainValue p i t >>= fun _ =>
        drawL (chainCell p i (t + 1)) := by
  show simulateQ _ (touchUpTo S p i (t + 1) >>= fun _ => readQ S (chainCell p i (t + 1))) =
    simulateQ _ (touchUpTo S p i t >>= fun _ => readQ S (chainCell p i t)) >>= _
  simp only [touchUpTo, simulateQ_bind, simulateQ_faith_touchQ, simulateQ_faith_readQ,
    bind_assoc, bind_map_left]

/-- A read of a chain cell leaves it drawn with the result. -/
theorem lab_of_mem_support_chain (p : Position) (i t : ℕ) (st : LState Unit) :
    ∀ z ∈ support (((cellsOf (faithEmb S s tch o)).chainValue p i t).run st),
      z.2.1.2.1 (chainCell p i t) = some z.1 := by
  intro z hz
  cases t with
  | zero =>
    rw [cellsOf_faith_chain_zero] at hz
    exact lab_of_mem_support_drawL hz
  | succ t =>
    rw [cellsOf_faith_chain_succ, StateT.run_bind, mem_support_bind_iff] at hz
    obtain ⟨w, -, hz⟩ := hz
    exact lab_of_mem_support_drawL hz

include ho hp

/-- **The chain lemma.** In the faithful game, the chain values of the specification are the
cell operations: touch the cells below step `t`, read the cell at `t`. -/
theorem faith_chainValue (k : Seeds) (hS : k.S = S) (hs : k.skSeed = s) (p : Position) (i : ℕ) :
    ∀ t, t ≤ chainSteps → (cellsOf (faithEmb S s tch o)).chainValue p i t =
      (Cells.ofHashes ((ownedHashes o).map (simulateQ' (labImpl S (faithOps s)))) k).chainValue
        p i t := by
  intro t
  induction t with
  | zero =>
    intro _
    rw [cellsOf_faith_chain_zero, Cells.ofHashes_chainValue_zero, hS, hs]
    refine StateT.ext fun st => ?_
    exact (faith_F_run S s ho hp (expected_iff.mpr (.inr ⟨par_otsSecret p i, rfl⟩))).symm
  | succ t ih =>
    intro ht
    have ht' : t < 2 ^ 32 := lt_of_lt_of_le ht (by decide)
    rw [cellsOf_faith_chain_succ, Cells.ofHashes_chainValue_succ, ← ih (Nat.le_of_succ_le ht), hS]
    exact (faith_bind_F S s ho hp (par_chainCell_succ p i t ht') _
      (lab_of_mem_support_chain S s tch p i t)).symm

/-- In the faithful game, a FORS secret of the specification is a read of its cell. -/
theorem faith_forsSecret (k : Seeds) (hS : k.S = S) (hs : k.skSeed = s) (p : Position) (x : ℕ) :
    (Cells.ofHashes ((ownedHashes o).map (simulateQ' (labImpl S (faithOps s)))) k).forsSecret
      p x = drawL (p.forsSecret x) := by
  rw [Cells.ofHashes_forsSecret, hS, hs]
  refine StateT.ext fun st => ?_
  exact faith_F_run S s ho hp (expected_iff.mpr (.inr ⟨par_forsSecret p x, rfl⟩))

/-- In the faithful game, a FORS leaf of the specification is a touch of its secret and a read of
the leaf. -/
theorem faith_forsLeaf (k : Seeds) (hS : k.S = S) (hs : k.skSeed = s) (p : Position) (x : ℕ) :
    (cellsOf (faithEmb S s tch o)).forsLeaf p x =
      (Cells.ofHashes ((ownedHashes o).map (simulateQ' (labImpl S (faithOps s)))) k).forsLeaf
        p x := by
  rw [Cells.ofHashes_forsLeaf, faith_forsSecret S s ho hp k hS hs, hS,
    faith_bind_F S s ho hp (par_forsNode_zero p x) _ fun st z hz => lab_of_mem_support_drawL hz]
  show simulateQ _ (touchQ S (p.forsSecret x) >>= fun _ => readQ S (p.forsNode 0 x)) = _
  simp only [simulateQ_bind, simulateQ_faith_touchQ, simulateQ_faith_readQ, bind_map_left]

end Faith

theorem hashesOf_compose_emb {n : Type → Type} [Monad n] [LawfulMonad n]
    (G : QueryImpl ownedGameSpec n) (S : Node) (o : Owner) (tch : Bool) :
    hashesOf (G ∘ₛ embImpl S o tch) = (ownedHashes o).map (simulateQ' G) := rfl

/-- **In the faithful game, the experiment over cell operations is the experiment.** -/
theorem simulateQ_faith_labBody (mode : Mode) (A : Adversary) (Kl : Vector UInt8 40)
    (S s prf : Node) :
    simulateQ (labImpl S (faithOps s)) (labBody mode A Kl S s prf) =
      simulateQ (labImpl S (faithOps s))
        (bodyH ownedHashes (keyGenTail (ownedHashes .keyGen) mode S s prf) A Kl S) := by
  set G := labImpl S (faithOps s) with hG
  have hroot : simulateQ G (simulateQ (embImpl S .keyGen false)
        (cRoot { mode, S, skSeed := s, skPrf := prf })) =
      simulateQ G (xmssRoot (ownedHashes .keyGen) { mode, S, skSeed := s, skPrf := prf } 2 0) := by
    rw [← QueryImpl.simulateQ_compose, simulateQ_cRoot, hashesOf_compose_emb]
    refine (Cells.xmssRoot_congr (PubSim.refl _ _ _) rfl rfl rfl
      (fun p i => faith_chainValue S s rfl (by decide) false
        { mode, S, skSeed := s, skPrf := prf } rfl rfl p i _ le_rfl) 2 0).trans ?_
    rw [Cells.xmssRoot_ofHashes]
    exact (map_xmssRoot (simulateQ' G) _ _ _ _).symm
  have hpre : simulateQ G (simulateQ (embImpl S .pre true)
        (cPre { mode, S, skSeed := s, skPrf := prf })) =
      simulateQ G (structureOn (ownedHashes .pre) { mode, S, skSeed := s, skPrf := prf }
        allPositions) := by
    rw [← QueryImpl.simulateQ_compose, simulateQ_cPre, hashesOf_compose_emb]
    refine (Cells.structureOn_congr (PubSim.refl _ _ _) rfl rfl rfl
      (fun p i => faith_chainValue S s rfl (by decide) true
        { mode, S, skSeed := s, skPrf := prf } rfl rfl p i _ le_rfl)
      (fun p x => faith_forsLeaf S s rfl (by decide) true
        { mode, S, skSeed := s, skPrf := prf } rfl rfl p x) (fun p x => ?_) allPositions).trans ?_
    · rw [faith_forsSecret S s rfl (by decide) { mode, S, skSeed := s, skPrf := prf } rfl rfl]
      show (fun _ => ()) <$> simulateQ G ((fun _ => zeroNode) <$> touchQ S (p.forsSecret x)) = _
      rw [simulateQ_map, hG, simulateQ_faith_touchQ, Functor.map_map, Functor.map_map]
    · rw [Cells.structureOn_ofHashes]
      exact ((natural_honestStructure
        (mkKey mode S s prf zeroNode)).map_eq (simulateQ' G) (ownedHashes .pre)).symm
  have hsign : ∀ root (M : Bytes × Bytes), simulateQ G (simulateQ (embImpl S .sign false)
        (cSign (mkKey mode S s prf root) M)) =
      simulateQ G (sign (ownedHashes .sign) (mkKey mode S s prf root) M.1 M.2) := by
    intro root M
    rw [← QueryImpl.simulateQ_compose, simulateQ_cSign, hashesOf_compose_emb]
    refine (Cells.sign_congr (PubSim.refl _ _ _) rfl rfl rfl rfl
      (fun p i t ht => faith_chainValue S s rfl (by decide) false
        (mkKey mode S s prf root).toSeeds rfl rfl p i t ht)
      (fun p x => faith_forsLeaf S s rfl (by decide) false
        (mkKey mode S s prf root).toSeeds rfl rfl p x) (fun p x => ?_) M.1 M.2).trans ?_
    · rw [faith_forsSecret S s rfl (by decide) (mkKey mode S s prf root).toSeeds rfl rfl]
      exact simulateQ_faith_readQ S s (p.forsSecret x)
    · rw [Cells.sign_ofHashes]
      exact ((natural_sign _ M.1 M.2).map_eq (simulateQ' G) (ownedHashes .sign)).symm
  simp only [labBody, bodyH, bodyWith_eq_bind, keyGenTail, bind_assoc, pure_bind]
  rw [simulateQ_bind, simulateQ_bind, hroot]
  refine bind_congr fun root => ?_
  exact simulateQ_bodyAfter_congr G hpre (fun M => by
    rw [simulateQ_map, simulateQ_map, hsign root M]; rfl) A Kl S _ _

/-! ## Honest queries at points of F, SK.seed and the query bound -/

/-- Dropping the honest calls of F under `S` leaves the public roles under `S`. -/
theorem pubSim_dropCells (S prf : Node) (o : Owner) :
    PubSim (ownedHashes o) ((ownedHashes o).map (simulateQ' (dropCells S))) S prf := by
  have hq : ∀ t, ¬ IsCellPoint S t →
      simulateQ (dropCells S) (liftM (ownedGameSpec.query (.inr (o, t)))) =
        liftM (ownedGameSpec.query (.inr (o, t))) := by
    intro t ht
    rw [simulateQ_spec_query]
    simp [dropCells, ht]
  have hc : ∀ c : Call, Encodings.role c ≠ .F →
      simulateQ (dropCells S) (liftM (ownedGameSpec.query (.inr (o, c.point)))) =
        liftM (ownedGameSpec.query (.inr (o, c.point))) :=
    fun c h => hq _ (not_isCellPoint_of_cellOf (cellOf_of_role_ne S h))
  exact {
    roleG := fun A V c => hc (.G S A V c) (by simp [Encodings.role])
    roleH := fun A L R => hc (.H S A L R) (by simp [Encodings.role])
    roleT := fun A X => congrArg (first20 <$> ·) (hc (.T S A X) (by simp [Encodings.role]))
    roleI := fun R pk M => hc (.I R pk M) (by simp [Encodings.role])
    roleD := fun R d => hc (.D R S d) (by simp [Encodings.role])
    sibling := fun A =>
      congrArg (first20 <$> ·) (hc (.sibling prf S A) (by simp [Encodings.role]))
    randomizer := fun M c =>
      congrArg (first20 <$> ·) (hc (.randomizer prf S M c) (by simp [Encodings.role])) }

/-- Dropping the honest calls of F leaves the cell operations. -/
theorem simulateQ_dropCells_post (S : Node) (t : Point) :
    simulateQ (dropCells S) (liftM (ownedGameSpec.query (.inr (Owner.post, t)))) =
      liftM (ownedGameSpec.query (.inr (Owner.post, t))) := by
  rw [simulateQ_spec_query]
  simp [dropCells]

theorem simulateQ_dropCells_cellQ (S : Node) (tch : Bool) (r : CellRead) :
    simulateQ (dropCells S) (cellQ S tch r) = cellQ S tch r := by
  have hr : ∀ A, simulateQ (dropCells S) (readQ S A) = readQ S A := fun A => by
    rw [readQ, simulateQ_map, simulateQ_dropCells_post]
  have ht : ∀ A, simulateQ (dropCells S) (touchQ S A) = touchQ S A := fun A => by
    rw [touchQ, simulateQ_map, simulateQ_dropCells_post]
  have hu : ∀ p i t, simulateQ (dropCells S) (touchUpTo S p i t) = touchUpTo S p i t := by
    intro p i t
    induction t with
    | zero => simp [touchUpTo]
    | succ t ih => simp only [touchUpTo, simulateQ_bind, ih, ht]
  cases r with
  | chain p i t => simp only [cellQ, simulateQ_bind, hu, hr]
  | secret p x => cases tch <;> simp [cellQ, hr, ht]
  | leaf p x => simp only [cellQ, simulateQ_bind, hr, ht]

/-- **The experiment over cell operations makes no other honest call of F.** -/
theorem simulateQ_dropCells_labBody (mode : Mode) (A : Adversary) (Kl : Vector UInt8 40)
    (S s prf : Node) :
    simulateQ (dropCells S) (labBody mode A Kl S s prf) = labBody mode A Kl S s prf := by
  have hC : ∀ o tch, cellsOf (dropCells S ∘ₛ embImpl S o tch) = cellsOf (embImpl S o tch) := by
    intro o tch
    have hr : ∀ r, (dropCells S ∘ₛ embImpl S o tch) (.inr r) = embImpl S o tch (.inr r) :=
      fun r => simulateQ_dropCells_cellQ S tch r
    simp only [cellsOf, hr]
  have hH : ∀ o tch, PubSim (hashesOf (embImpl S o tch)) (hashesOf (dropCells S ∘ₛ embImpl S o tch))
      S prf := fun o tch => pubSim_dropCells S prf o
  have hroot : ∀ k : Seeds, k.S = S → k.skPrf = prf →
      simulateQ (dropCells S) (simulateQ (embImpl S .keyGen false) (cRoot k)) =
        simulateQ (embImpl S .keyGen false) (cRoot k) := by
    rintro k rfl rfl
    rw [← QueryImpl.simulateQ_compose, simulateQ_cRoot, simulateQ_cRoot, hC]
    exact Cells.xmssRoot_congr (hH _ _) rfl rfl rfl (fun _ _ => rfl) 2 0
  have hpre : ∀ k : Seeds, k.S = S → k.skPrf = prf →
      simulateQ (dropCells S) (simulateQ (embImpl S .pre true) (cPre k)) =
        simulateQ (embImpl S .pre true) (cPre k) := by
    rintro k rfl rfl
    rw [← QueryImpl.simulateQ_compose, simulateQ_cPre, simulateQ_cPre, hC]
    exact Cells.structureOn_congr (hH _ _) rfl rfl rfl (fun _ _ => rfl) (fun _ _ => rfl)
      (fun _ _ => rfl) allPositions
  have hsign : ∀ root M, simulateQ (dropCells S) (simulateQ (embImpl S .sign false)
        (cSign (mkKey mode S s prf root) M)) =
      simulateQ (embImpl S .sign false) (cSign (mkKey mode S s prf root) M) := by
    intro root M
    rw [← QueryImpl.simulateQ_compose, simulateQ_cSign, simulateQ_cSign, hC]
    exact Cells.sign_congr (hH _ _) rfl rfl rfl rfl (fun _ _ _ _ => rfl) (fun _ _ => rfl)
      (fun _ _ => rfl) M.1 M.2
  simp only [labBody, simulateQ_bind, (fixesOthers_dropCells S).simulateQ_bodyAfter, simulateQ_map,
    hsign]
  rw [hroot _ rfl rfl, hpre _ rfl rfl]

/-- **SK.seed enters the experiment over cell operations only through the key that the transcript
records.** -/
theorem labBody_seed (mode : Mode) (A : Adversary) (Kl : Vector UInt8 40) (S s s' prf : Node) :
    labBody mode A Kl S s prf =
      (fun t : Transcript => { t with sk := { t.sk with skSeed := s } }) <$>
        labBody mode A Kl S s' prf := by
  have h1 : cRoot { mode, S, skSeed := s, skPrf := prf } =
      cRoot { mode, S, skSeed := s', skPrf := prf } :=
    Cells.xmssRoot_congr (PubSim.refl _ _ _) rfl rfl rfl (fun _ _ => rfl) 2 0
  have h2 : cPre { mode, S, skSeed := s, skPrf := prf } =
      cPre { mode, S, skSeed := s', skPrf := prf } :=
    Cells.structureOn_congr (PubSim.refl _ _ _) rfl rfl rfl (fun _ _ => rfl) (fun _ _ => rfl)
      (fun _ _ => rfl) allPositions
  have h3 : ∀ root M, cSign (mkKey mode S s prf root) M = cSign (mkKey mode S s' prf root) M :=
    fun root M => Cells.sign_congr (PubSim.refl _ _ _) rfl rfl rfl rfl (fun _ _ _ _ => rfl)
      (fun _ _ => rfl) (fun _ _ => rfl) M.1 M.2
  simp only [labBody, map_bind, h1, h2, h3]
  refine bind_congr fun root => ?_
  exact bodyAfter_map _ _ A Kl S _ (mkKey mode S s' prf root) fun sk => { sk with skSeed := s }

/-- The translated programs of an honest owner make no hash query with a non-honest owner. -/
theorem isQueryBoundP_emb (S : Node) {o : Owner} (ho : o.honest = true) (tch : Bool) {α : Type}
    (oa : OracleComp cellSpec α) :
    IsQueryBoundP (simulateQ (embImpl S o tch) oa) (IsOtherQuery Owner.honest) 0 := by
  have hq : ∀ (o : Owner) (t : Point), o.honest = true →
      IsQueryBoundP (liftM (ownedGameSpec.query (.inr (o, t))) : OracleComp ownedGameSpec _)
        (IsOtherQuery Owner.honest) 0 := fun o t ho =>
    (isQueryBoundP_query_iff _ _ _).mpr fun h => by simp [IsOtherQuery, ho] at h
  have hr : ∀ A, IsQueryBoundP (readQ S A) (IsOtherQuery Owner.honest) 0 := fun A => by
    rw [readQ, isQueryBoundP_map_iff]
    exact hq _ _ rfl
  have ht : ∀ A, IsQueryBoundP (touchQ S A) (IsOtherQuery Owner.honest) 0 := fun A => by
    rw [touchQ, isQueryBoundP_map_iff]
    exact hq _ _ rfl
  have hu : ∀ p i t, IsQueryBoundP (touchUpTo S p i t) (IsOtherQuery Owner.honest) 0 := by
    intro p i t
    induction t with
    | zero => exact isQueryBoundP_pure _ _ _
    | succ t ih => exact isQueryBoundP_zero_bind ih fun _ => ht _
  refine isQueryBoundP_simulateQ_zero oa fun t => ?_
  rcases t with t | r
  · exact hq o t ho
  · cases r with
    | chain p i t => exact isQueryBoundP_zero_bind (hu p i t) fun _ => hr _
    | secret p x =>
      cases tch
      · exact hr _
      · show IsQueryBoundP ((fun _ => zeroNode) <$> touchQ S (p.forsSecret x)) _ 0
        rw [isQueryBoundP_map_iff]
        exact ht _
    | leaf p x => exact isQueryBoundP_zero_bind (ht _) fun _ => hr _

/-- **Hash-query accounting.** The experiment over cell operations makes at most `q` hash queries
with non-honest owners. -/
theorem isQueryBoundP_labBody {A : Adversary} {q qs : ℕ} (hA : A.QueryBound q qs) (mode : Mode)
    (Kl : Vector UInt8 40) (S s prf : Node) :
    IsQueryBoundP (labBody mode A Kl S s prf) (IsOtherQuery Owner.honest) q := by
  unfold labBody bodyAfter
  refine isQueryBoundP_zero_bind (isQueryBoundP_emb S rfl _ _) fun root => ?_
  refine isQueryBoundP_zero_bind (isQueryBoundP_emb S rfl _ _) fun _ => ?_
  refine isQueryBoundP_adversary_verify_of (hA.hash _) (fun M => ?_) _ fun z valid =>
    isQueryBoundP_pure _ _ _
  rw [isQueryBoundP_map_iff]
  exact isQueryBoundP_emb S rfl _ _

/-- The experiment after the seed derivations makes no query of the owner `post`. -/
theorem simulateQ_noPost_bodyH (mode : Mode) (A : Adversary) (Kl : Vector UInt8 40)
    (S s prf : Node) :
    simulateQ noPost (bodyH ownedHashes (keyGenTail (ownedHashes .keyGen) mode S s prf) A Kl S) =
      bodyH ownedHashes (keyGenTail (ownedHashes .keyGen) mode S s prf) A Kl S := by
  have hmap : ∀ o : Owner, o ≠ .post →
      (ownedHashes o).map (simulateQ' noPost) = ownedHashes o := by
    intro o ho
    simp only [Hashes.map, ownedHashes, Hashes.ofImpl, hashPart]
    refine congrArg Hashes.mk (funext fun _ => ?_)
    exact (simulateQ_spec_query noPost (.inr (o, _))).trans (by
      simp only [noPost, ho, ↓reduceIte]; rfl)
  have hkg : simulateQ noPost (keyGenTail (ownedHashes .keyGen) mode S s prf) =
      keyGenTail (ownedHashes .keyGen) mode S s prf := by
    rw [← simulateQ'_apply, (natural_keyGenTail mode S s prf).map_eq, hmap _ (by decide)]
  rw [fixesOthers_noPost.simulateQ_bodyH, hkg]
  simp only [bodyH, hmap .pre (by decide), hmap .sign (by decide)]

end BonsaiProof.ROM
