import BonsaiProof.Compression.OpenBody

/-!
# T-openPRE in the compression model: the real end of the twin under a table

Under a table, T-openPRE against `redOpen` is at most the win of the real end of the twin. Both
are compared with the run of the adversary against `sgnMid`, the signer of the second stage of
T6-B whose opened leaves are a set: T6-B's signer `sgnF` with its list of opened indices, and the
signer of the twin with the marks of the real end, are `sgnMid` on the set of the opened leaves.

- `OSet`, `opensAt`, `sgnMid`, `setOf`, `sgnF_mid`, `forgeRun_sgnF_mid`: `sgnF` as `sgnMid`.
- `vtr`, `WinQ`, `lookupF_forsLeaf`, `winQ_of_winX`: the win in the terms of the second stage.
  The verification evaluates every FORS leaf of a signature before any early exit, so a win of
  T-openPRE on a run of `expX` is a win `WinQ`.
- `midX`, `openPreAdvantage_le_midX`: **T-openPRE against `redOpen` is at most the win against
  `sgnMid`.**
- `opRealG`, `evalAt_run_opReal`, `opRealG_liftO`: the real end of the twin under a table.
- `secIdx`, `run_opRealG_openN`, `run_opRealG_openMapM`, `run_tailOX_real`: the openings and the
  signing after the randomizer in the real end under a table.
- `sgnTw`, `openedOf`, `sgnTw_run`, `sgnTw_mid`, `sgnTw_marks`, `forgeRun_sgnTw_mid`: the signer
  of the twin under a table, with the marks in the state, as `sgnMid`.
- `flat_unifX`, `flat_compX`, `run_opRealG_stage2O`: the second stage of the twin under a table
  is the run of the adversary of T6-B for the table against that signer.
- `run_opRealG_chalMapM`, `chalVals`, `run_opRealG_chals`: the challenges are F of the hidden
  secrets.
- `fill_zip_secAddr`, `secOf`, `secOf_secAddr`, `otsOnly_secOf`, `leafOfYs_chalVals`,
  `secOf_evalDistEq`: the hidden secrets and the table of the one-time secrets as one uniform
  table of secrets.
- `evalAt_gameOR`, `run_opRealG_openBody`, `chalVals_getElem?`, `prEvent_stage_win`,
  `prEvent_bind_congrO`, `midTw`, `prEvent_body_win`, `prEvent_evalAt_gameOR`: **the win of the
  real end of the twin under a table is the win against `sgnMid`.**
- `avg_openPreAdvantage_le`: **the average T-openPRE advantage of `redOpen` is at most the win
  of the real end of the twin**, with a lazily sampled compression function.
-/

open OracleSpec OracleComp ENNReal

namespace BonsaiProof.Compression

open BonsaiSpec BonsaiSpec.Scheme BonsaiSpec.Concrete.Blake2 BonsaiSpec.Security
  BonsaiSpec.Security.Compression BonsaiSpec.Security.Notions BonsaiProof.Scheme
  BonsaiProof.StandardModel BonsaiProof.StandardModel.Fors BonsaiProof.ROM

/-! ## The signing oracle with the set of the opened leaves -/

/-- The opened leaves, by their position in `leafAddrs`. -/
abbrev OSet := LIdx → Bool

/-- The positions of the leaves that a signing query opens. -/
noncomputable def opensAt (H : Hashes Id) (mode : Mode) (S : Node) (sec : Address → Node)
    (sib : Address → Vector UInt8 64) (M : Bytes) (w : Option (UInt32 × Node)) : OSet :=
  fun i => w.elim false fun rR => decide (i.val ∈ opensOf H mode S sec sib M rR.2)

/-- **The signing oracle of the second stage with the set of the opened leaves.** -/
noncomputable def sgnMid (H : Hashes Id) (mode : Mode) (S : Node) (sec : Address → Node)
    (sib : Address → Vector UInt8 64) (M : Bytes) :
    StateT (prfSpec.QueryCache × OSet) ProbComp (Option Bytes) :=
  StateT.mk fun st => (fun w => ((w.1.map Prod.snd).bind (Itsr.tailAns H mode S sec sib M),
      (w.2, fun i => st.2 i || opensAt H mode S sec sib M w.1 i))) <$>
    (Itsr.lazySearch (Itsr.randInput S M) (fun v => Itsr.attN H mode
      ⟨S, Itsr.rootOf H mode S sec sib⟩ M (first20 v)) (2 ^ 32) 0).run st.1

/-- The set of the opened leaves of a list of opened indices. -/
def setOf (l : List ℕ) : OSet := fun i => decide (i.val ∈ l)

theorem setOf_nil : setOf [] = fun _ => false := by
  funext i
  simp [setOf]

/-- One query of `sgnF` is one query of `sgnMid` on the set of the opened leaves. -/
theorem sgnF_mid (H : Hashes Id) (mode : Mode) (S : Node) (sec : Address → Node)
    (sib : Address → Vector UInt8 64) (M : Bytes) (st : prfSpec.QueryCache × List ℕ) :
    (fun z => (z.1, (z.2.1, setOf z.2.2))) <$> (sgnF H mode S sec sib M).run st =
      (sgnMid H mode S sec sib M).run (st.1, setOf st.2) := by
  obtain ⟨c, log⟩ := st
  rw [sgnF_run, Functor.map_map, sgnMid, StateT.run_mk]
  refine congrArg (fun f => f <$> _) (funext fun w => ?_)
  refine congrArg (fun o => (_, (_, o))) (funext fun i => ?_)
  rcases w with ⟨_ | rR, c'⟩ <;> simp [setOf, opensAt]

/-- **The run against `sgnF`, with the set of the opened leaves**, is the run against
`sgnMid`. -/
theorem forgeRun_sgnF_mid (H : Hashes Id) (mode : Mode) (S : Node) (sec : Address → Node)
    (sib : Address → Vector UInt8 64) (pk : Bytes) (A : StandardModel.Adversary) :
    (fun z => (z.1, (z.2.1, setOf z.2.2))) <$>
        (forgeRun unifS H (sgnF H mode S sec sib) pk A).run (∅, []) =ᵈ
      (forgeRun unifS H (sgnMid H mode S sec sib) pk A).run (∅, fun _ => false) := by
  have h := Itsr.forgeRun_intertwine H (sgnF H mode S sec sib) (sgnMid H mode S sec sib)
    (fun st => (st.1, setOf st.2)) (fun _ => True)
    (fun M st _ => by rw [sgnF_mid]) (fun _ _ _ _ _ => trivial) pk A
    (∅, []) trivial
  rw [setOf_nil] at h
  exact h


/-! ## The win in the terms of the second stage -/

/-- The trace of the logged verification of the output `o` of the adversary, under the public key
of the deterministic signer. -/
noncomputable def vtr (H : Hashes Id) (mode : Mode) (S : Node) (sec : Address → Node)
    (sib : Address → Vector UInt8 64) (o : (Bytes × Bytes) × QueryLog signSpec) :
    Array Scheme.Query :=
  ((verifyMsg H.logging (PublicKey.encode ⟨S, Itsr.rootOf H mode S sec sib⟩) o.1.1 o.1.2).run
    #[]).run.2

/-- **The win of the twin in the terms of the second stage**: a leaf that is not opened, and an
evaluation of F at its address in the trace of the verification with the digest of the leaf. -/
def WinQ (H : Hashes Id) (mode : Mode) (S : Node) (sec : Address → Node)
    (sib : Address → Vector UInt8 64)
    (z : ((Bytes × Bytes) × QueryLog signSpec) × (prfSpec.QueryCache × OSet)) : Prop :=
  ∃ (j : LIdx) (x' : Node), z.2.2 j = false ∧
    lookupF (vtr H mode S sec sib z.1) S (leafAddrs.get j) x' =
      some (H.F S (leafAddrs.get j) (sec (secAddr (leafAddrs.get j)))).run

/-- **The verification evaluates every FORS leaf of a signature**, before any early exit. -/
theorem lookupF_forsLeaf (H : Hashes Id) (pk : PublicKey) (M : Bytes) (σ : Signature)
    (t : Fin 18) :
    lookupF (trace (verifySignature H.logging pk M σ)) pk.S
      ((position 0 (positionJ (digest H σ.R pk M))).forsNode 0
        (forsIndex (forsIndices (digest H σ.R pk M)) t)) σ.fors[t].secret =
      some (H.F pk.S ((position 0 (positionJ (digest H σ.R pk M))).forsNode 0
        (forsIndex (forsIndices (digest H σ.R pk M)) t)) σ.fors[t].secret).run := by
  have hc := (ForgedTrace.runs_verifySignature H pk M σ).evaluated
    (Or.inr (Or.inr (.fors (.leaf t))))
  exact lookup_of_evaluated (trace_correct (g := fun _ _ H => verifySignature H pk M σ)
    ⟨fun F H => map_verifySignature F H pk M σ⟩ H) hc

/-- **A win of T-openPRE on a run of `expX` is a win of the twin.** -/
theorem winQ_of_winX (H : Hashes Id) (mode : Mode) (S : Node) (sec : Address → Node)
    (sib : Address → Vector UInt8 64)
    (z : ((Bytes × Bytes) × QueryLog signSpec) × (prfSpec.QueryCache × List ℕ))
    (h : winX H mode ((S, sec, sib, z.1), z.2) = true) :
    WinQ H mode S sec sib (z.1, (z.2.1, setOf z.2.2)) := by
  obtain ⟨⟨⟨M, sig⟩, signed⟩, c, log⟩ := z
  simp only [winX, outO] at h
  split at h
  · simp [winOpen, targetsOf, trip, Fors.hidden] at h
  rename_i σ hσ
  split at h
  · simp [winOpen, targetsOf, trip, Fors.hidden] at h
  rename_i t ht
  generalize hD : digest H σ.R ⟨S, Itsr.rootOf H mode S sec sib⟩ M = D at h
  have hA0 : (position 0 (positionJ D)).forsNode 0 (forsIndex (forsIndices D) t) ∈ leafAddrs :=
    forsNode_mem_leafAddrs _ (forsIndex_lt (forsIndices_lt D) t)
  simp only [winOpen, targetsOf_getElem? H S sec hA0, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hnot, hF⟩, -⟩ := h
  refine ⟨⟨leafAddrs.idxOf ((position 0 (positionJ D)).forsNode 0 (forsIndex (forsIndices D) t)),
    List.idxOf_lt_length_iff.2 hA0⟩, σ.fors[t].secret, ?_, ?_⟩
  · simp [setOf, hnot]
  · have hget : leafAddrs.get ⟨leafAddrs.idxOf ((position 0 (positionJ D)).forsNode 0
        (forsIndex (forsIndices D) t)), List.idxOf_lt_length_iff.2 hA0⟩ =
        (position 0 (positionJ D)).forsNode 0 (forsIndex (forsIndices D) t) :=
      List.getElem_idxOf (List.idxOf_lt_length_iff.2 hA0)
    rw [hget]
    have htr : vtr H mode S sec sib ((M, sig), signed) =
        trace (verifySignature H.logging ⟨S, Itsr.rootOf H mode S sec sib⟩ M σ) := by
      unfold vtr verifyMsg trace
      rw [SpecLemmas.PublicKey.decode_encode]
      simp only [hσ]
    rw [htr]
    have e := lookupF_forsLeaf H ⟨S, Itsr.rootOf H mode S sec sib⟩ M σ t
    rw [hD] at e
    rw [e]
    exact congrArg some hF


/-- The second stage against `sgnMid` with the public seed and the tables. -/
noncomputable def midX (H : Hashes Id) (mode : Mode) (A : StandardModel.Adversary) :
    ProbComp (Node × (Address → Node) × (Address → Vector UInt8 64) ×
      (((Bytes × Bytes) × QueryLog signSpec) × (prfSpec.QueryCache × OSet))) := do
  let S ← $ᵗ Node
  let sec ← $ᵗ (Address → Node)
  let sib ← $ᵗ (Address → Vector UInt8 64)
  let z ← (forgeRun unifS H (sgnMid H mode S sec sib)
    (PublicKey.encode ⟨S, Itsr.rootOf H mode S sec sib⟩) A).run (∅, fun _ => false)
  pure (S, sec, sib, z)

/-- **T-openPRE against `redOpen` is at most the win of the twin against `sgnMid`.** -/
theorem openPreAdvantage_le_midX (H : Hashes Id) (mode : Mode) (A : StandardModel.Adversary) :
    openPreAdvantage (collection H) (memberF H) (redOpen H mode A) ≤
      Pr{let x ← midX H mode A}[WinQ H mode x.1 x.2.1 x.2.2.1 x.2.2.2] := by
  rw [openPreAdvantage, (openPre_evalDistEq H mode A).prEvent_eq, prEvent_map]
  refine (prEvent_mono_of_support _ _ (fun w => WinQ H mode w.1.1 w.1.2.1 w.1.2.2.1
    (w.1.2.2.2, (w.2.1, setOf w.2.2))) fun w hw h => ?_).trans (le_of_eq ?_)
  · simp only [expX, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hw
    obtain ⟨S, -, sec, -, sib, -, z, -, rfl⟩ := hw
    exact winQ_of_winX H mode S sec sib z h
  · have hd : (fun w : Itsr.RedData × (prfSpec.QueryCache × List ℕ) =>
        (w.1.1, w.1.2.1, w.1.2.2.1, (w.1.2.2.2, (w.2.1, setOf w.2.2)))) <$> expX H mode A =ᵈ
        midX H mode A := by
      simp only [expX, midX, map_bind, map_pure]
      refine EvalDistEq.bind_right _ fun S => EvalDistEq.bind_right _ fun sec =>
        EvalDistEq.bind_right _ fun sib => ?_
      have h := (forgeRun_sgnF_mid H mode S sec sib
        (PublicKey.encode ⟨S, Itsr.rootOf H mode S sec sib⟩) A).map fun z => (S, sec, sib, z)
      simp only [Functor.map_map] at h
      rw [← bind_pure_comp] at h
      rw [← bind_pure_comp] at h
      exact h
    rw [← hd.prEvent_eq, prEvent_map]


/-! ## The real end of the twin under a table -/

section Table

variable (g : Table)

/-- The real end of the twin under the table `g`. -/
noncomputable def opRealG (S : Node) (sec : LIdx → Node) :
    QueryImpl xoSpec (StateT (OMarks LIdx) ProbComp) :=
  ⟨fun t => evalS g _ (opReal S sec t)⟩

theorem evalAt_run_opReal (S : Node) (sec : LIdx → Node) {α : Type} (x : OracleComp xoSpec α)
    (m : OMarks LIdx) :
    simulateQ (evalAt g) ((simulateQ (opReal S sec) x).run m) =
      (simulateQ (opRealG g S sec) x).run m := by
  have h := simulateQ_natural (opReal S sec) (evalS g (OMarks LIdx)) x
  rw [← simulateQ'_apply, ← StateT.run_mapHom]
  exact congrArg (fun y : StateT (OMarks LIdx) ProbComp α => y.run m) h

theorem opRealG_liftO (S : Node) (sec : LIdx → Node) {α : Type} (x : OracleComp xSpec α) :
    simulateQ (opRealG g S sec) (liftO x) =
      MonadHom.ofLift ProbComp (StateT (OMarks LIdx) ProbComp) (simulateQ (evalAt g) x) := by
  have e : simulateQ (opRealG g S sec) (liftM x : OracleComp xoSpec α) =
      simulateQ (⟨fun t => MonadHom.ofLift ProbComp (StateT (OMarks LIdx) ProbComp)
        (evalAt g t)⟩ : QueryImpl xSpec (StateT (OMarks LIdx) ProbComp)) x := by
    refine QueryImpl.simulateQ_liftM_eq_of_query _ _
      (fun t => (simulateQ_spec_query _ (Sum.inl t)).trans ?_) x
    change evalS g _ (StateT.mk fun m => (fun a => (a, m)) <$>
      (liftM (xSpec.query t) : OracleComp xSpec _)) = _
    have e2 : (StateT.mk fun m => (fun a => (a, m)) <$> (liftM (xSpec.query t) : OracleComp xSpec _) :
        StateT (OMarks LIdx) (OracleComp xSpec) _) =
        liftM (liftM (xSpec.query t) : OracleComp xSpec _) := by
      apply StateT.ext
      intro m
      simp
    rw [e2, evalS_liftM]
    simp
  rw [liftO, show (MonadHom.ofLift (OracleComp xSpec) (OracleComp xoSpec)) x = liftM x from rfl, e,
    simulateQ_natural]

/-- The secret of the leaf at a position, by the number of the position; the zero node off the
list. -/
noncomputable def secIdx (sec : LIdx → Node) (k : ℕ) : Node :=
  if h : k < leafAddrs.length then sec ⟨k, h⟩ else zeroNode

theorem run_opRealG_openN (S : Node) (sec : LIdx → Node) {k : ℕ} (hk : k < leafAddrs.length)
    (m : OMarks LIdx) (hm : m ⟨k, hk⟩ ≠ none) :
    (simulateQ (opRealG g S sec) (openN k)).run m =
      pure (some (sec ⟨k, hk⟩), Function.update m ⟨k, hk⟩ (some true)) := by
  rw [openN, dite_eq_left_of_eq_true (eq_true hk), simulateQ_spec_query]
  change (evalS g _ (opReal S sec (.inr (.inr ⟨k, hk⟩)))).run m = _
  rw [evalS, StateT.run_mapHom]
  change simulateQ (evalAt g) (if m ⟨k, hk⟩ = some false then
      pure (some (sec ⟨k, hk⟩), Function.update m ⟨k, hk⟩ (some true))
    else pure (if m ⟨k, hk⟩ = some true then some (sec ⟨k, hk⟩) else none, m)) = _
  rcases hmk : m ⟨k, hk⟩ with _ | _ | _
  · exact absurd hmk hm
  · simp
  · simp only [↓reduceIte]
    rw [Function.update_eq_self_iff.mpr hmk.symm]
    simp

/-- The openings at the leaves `l` return their secrets and mark them opened. -/
theorem run_opRealG_openMapM (S : Node) (sec : LIdx → Node) (l : List Address)
    (hl : ∀ A ∈ l, A ∈ leafAddrs) (m : OMarks LIdx) (hm : ∀ i, m i ≠ none) :
    (l.mapM fun A => simulateQ (opRealG g S sec) (openN (leafAddrs.idxOf A))).run m =
      pure (l.map fun A => some (secIdx sec (leafAddrs.idxOf A)),
        fun i => if i.val ∈ l.map leafAddrs.idxOf then some true else m i) := by
  induction l generalizing m with
  | nil => simp
  | cons A l ih =>
    have hA : leafAddrs.idxOf A < leafAddrs.length :=
      List.idxOf_lt_length_iff.2 (hl A (List.mem_cons_self ..))
    have hm' : ∀ i, Function.update m ⟨_, hA⟩ (some true) i ≠ none := fun i => by
      by_cases e : i = ⟨_, hA⟩
      · subst e
        simp
      · rw [Function.update_of_ne e]
        exact hm i
    rw [List.mapM_cons, StateT.run_bind, run_opRealG_openN g S sec hA m (hm _), pure_bind,
      StateT.run_bind, ih (fun B hB => hl B (List.mem_cons_of_mem _ hB)) _ hm', pure_bind]
    simp only [StateT.run_pure, List.map_cons, List.mem_cons, secIdx, hA, ↓reduceDIte]
    refine congrArg (fun f => (pure (_, f) : ProbComp _)) (funext fun i => ?_)
    by_cases h1 : i.val ∈ l.map leafAddrs.idxOf
    · simp [h1]
    · by_cases e : i = ⟨_, hA⟩
      · subst e
        simp
      · have e' : ¬ i.val = leafAddrs.idxOf A := fun h => e (Fin.ext h)
        simp [h1, e', Function.update_of_ne e]

/-- **Signing after the randomizer in the real end under a table**: the answer of `game3`, and
the leaves of `opensOf` marked opened. -/
theorem run_tailOX_real (mode : Mode) (S : Node) (secO : LIdx → Node) (sec : Address → Node)
    (hsec : ∀ k, secO k = sec (secAddr (leafAddrs.get k))) (sib : Address → Vector UInt8 64)
    (M : Bytes) (R : Node) (m : OMarks LIdx) (hm : ∀ i, m i ≠ none) :
    (simulateQ (opRealG g S secO) (tailOX mode S (otsOnly sec) sib (leafOf (hashesAt g) S sec)
      (Itsr.rootOf (hashesAt g) mode S sec sib) M R)).run m =
      pure (Itsr.tailAns (hashesAt g) mode S sec sib M R,
        fun i => if i.val ∈ opensOf (hashesAt g) mode S sec sib M R then some true else m i) := by
  rw [← rootOf_otsOnly (hashesAt g) mode S sec sib,
    simulateQ_tailOX (opRealG g S secO) _ g (opRealG_liftO g S secO), rootOf_otsOnly,
    tailC_isSome]
  unfold opensOf
  by_cases h : (Itsr.tailAns (hashesAt g) mode S sec sib M R).isSome = true
  · simp only [h, ↓reduceIte]
    rw [StateT.run_map, run_opRealG_openMapM g S secO _ (openAddrs_subset _) m hm, map_pure,
      tailC_eq_tailAns]
    intro A hA
    rw [fsOf, lookup_zip_map _ _ hA]
    have hA' : leafAddrs.idxOf A < leafAddrs.length :=
      List.idxOf_lt_length_iff.2 (openAddrs_subset _ A hA)
    simp only [Option.join, secIdx, hA', ↓reduceDIte, hsec]
    rw [show leafAddrs.get ⟨_, hA'⟩ = A from List.getElem_idxOf hA']
    rfl
  · have h' : Itsr.tailAns (hashesAt g) mode S sec sib M R = none := by
      simpa using h
    simp [h']

/-- **The signer of the twin under a table and the real end**, with the marks in the state. -/
noncomputable def sgnTw (mode : Mode) (S : Node) (secO : LIdx → Node) (sec : Address → Node)
    (sib : Address → Vector UInt8 64) (M : Bytes) :
    StateT (prfSpec.QueryCache × OMarks LIdx) ProbComp (Option Bytes) :=
  Itsr.flatHom (StateT.mapHom (simulateQ' (opRealG g S secO))
    (sgnOX mode S (otsOnly sec) sib (leafOf (hashesAt g) S sec)
      (Itsr.rootOf (hashesAt g) mode S (otsOnly sec) sib) M))

/-- The set of the opened leaves of the marks. -/
def openedOf (m : OMarks LIdx) : OSet := fun i => decide (m i = some true)

/-- **One query of the signer of the twin under a table and the real end**: the randomizer
search and the answer of `game3`, with the leaves of `opensOf` marked opened. -/
theorem sgnTw_run (mode : Mode) (S : Node) (secO : LIdx → Node) (sec : Address → Node)
    (hsec : ∀ k, secO k = sec (secAddr (leafAddrs.get k))) (sib : Address → Vector UInt8 64)
    (M : Bytes) (c : prfSpec.QueryCache) (m : OMarks LIdx) (hm : ∀ i, m i ≠ none) :
    (sgnTw g mode S secO sec sib M).run (c, m) =
      (fun w => ((w.1.map Prod.snd).bind (Itsr.tailAns (hashesAt g) mode S sec sib M),
        (w.2, fun i => if opensAt (hashesAt g) mode S sec sib M w.1 i then some true else m i))) <$>
      (Itsr.lazySearch (Itsr.randInput S M) (fun v => Itsr.attN (hashesAt g) mode
        ⟨S, Itsr.rootOf (hashesAt g) mode S sec sib⟩ M (first20 v)) (2 ^ 32) 0).run c := by
  have e1 : (sgnTw g mode S secO sec sib M).run (c, m) =
      (fun z => (z.1.1, (z.1.2, z.2))) <$> (simulateQ (opRealG g S secO)
        ((sgnOX mode S (otsOnly sec) sib (leafOf (hashesAt g) S sec)
          (Itsr.rootOf (hashesAt g) mode S (otsOnly sec) sib) M).run c)).run m := rfl
  rw [e1, simulateQ_sgnOX_run (opRealG g S secO) _ g (opRealG_liftO g S secO), rootOf_otsOnly,
    StateT.run_bind]
  have hL : ∀ {α : Type} (x : ProbComp α),
      (MonadHom.ofLift ProbComp (StateT (OMarks LIdx) ProbComp)) x = liftM x := fun _ => rfl
  simp only [hL]
  rw [Itsr.run_liftM_state, bind_map_left, map_bind]
  conv_rhs => rw [map_eq_bind_pure_comp]
  refine bind_congr fun w => ?_
  rcases w with ⟨_ | rR, c'⟩
  · simp [opensAt]
  · simp only [StateT.run_map, run_tailOX_real g mode S secO sec hsec sib M rR.2 m hm]
    simp only [map_pure, Function.comp_apply, Option.map_some, Option.bind_some]
    congr 3
    funext i
    by_cases h : i.val ∈ opensOf (hashesAt g) mode S sec sib M rR.2 <;> simp [opensAt, h]

/-- **One query of the signer of the twin is one query of `sgnMid`**, on the set of the opened
leaves, from marks that mark every leaf. -/
theorem sgnTw_mid (mode : Mode) (S : Node) (secO : LIdx → Node) (sec : Address → Node)
    (hsec : ∀ k, secO k = sec (secAddr (leafAddrs.get k))) (sib : Address → Vector UInt8 64)
    (M : Bytes) (c : prfSpec.QueryCache) (m : OMarks LIdx) (hm : ∀ i, m i ≠ none) :
    (fun z => (z.1, (z.2.1, openedOf z.2.2))) <$> (sgnTw g mode S secO sec sib M).run (c, m) =
      (sgnMid (hashesAt g) mode S sec sib M).run (c, openedOf m) := by
  rw [sgnTw_run g mode S secO sec hsec sib M c m hm, Functor.map_map, sgnMid, StateT.run_mk]
  refine congrArg (fun f => f <$> _) (funext fun w => ?_)
  congr 2
  funext i
  by_cases h : opensAt (hashesAt g) mode S sec sib M w.1 i = true <;> simp [openedOf, h]

theorem sgnTw_marks (mode : Mode) (S : Node) (secO : LIdx → Node) (sec : Address → Node)
    (hsec : ∀ k, secO k = sec (secAddr (leafAddrs.get k))) (sib : Address → Vector UInt8 64)
    (M : Bytes) (st : prfSpec.QueryCache × OMarks LIdx) (hm : ∀ i, st.2 i ≠ none)
    (z : Option Bytes × (prfSpec.QueryCache × OMarks LIdx))
    (hz : z ∈ support ((sgnTw g mode S secO sec sib M).run st)) : ∀ i, z.2.2 i ≠ none := by
  obtain ⟨c, m⟩ := st
  rw [sgnTw_run g mode S secO sec hsec sib M c m hm, support_map] at hz
  obtain ⟨w, -, rfl⟩ := hz
  intro i
  dsimp only
  split_ifs
  · simp
  · exact hm i

/-- **The run against the signer of the twin, with the set of the opened leaves**, is the run
against `sgnMid`. -/
theorem forgeRun_sgnTw_mid (mode : Mode) (S : Node) (secO : LIdx → Node) (sec : Address → Node)
    (hsec : ∀ k, secO k = sec (secAddr (leafAddrs.get k))) (sib : Address → Vector UInt8 64)
    (pk : Bytes) (A' : StandardModel.Adversary) :
    (fun z => (z.1, (z.2.1, openedOf z.2.2))) <$>
        (forgeRun unifS (hashesAt g) (sgnTw g mode S secO sec sib) pk A').run
          (∅, fun _ => some false) =ᵈ
      (forgeRun unifS (hashesAt g) (sgnMid (hashesAt g) mode S sec sib) pk A').run
        (∅, fun _ => false) := by
  have h := Itsr.forgeRun_intertwine (hashesAt g) (sgnTw g mode S secO sec sib)
    (sgnMid (hashesAt g) mode S sec sib) (fun st => (st.1, openedOf st.2))
    (fun st => ∀ i, st.2 i ≠ none)
    (fun M st hst => by rw [sgnTw_mid g mode S secO sec hsec sib M st.1 st.2 hst])
    (fun M st hst z hz => sgnTw_marks g mode S secO sec hsec sib M st hst z hz) pk A'
    (∅, fun _ => some false) (fun _ => by simp)
  have e : openedOf (fun _ => some false) = fun _ => false := by
    funext i
    simp [openedOf]
  rw [e] at h
  exact h

/-- Uniform sampling of the twin under a table and the real end, with the two states as one. -/
theorem flat_unifX (S : Node) (secO : LIdx → Node) :
    (⟨fun t => Itsr.flatHom (StateT.mapHom (simulateQ' (opRealG g S secO))
        (liftM (liftO (unifX t)) : StateT prfSpec.QueryCache (OracleComp xoSpec) _))⟩ :
      QueryImpl unifSpec (StateT (prfSpec.QueryCache × OMarks LIdx) ProbComp)) = unifS := by
  ext n : 1
  apply StateT.ext
  intro st
  change (fun z => (z.1.1, (z.1.2, z.2))) <$> ((StateT.mapHom (simulateQ' (opRealG g S secO))
    (liftM (liftO (unifX n)) : StateT prfSpec.QueryCache (OracleComp xoSpec) _)).run st.1).run
      st.2 = _
  rw [mapHom_liftM, simulateQ'_apply, opRealG_liftO]
  have h : simulateQ (evalAt g) (unifX n) = (QueryImpl.id' unifSpec) n :=
    congrArg (fun q : QueryImpl unifSpec ProbComp => q n) (evalAt_unifX g)
  rw [h]
  simp [unifS]

/-- Compression queries of the twin under a table and the real end, with the two states as
one. -/
theorem flat_compX (S : Node) (secO : LIdx → Node) :
    (⟨fun x => Itsr.flatHom (StateT.mapHom (simulateQ' (opRealG g S secO))
        (liftM (liftO (compX x)) : StateT prfSpec.QueryCache (OracleComp xoSpec) _))⟩ :
      QueryImpl Security.Compression.compSpec
        (StateT (prfSpec.QueryCache × OMarks LIdx) ProbComp)) = ⟨fun x => pure (g x)⟩ := by
  ext x : 1
  apply StateT.ext
  intro st
  change (fun z => (z.1.1, (z.1.2, z.2))) <$> ((StateT.mapHom (simulateQ' (opRealG g S secO))
    (liftM (liftO (compX x)) : StateT prfSpec.QueryCache (OracleComp xoSpec) _)).run st.1).run
      st.2 = _
  rw [mapHom_liftM, simulateQ'_apply, opRealG_liftO]
  have h : simulateQ (evalAt g) (compX x) = pure (g x) :=
    congrArg (fun q : QueryImpl Security.Compression.compSpec ProbComp => q x) (evalAt_compX g)
  rw [h]
  simp

/-- **The second stage of the twin under a table and the real end** is the run of the adversary
of T6-B for the table against the signer of the twin, with the marks in the state. -/
theorem run_opRealG_stage2O (mode : Mode) (A : Security.Compression.Adversary) (S : Node)
    (secO : LIdx → Node) (sec : Address → Node) (sib : Address → Vector UInt8 64)
    (m : OMarks LIdx) :
    (simulateQ (opRealG g S secO) (stage2O (root3X mode S (otsOnly sec) sib)
      (sgnOX mode S (otsOnly sec) sib (leafOf (hashesAt g) S sec)) mode A S)).run m =
      (fun z => ((Itsr.rootOf (hashesAt g) mode S (otsOnly sec) sib, (z.1, z.2.1),
        ((verifyMsg (hashesAt g).logging
          (PublicKey.encode ⟨S, Itsr.rootOf (hashesAt g) mode S (otsOnly sec) sib⟩)
          z.1.1.1 z.1.1.2).run #[]).run), z.2.2)) <$>
      (forgeRun unifS (hashesAt g) (sgnTw g mode S secO sec sib)
        (PublicKey.encode ⟨S, Itsr.rootOf (hashesAt g) mode S (otsOnly sec) sib⟩)
        (stdAdv g A)).run (∅, m) := by
  set r := Itsr.rootOf (hashesAt g) mode S (otsOnly sec) sib with hr
  set pk := PublicKey.encode ⟨S, r⟩ with hpk
  have hroot : simulateQ (evalAt g) (root3X mode S (otsOnly sec) sib) = pure r :=
    simulateQ_evalAt_root3X g mode S (otsOnly sec) sib
  set X := forgeRunC ⟨fun t => liftM (liftO (unifX t))⟩ ⟨fun x => liftM (liftO (compX x))⟩
    (sgnOX mode S (otsOnly sec) sib (leafOf (hashesAt g) S sec) r) pk A with hX
  have hF : Itsr.flatHom (StateT.mapHom (simulateQ' (opRealG g S secO)) X) =
      forgeRun unifS (hashesAt g) (sgnTw g mode S secO sec sib) pk (stdAdv g A) := by
    rw [hX, map_forgeRunC, map_forgeRunC, flat_unifX, flat_compX, forgeRun_stdAdv]
    rfl
  have hrun : ∀ m', ((StateT.mapHom (simulateQ' (opRealG g S secO)) X).run ∅).run m' =
      (fun w => ((w.1, w.2.1), w.2.2)) <$>
        (Itsr.flatHom (StateT.mapHom (simulateQ' (opRealG g S secO)) X)).run (∅, m') := by
    intro m'
    generalize StateT.mapHom (simulateQ' (opRealG g S secO)) X = Y
    rw [show (Itsr.flatHom Y).run (∅, m') =
      (fun z => (z.1.1, (z.1.2, z.2))) <$> (Y.run ∅).run m' from rfl, Functor.map_map]
    simp
  have hk : (keyOf (seeds0 mode S) r).publicKey.encode = pk := rfl
  unfold stage2O
  rw [simulateQ_bind, opRealG_liftO, hroot, MonadHom.mmap_pure, pure_bind, simulateQ_bind, hk,
    ← hX, ← simulateQ'_apply, ← StateT.run_mapHom, StateT.run_bind, hrun, hF, bind_map_left,
    map_eq_bind_pure_comp]
  refine bind_congr fun z => ?_
  simp only [simulateQ_bind, opRealG_liftO, simulateQ_evalAt_verifyLog, MonadHom.mmap_pure,
    pure_bind, simulateQ_pure, Function.comp_apply]
  rfl

/-- The challenges at the leaves `l`, not yet marked, answer F of their secrets and mark the
leaves. -/
theorem run_opRealG_chalMapM (S : Node) (sec : LIdx → Node) (l : List LIdx) (hl : l.Nodup)
    (m : OMarks LIdx) (hm : ∀ i ∈ l, m i = none) :
    (simulateQ (opRealG g S sec) (l.mapM chalO)).run m =
      pure (l.map fun i => ((hashesAt g).F S (leafAddrs.get i) (sec i)).run,
        fun i => if i ∈ l then some false else m i) := by
  induction l generalizing m with
  | nil => simp
  | cons i l ih =>
    rw [List.nodup_cons] at hl
    have hstep : (simulateQ (opRealG g S sec) (chalO i)).run m =
        pure (((hashesAt g).F S (leafAddrs.get i) (sec i)).run,
          Function.update m i (some false)) := by
      rw [chalO, simulateQ_spec_query]
      change (evalS g _ (opReal S sec (.inr (.inl i)))).run m = _
      rw [evalS, StateT.run_mapHom]
      change simulateQ (evalAt g) (if m i = none then
          (fun y => (y, Function.update m i (some false))) <$> hashesX.F S (leafAddrs.get i) (sec i)
        else pure (junkN, m)) = _
      simp only [hm i (List.mem_cons_self ..), ↓reduceIte]
      rw [simulateQ_map]
      change (fun y => (y, Function.update m i (some false))) <$>
        simulateQ (evalAt g) (hashesX.query (Call.F S (leafAddrs.get i) (sec i)).point) = _
      rw [simulateQ_evalAt_hashesX, map_pure]
      rfl
    have hm' : ∀ j ∈ l, Function.update m i (some false) j = none := fun j hj => by
      have hne : j ≠ i := fun e => hl.1 (e ▸ hj)
      rw [Function.update_of_ne hne]
      exact hm j (List.mem_cons_of_mem _ hj)
    rw [List.mapM_cons, simulateQ_bind, StateT.run_bind, hstep, pure_bind, simulateQ_bind,
      StateT.run_bind, ih hl.2 _ hm', pure_bind, simulateQ_pure, StateT.run_pure, List.map_cons]
    refine congrArg (fun f => (pure (_, f) : ProbComp _)) (funext fun j => ?_)
    by_cases h1 : j ∈ l
    · simp [h1]
    · by_cases e : j = i
      · subst e
        simp [h1]
      · simp [h1, e]

/-- The challenges of the twin under a table and the real end. -/
noncomputable def chalVals (S : Node) (sec : LIdx → Node) : List Node :=
  (List.finRange leafAddrs.length).map fun i => ((hashesAt g).F S (leafAddrs.get i) (sec i)).run

theorem run_opRealG_chals (S : Node) (sec : LIdx → Node) :
    (simulateQ (opRealG g S sec) chals).run (fun _ => none) =
      pure (chalVals g S sec, fun _ => some false) := by
  rw [chals, run_opRealG_chalMapM g S sec _ (List.nodup_finRange _) _ fun _ _ => rfl]
  simp [chalVals]

end Table

/-! ## The tables of the twin as one table -/

/-- The hidden messages written into a table are read back at the addresses of their secrets. -/
theorem fill_zip_secAddr (l : List Address) (hl : (l.map secAddr).Nodup) (xs : List Node)
    (hxs : xs.length = l.length) (g : Address → Node) (k : ℕ) (hk : k < l.length) :
    Fors.fill (l.zip xs) g (secAddr l[k]) = xs[k] := by
  induction l generalizing xs k with
  | nil => cases hk
  | cons A l ih =>
    rw [List.map_cons, List.nodup_cons] at hl
    cases xs with
    | nil => cases hxs
    | cons x xs =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hxs
      rw [List.zip_cons_cons, Fors.fill]
      cases k with
      | zero => simp
      | succ k =>
        have hk' : k < l.length := by simpa using hk
        simp only [List.getElem_cons_succ]
        have hne : secAddr l[k] ≠ secAddr A := fun e =>
          hl.1 (e ▸ List.mem_map_of_mem (List.getElem_mem _))
        rw [Function.update_of_ne hne]
        exact ih hl.2 xs hxs k hk'

/-- The table of the secrets of the twin: the hidden FORS secrets written into the table of the
one-time secrets. -/
noncomputable def secOf (secO : LIdx → Node) (secT : Address → Node) : Address → Node :=
  Fors.fill (leafAddrs.zip (List.ofFn secO)) secT

theorem secOf_secAddr (secO : LIdx → Node) (secT : Address → Node) (k : LIdx) :
    secO k = secOf secO secT (secAddr (leafAddrs.get k)) := by
  rw [secOf, List.get_eq_getElem, fill_zip_secAddr leafAddrs secAddr_leafAddrs_nodup _
    (List.length_ofFn) secT k.val k.isLt, List.getElem_ofFn]

theorem otsOnly_secOf (secO : LIdx → Node) (secT : Address → Node) :
    otsOnly (secOf secO secT) = otsOnly secT := otsOnly_fill _ _

/-- The FORS leaves read from the challenges of the twin are those of the table of its
secrets. -/
theorem leafOfYs_chalVals (g : Table) (S : Node) (secO : LIdx → Node) (secT : Address → Node) :
    leafOfYs (chalVals g S secO) = leafOf (hashesAt g) S (secOf secO secT) := by
  have e1 : chalVals g S secO = leafAddrs.map fun A =>
      ((hashesAt g).F S A (secOf secO secT (secAddr A))).run := by
    rw [chalVals]
    conv_rhs => rw [← List.ofFn_get leafAddrs]
    rw [List.map_ofFn, List.ofFn_eq_map]
    refine List.map_congr_left fun i _ => ?_
    simp only [Function.comp_apply, ← secOf_secAddr]
  have e2 : ((targetsOf (hashesAt g) S (secOf secO secT)).map fun t => (t.1, t.2.2)) =
      leafAddrs.map fun A => (A, ((hashesAt g).F S A (secOf secO secT (secAddr A))).run) := by
    simp only [targetsOf, trip, Fors.hidden, List.map_map]
    rfl
  have e3 : ∀ (l : List Address) (f : Address → Node), l.zip (l.map f) = l.map fun A => (A, f A) := by
    intro l f
    induction l with
    | nil => rfl
    | cons B l ih => rw [List.map_cons, List.zip_cons_cons, List.map_cons, ih]
  funext B
  rw [leafOfYs, leafOf, e1, e2, e3]

/-! ## The win of the real end under a table -/

section Table

variable (g : Table) (mode : Mode) (A : Security.Compression.Adversary)

theorem evalAt_gameOR : simulateQ (evalAt g) (gameOR mode A) = (do
    let S ← ($ᵗ Node : ProbComp Node)
    let sec ← ($ᵗ (LIdx → Node) : ProbComp _)
    (simulateQ (opRealG g S sec) (openBody mode A S)).run fun _ => none) := by
  simp only [gameOR, simulateQ_bind, simulateQ_evalAt_liftM, simulateQ_evalAt_probe, pure_bind,
    evalAt_run_opReal]

theorem run_opRealG_openBody (S : Node) (secO : LIdx → Node) :
    (simulateQ (opRealG g S secO) (openBody mode A S)).run (fun _ => none) = (do
      let secT ← ($ᵗ (Address → Node) : ProbComp _)
      let sib ← ($ᵗ (Address → Vector UInt8 64) : ProbComp _)
      (fun p => ((S, chalVals g S secO, p.1), p.2)) <$>
        (simulateQ (opRealG g S secO) (recdO (stage2O (root3X mode S (otsOnly secT) sib)
          (sgnOX mode S (otsOnly secT) sib (leafOfYs (chalVals g S secO))) mode A S))).run
          fun _ => some false) := by
  have hL : ∀ {α : Type} (p : ProbComp α) (m : OMarks LIdx),
      (simulateQ (opRealG g S secO) (liftO (liftM p : OracleComp xSpec α))).run m =
        (fun a => (a, m)) <$> p := fun p m => by
    rw [opRealG_liftO, simulateQ_evalAt_liftM]
    exact Itsr.run_liftM_state p m
  simp only [openBody, simulateQ_bind, StateT.run_bind, run_opRealG_chals, pure_bind, hL,
    simulateQ_pure, StateT.run_pure, map_eq_bind_pure_comp, Function.comp_def, bind_assoc]

theorem chalVals_getElem? (S : Node) (secO : LIdx → Node) (j : LIdx) :
    (chalVals g S secO)[j.val]? = some ((hashesAt g).F S (leafAddrs.get j) (secO j)).run := by
  simp [chalVals]

/-- **The win of the second stage of the twin under a table and the real end** is the win
`WinQ` against `sgnMid`, with the table of its secrets. -/
theorem prEvent_stage_win (S : Node) (secO : LIdx → Node) (secT : Address → Node)
    (sib : Address → Vector UInt8 64) :
    Pr{let o ← (fun p => ((S, chalVals g S secO, p.1), p.2)) <$>
        (simulateQ (opRealG g S secO) (recdO (stage2O (root3X mode S (otsOnly secT) sib)
          (sgnOX mode S (otsOnly secT) sib (leafOfYs (chalVals g S secO))) mode A S))).run
          fun _ => some false}[WinO o] =
      Pr{let z ← (forgeRun unifS (hashesAt g) (sgnMid (hashesAt g) mode S (secOf secO secT) sib)
          (PublicKey.encode ⟨S, Itsr.rootOf (hashesAt g) mode S (secOf secO secT) sib⟩)
          (stdAdv g A)).run (∅, fun _ => false)}[
        WinQ (hashesAt g) mode S (secOf secO secT) sib z] := by
  set sec' := secOf secO secT with hsec'
  rw [← otsOnly_secOf secO secT, leafOfYs_chalVals g S secO secT, prEvent_map]
  -- The recorded queries are not read.
  set Y := stage2O (root3X mode S (otsOnly sec') sib)
    (sgnOX mode S (otsOnly sec') sib (leafOf (hashesAt g) S sec')) mode A S with hY
  set Z := (simulateQ (opRealG g S secO) (recdO Y)).run (fun _ => some false) with hZ
  have hdrop : Prod.map Prod.fst id <$> Z = (simulateQ (opRealG g S secO) Y).run
      (fun _ => some false) := by
    conv_rhs => rw [← fst_recdO Y]
    rw [simulateQ_map, StateT.run_map]
    rfl
  have e1 : Pr{let p ← Z}[WinO ((S, chalVals g S secO, p.1), p.2)] =
      Pr{let p ← (Prod.map Prod.fst id <$> Z)}[WinO ((S, chalVals g S secO, (p.1, [])), p.2)] := by
    rw [prEvent_map]
    rfl
  rw [e1, hdrop, hY, run_opRealG_stage2O, prEvent_map, rootOf_otsOnly,
    ← (forgeRun_sgnTw_mid g mode S secO sec' (secOf_secAddr secO secT) sib _ _).prEvent_eq,
    prEvent_map]
  congr 2
  funext z
  refine propext ⟨fun ⟨j, x', y, hy, hm, hl⟩ => ⟨j, x', ?_, ?_⟩,
    fun ⟨j, x', hm, hl⟩ => ⟨j, x', _, ?_, ?_, hl⟩⟩
  · simpa [openedOf] using hm
  · rw [chalVals_getElem?, secOf_secAddr secO secT j] at hy
    rw [← Option.some.inj hy] at hl
    exact hl
  · rw [chalVals_getElem?, secOf_secAddr secO secT j]
  · simpa [openedOf] using hm

/-- **The table of the secrets of the twin is uniform.** -/
theorem secOf_evalDistEq {β : Type} (K : (Address → Node) → ProbComp β) :
    (($ᵗ (LIdx → Node) : ProbComp _) >>= fun secO =>
      ($ᵗ (Address → Node) : ProbComp _) >>= fun secT => K (secOf secO secT)) =ᵈ
      (($ᵗ (Address → Node) : ProbComp _) >>= K) := by
  have e : (($ᵗ (LIdx → Node) : ProbComp _) >>= fun secO =>
      ($ᵗ (Address → Node) : ProbComp _) >>= fun secT => K (secOf secO secT)) =
      ((List.ofFn <$> ($ᵗ (Fin leafAddrs.length → Node) : ProbComp _)) >>= fun xs =>
        ($ᵗ (Address → Node) : ProbComp _) >>= fun secT =>
          K (Fors.fill (leafAddrs.zip xs) secT)) := by
    rw [bind_map_left]
    rfl
  rw [e]
  refine ((ofFn_evalDistEq_mapM leafAddrs).bind_left _).trans ?_
  exact fill_evalDistEq leafAddrs secAddr_leafAddrs_nodup fun _ h => K h

theorem prEvent_bind_congrO {α β γ : Type} (mx : ProbComp α) (f : α → ProbComp β)
    (k : α → ProbComp γ) (p : β → Prop) (q : γ → Prop)
    (h : ∀ a, Pr{let y ← f a}[p y] = Pr{let z ← k a}[q z]) :
    Pr{let y ← mx >>= f}[p y] = Pr{let z ← mx >>= k}[q z] := by
  rw [prEvent_bind_eq_tsum, prEvent_bind_eq_tsum]
  exact tsum_congr fun a => by rw [h a]

/-- The second stage against `sgnMid` with the tables of the twin. -/
noncomputable def midTw (S : Node) (secO : LIdx → Node) :
    ProbComp (Node × (Address → Node) × (Address → Vector UInt8 64) ×
      (((Bytes × Bytes) × QueryLog signSpec) × (prfSpec.QueryCache × OSet))) := do
  let secT ← $ᵗ (Address → Node)
  let sib ← $ᵗ (Address → Vector UInt8 64)
  let z ← (forgeRun unifS (hashesAt g) (sgnMid (hashesAt g) mode S (secOf secO secT) sib)
    (PublicKey.encode ⟨S, Itsr.rootOf (hashesAt g) mode S (secOf secO secT) sib⟩)
    (stdAdv g A)).run (∅, fun _ => false)
  pure (S, secOf secO secT, sib, z)

theorem prEvent_body_win (S : Node) (secO : LIdx → Node) :
    Pr{let o ← (simulateQ (opRealG g S secO) (openBody mode A S)).run fun _ => none}[WinO o] =
      Pr{let x ← midTw g mode A S secO}[WinQ (hashesAt g) mode x.1 x.2.1 x.2.2.1 x.2.2.2] := by
  rw [run_opRealG_openBody, midTw]
  refine prEvent_bind_congrO _ _ _ _ _ fun secT => ?_
  refine prEvent_bind_congrO _ _ _ _ _ fun sib => ?_
  rw [prEvent_stage_win, bind_pure_comp, prEvent_map]

/-- **The win of the real end of the twin under a table** is the win against `sgnMid`. -/
theorem prEvent_evalAt_gameOR :
    Pr{let o ← simulateQ (evalAt g) (gameOR mode A)}[WinO o] =
      Pr{let x ← midX (hashesAt g) mode (stdAdv g A)}[WinQ (hashesAt g) mode x.1 x.2.1 x.2.2.1
        x.2.2.2] := by
  rw [evalAt_gameOR]
  have h1 : Pr{let o ← (do
      let S ← ($ᵗ Node : ProbComp Node)
      let sec ← ($ᵗ (LIdx → Node) : ProbComp _)
      (simulateQ (opRealG g S sec) (openBody mode A S)).run fun _ => none)}[WinO o] =
      Pr{let x ← (do
        let S ← ($ᵗ Node : ProbComp Node)
        let sec ← ($ᵗ (LIdx → Node) : ProbComp _)
        midTw g mode A S sec)}[WinQ (hashesAt g) mode x.1 x.2.1 x.2.2.1 x.2.2.2] :=
    prEvent_bind_congrO _ _ _ _ _ fun S =>
      prEvent_bind_congrO _ _ _ _ _ fun secO => prEvent_body_win g mode A S secO
  rw [h1]
  refine EvalDistEq.prEvent_eq ?_ _
  refine EvalDistEq.bind_right _ fun S => ?_
  unfold midTw
  exact secOf_evalDistEq fun sec => (do
    let sib ← ($ᵗ (Address → Vector UInt8 64) : ProbComp _)
    let z ← (forgeRun unifS (hashesAt g) (sgnMid (hashesAt g) mode S sec sib)
      (PublicKey.encode ⟨S, Itsr.rootOf (hashesAt g) mode S sec sib⟩)
      (stdAdv g A)).run (∅, fun _ => false)
    pure (S, sec, sib, z))

end Table

/-- **The average T-openPRE advantage of `redOpen` is at most the win of the real end of the
twin**, with a lazily sampled compression function. -/
theorem avg_openPreAdvantage_le (mode : Mode) (A : Security.Compression.Adversary) :
    avg (fun g => openPreAdvantage (collection (hashesAt g)) (memberF (hashesAt g))
        (redOpen (hashesAt g) mode (stdAdv g A))) ≤
      Pr{let z ← runO (gameOR mode A) OwnedCache.empty}[WinO z.1] := by
  refine (avg_mono fun g => (openPreAdvantage_le_midX (hashesAt g) mode (stdAdv g A)).trans
    (prEvent_evalAt_gameOR g mode A).symm.le).trans (le_of_eq ?_)
  rw [avg_evalAt, prEvent_implR_eq]

end BonsaiProof.Compression
