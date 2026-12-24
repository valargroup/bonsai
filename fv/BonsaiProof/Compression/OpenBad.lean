import BonsaiProof.Compression.OpenHop
import BonsaiProof.Compression.EventAssembly

/-!
# The unrevealed FORS secret as the bad event of the hop with openings

The event `UnrevealedEv` of `game3` is narrower than a win of T-openPRE: the forged secret at a
leaf that no signature reveals is the honest secret. The verification evaluates F at it, so in the
real end of the twin with openings the program makes a compression query at the hidden input of a
challenge that is not opened. In the ideal end that is the bad event of the hop itself, and no hit
of a leaf is counted. So the average probability of `UnrevealedEv` is at most `openErr`, once.

- `WinQS`, `winQS_of_unrevealed`, `expX_evalDistEq_midX`, `prEvent_unrevealed_le_midX`: under
  a table, `UnrevealedEv` of `game3` is at most the event `WinQS` against `sgnMid`: a leaf that
  is not opened, and an evaluation of F at its address and its secret in the trace of the
  verification.
- `WinOS`, `gameORS`: the event of the twin, and the real end of the twin with its hidden
  secrets in the output.
- `prEvent_stage_winS`, `prEvent_body_winS`, `evalAt_gameORS`, `prEvent_evalAt_gameORS`: the
  event of the real end of the twin under a table is `WinQS` against `sgnMid`.
- `badO_of_winOS`: **in the ideal end the event is the bad event of the hop.**
- `prEvent_secret_inner`, `runO_gameORS`, `prEvent_gameORS_le`: the event of the real end is at
  most `openErr`.
- `avg_unrevealed_le`: **the field `Events.unrevealed` with the bound `openErr`.**
-/

open OracleSpec OracleComp ENNReal

namespace BonsaiProof.Compression

open BonsaiSpec BonsaiSpec.Scheme BonsaiSpec.Concrete.Blake2 BonsaiSpec.Security
  BonsaiSpec.Security.Compression BonsaiSpec.Security.Notions BonsaiProof.Scheme
  BonsaiProof.StandardModel BonsaiProof.StandardModel.Fors BonsaiProof.ROM

/-! ## The event against `sgnMid` -/

/-- **The honest secret at a leaf that is not opened, in the terms of the second stage**: a
leaf that is not opened, and an evaluation of F at its address and at its secret in the trace
of the verification. -/
def WinQS (H : Hashes Id) (mode : Mode) (S : Node) (sec : Address → Node)
    (sib : Address → Vector UInt8 64)
    (z : ((Bytes × Bytes) × QueryLog signSpec) × (prfSpec.QueryCache × OSet)) : Prop :=
  ∃ j : LIdx, z.2.2 j = false ∧
    lookupF (vtr H mode S sec sib z.1) S (leafAddrs.get j) (sec (secAddr (leafAddrs.get j))) =
      some (H.F S (leafAddrs.get j) (sec (secAddr (leafAddrs.get j)))).run

/-- **An unrevealed honest secret on a run of `expX` is the event `WinQS`.** -/
theorem winQS_of_unrevealed (H : Hashes Id) (mode : Mode) (S : Node) (sec : Address → Node)
    (sib : Address → Vector UInt8 64)
    (z : ((Bytes × Bytes) × QueryLog signSpec) × (prfSpec.QueryCache × List ℕ))
    (hinv : OInv H mode S sec sib z.1.2 z.2)
    (hev : UnrevealedEv H mode (Itsr.dataO H mode (S, sec, sib, z.1))) :
    WinQS H mode S sec sib (z.1, (z.2.1, setOf z.2.2)) := by
  obtain ⟨⟨⟨M, sig⟩, signed⟩, c, log⟩ := z
  have hw := unrevealed_win H mode (S, sec, sib, (M, sig), signed) (c, log) hinv hev
  obtain ⟨σ, t, hσ, hout, hsec⟩ := unrevealed_secret H mode S sec sib M sig signed hev
  generalize hD : digest H σ.R ⟨S, Itsr.rootOf H mode S sec sib⟩ M = D at hout hsec
  have hA0 : (position 0 (positionJ D)).forsNode 0 (forsIndex (forsIndices D) t) ∈ leafAddrs :=
    forsNode_mem_leafAddrs _ (forsIndex_lt (forsIndices_lt D) t)
  dsimp only at hw
  rw [hout] at hw
  simp only [winOpen, targetsOf_getElem? H S sec hA0, Bool.and_eq_true, decide_eq_true_eq] at hw
  obtain ⟨⟨hnot, -⟩, -⟩ := hw
  refine ⟨⟨leafAddrs.idxOf ((position 0 (positionJ D)).forsNode 0 (forsIndex (forsIndices D) t)),
    List.idxOf_lt_length_iff.2 hA0⟩, ?_, ?_⟩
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
    rw [htr, ← hsec]
    have e := lookupF_forsLeaf H ⟨S, Itsr.rootOf H mode S sec sib⟩ M σ t
    rw [hD] at e
    exact e

/-- The run of `expX` with the set of the opened leaves is the run against `sgnMid`. -/
theorem expX_evalDistEq_midX (H : Hashes Id) (mode : Mode) (A : StandardModel.Adversary) :
    (fun w : Itsr.RedData × (prfSpec.QueryCache × List ℕ) =>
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

/-- **The unrevealed FORS secret of `game3` is at most the event `WinQS` against `sgnMid`.** -/
theorem prEvent_unrevealed_le_midX (H : Hashes Id) (mode : Mode) (A : StandardModel.Adversary) :
    Pr{let o ← game3 H mode A}[UnrevealedEv H mode o] ≤
      Pr{let x ← midX H mode A}[WinQS H mode x.1 x.2.1 x.2.2.1 x.2.2.2] := by
  rw [prEvent_unrevealed_eq_expX]
  refine (prEvent_mono_of_support _ _ (fun w => WinQS H mode w.1.1 w.1.2.1 w.1.2.2.1
    (w.1.2.2.2, (w.2.1, setOf w.2.2))) fun w hw h => ?_).trans (le_of_eq ?_)
  · simp only [expX, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hw
    obtain ⟨S, -, sec, -, sib, -, z, hz, rfl⟩ := hw
    exact winQS_of_unrevealed H mode S sec sib z
      (Fors.forgeRun_sgnF_inv H mode A S sec sib _ z hz) h
  · rw [← (expX_evalDistEq_midX H mode A).prEvent_eq, prEvent_map]

/-! ## The event of the twin -/

/-- **The honest secret at a leaf that is not opened, in the twin**: a leaf whose challenge is
not opened, and an evaluation of F at its address and at its hidden secret in the trace of the
verification whose value is the challenge. -/
def WinOS (secO : LIdx → Node) (o : OpenOut × OMarks LIdx) : Prop :=
  ∃ (j : LIdx) (y : Node), o.1.2.1[j.val]? = some y ∧ o.2 j ≠ some true ∧
    lookupF o.1.2.2.1.2.2.2 o.1.1 (leafAddrs.get j) (secO j) = some y

/-- **The real end of the twin with its hidden secrets**: `gameOR` with the hidden FORS secrets
in the output. -/
noncomputable def gameORS (mode : Mode) (A : Security.Compression.Adversary) :
    OracleComp xSpec ((LIdx → Node) × (OpenOut × OMarks LIdx)) := do
  let S ← liftM ($ᵗ Node : ProbComp Node)
  let _ ← probe S
  let sec ← liftM ($ᵗ (LIdx → Node) : ProbComp _)
  (fun o => (sec, o)) <$> (simulateQ (opReal S sec) (openBody mode A S)).run fun _ => none

section Table

variable (g : Table) (mode : Mode) (A : Security.Compression.Adversary)

/-- **The event of the second stage of the twin under a table and the real end** is the event
`WinQS` against `sgnMid`, with the table of its secrets. -/
theorem prEvent_stage_winS (S : Node) (secO : LIdx → Node) (secT : Address → Node)
    (sib : Address → Vector UInt8 64) :
    Pr{let o ← (fun p => ((S, chalVals g S secO, p.1), p.2)) <$>
        (simulateQ (opRealG g S secO) (recdO (stage2O (root3X mode S (otsOnly secT) sib)
          (sgnOX mode S (otsOnly secT) sib (leafOfYs (chalVals g S secO))) mode A S))).run
          fun _ => some false}[WinOS secO o] =
      Pr{let z ← (forgeRun unifS (hashesAt g) (sgnMid (hashesAt g) mode S (secOf secO secT) sib)
          (PublicKey.encode ⟨S, Itsr.rootOf (hashesAt g) mode S (secOf secO secT) sib⟩)
          (stdAdv g A)).run (∅, fun _ => false)}[
        WinQS (hashesAt g) mode S (secOf secO secT) sib z] := by
  rw [← otsOnly_secOf secO secT, leafOfYs_chalVals g S secO secT, prEvent_map]
  -- The recorded queries are not read.
  set Y := stage2O (root3X mode S (otsOnly (secOf secO secT)) sib)
    (sgnOX mode S (otsOnly (secOf secO secT)) sib
      (leafOf (hashesAt g) S (secOf secO secT))) mode A S with hY
  set Z := (simulateQ (opRealG g S secO) (recdO Y)).run (fun _ => some false) with hZ
  have hdrop : Prod.map Prod.fst id <$> Z = (simulateQ (opRealG g S secO) Y).run
      (fun _ => some false) := by
    conv_rhs => rw [← fst_recdO Y]
    rw [simulateQ_map, StateT.run_map]
    rfl
  have e1 : Pr{let p ← Z}[WinOS secO ((S, chalVals g S secO, p.1), p.2)] =
      Pr{let p ← (Prod.map Prod.fst id <$> Z)}[
        WinOS secO ((S, chalVals g S secO, (p.1, [])), p.2)] := by
    rw [prEvent_map]
    rfl
  rw [e1, hdrop, hY, run_opRealG_stage2O, prEvent_map, rootOf_otsOnly,
    ← (forgeRun_sgnTw_mid g mode S secO (secOf secO secT) (secOf_secAddr secO secT) sib _
      _).prEvent_eq,
    prEvent_map]
  congr 2
  funext z
  refine propext ⟨fun ⟨j, y, hy, hm, hl⟩ => ⟨j, ?_, ?_⟩, fun ⟨j, hm, hl⟩ =>
    ⟨j, ((hashesAt g).F S (leafAddrs.get j) (secO j)).run, ?_, ?_, ?_⟩⟩
  · simpa [openedOf] using hm
  · rw [chalVals_getElem?] at hy
    rw [← Option.some.inj hy] at hl
    rw [← secOf_secAddr secO secT j]
    exact hl
  · exact chalVals_getElem? g S secO j
  · simpa [openedOf] using hm
  · rw [← secOf_secAddr secO secT j] at hl
    exact hl

theorem prEvent_body_winS (S : Node) (secO : LIdx → Node) :
    Pr{let o ← (simulateQ (opRealG g S secO) (openBody mode A S)).run fun _ => none}[
        WinOS secO o] =
      Pr{let x ← midTw g mode A S secO}[WinQS (hashesAt g) mode x.1 x.2.1 x.2.2.1 x.2.2.2] := by
  rw [run_opRealG_openBody, midTw]
  refine prEvent_bind_congrO _ _ _ _ _ fun secT => ?_
  refine prEvent_bind_congrO _ _ _ _ _ fun sib => ?_
  rw [prEvent_stage_winS, bind_pure_comp, prEvent_map]

theorem evalAt_gameORS : simulateQ (evalAt g) (gameORS mode A) = (do
    let S ← ($ᵗ Node : ProbComp Node)
    let sec ← ($ᵗ (LIdx → Node) : ProbComp _)
    (fun o => (sec, o)) <$> (simulateQ (opRealG g S sec) (openBody mode A S)).run
      fun _ => none) := by
  simp only [gameORS, simulateQ_bind, simulateQ_evalAt_liftM, simulateQ_evalAt_probe, pure_bind,
    simulateQ_map, evalAt_run_opReal]

/-- **The event of the real end of the twin under a table** is the event `WinQS` against
`sgnMid`. -/
theorem prEvent_evalAt_gameORS :
    Pr{let w ← simulateQ (evalAt g) (gameORS mode A)}[WinOS w.1 w.2] =
      Pr{let x ← midX (hashesAt g) mode (stdAdv g A)}[WinQS (hashesAt g) mode x.1 x.2.1 x.2.2.1
        x.2.2.2] := by
  rw [evalAt_gameORS]
  have h1 : Pr{let w ← (do
      let S ← ($ᵗ Node : ProbComp Node)
      let sec ← ($ᵗ (LIdx → Node) : ProbComp _)
      (fun o => (sec, o)) <$> (simulateQ (opRealG g S sec) (openBody mode A S)).run
        fun _ => none)}[WinOS w.1 w.2] =
      Pr{let x ← (do
        let S ← ($ᵗ Node : ProbComp Node)
        let sec ← ($ᵗ (LIdx → Node) : ProbComp _)
        midTw g mode A S sec)}[WinQS (hashesAt g) mode x.1 x.2.1 x.2.2.1 x.2.2.2] :=
    prEvent_bind_congrO _ _ _ _ _ fun S =>
      prEvent_bind_congrO _ _ _ _ _ fun secO => by
        rw [prEvent_map]
        exact prEvent_body_winS g mode A S secO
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

/-! ## The ideal end: the event is the bad event -/

theorem eq_some_false_of_ne {o : Option Bool} (h1 : o ≠ none) (h2 : o ≠ some true) :
    o = some false := by
  rcases o with _ | _ | _
  · exact absurd rfl h1
  · rfl
  · exact absurd rfl h2

/-- **In the ideal end of the twin the event is the bad event of the hop.** An evaluation of F
at the address of a leaf and at its hidden secret, in the trace of the verification, is a
compression of the table at the point of the leaf under its secret; if the challenge of the
leaf is not opened, that is `BadO`. -/
theorem badO_of_winOS (mode : Mode) (A : Security.Compression.Adversary) (S : Node)
    {cv : Vector UInt32 8} {sec : LIdx → Node} {s₁ : OCache}
    (hcv : s₁.cache (.blake2s (seedQuery S)) = some cv) {z : OpenOut × OState LIdx}
    (hz : z ∈ support ((simulateQ (idealO (ptO cv) sec) (simulateQ wrapO (openBody mode A S))).run
      ((s₁, ∅), fun _ => none, false)))
    (hw : WinOS sec (z.1, z.2.2.1)) : BadO (ptO cv) sec z.2 := by
  -- Invariants of the whole run.
  have hseed : z.2.1.1.cache (.blake2s (seedQuery S)) = some cv :=
    OracleComp.simulateQ_run_preservesInv _ _
      (preservesInv_cacheAt (ptO cv) sec (.blake2s (seedQuery S)) cv) _ _ hcv z hz
  -- The challenges.
  unfold openBody at hz
  rw [simulateQ_bind, simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hz
  obtain ⟨w1, hw1, hz⟩ := hz
  obtain ⟨-, -, hch, -⟩ := chalMapM_ideal cv sec _ (List.nodup_finRange _) _
    (fun _ _ => rfl) hw1
  have hkinv : KInvO w1.2.1.2 z.2 :=
    OracleComp.simulateQ_run_preservesInv _ _ (preservesInv_kInvO (ptO cv) sec w1.2.1.2) _ _
      ⟨fun i => by simp [(hch i (List.mem_finRange i)).2], rfl⟩ z hz
  -- The verification.
  generalize ($ᵗ (Address → Node) : ProbComp (Address → Node)) = pT at hz
  generalize ($ᵗ (Address → Vector UInt8 64) : ProbComp (Address → Vector UInt8 64)) = pS at hz
  simp only [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hz
  obtain ⟨w2, -, w3, -, w4, hw4, hz⟩ := hz
  simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
  have hw4' := mem_support_idealO_recdO cv sec _ _ hw4
  unfold stage2O at hw4'
  simp only [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hw4'
  obtain ⟨v1, -, v2, -, v3, hv3, hw4'⟩ := hw4'
  simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hw4'
  rw [run_idealO_liftO, support_map] at hv3
  obtain ⟨x, hx, rfl⟩ := hv3
  have hholds := entries_of_logging (P := HoldsF)
    (fun _ _ _ h hle S A X y hq => (h S A X y hq).mono hle) holdsF_query
    (g := fun _ _ H => verifyMsg H (PublicKey.encode ⟨S, v1.1⟩) v2.1.1.1.1 v2.1.1.1.2)
    ⟨fun F H => map_verifyMsg F H _ _ _⟩ _ hx
  -- The event.
  obtain ⟨j, y, hy, hmj, hl⟩ := hw
  subst hz
  obtain ⟨e1, e2⟩ := Prod.mk.inj hw4'
  simp only at hy hmj hl hseed hkinv e1 e2 ⊢
  rw [e1] at hl
  rw [e2] at hseed hkinv hmj ⊢
  simp only at hseed hkinv hmj ⊢
  have hmem := mem_of_lookup hl
  obtain ⟨cv', u, hc1, hc2, -⟩ := hholds _ hmem S (leafAddrs.get j) (sec j) y rfl
  rw [hseed] at hc1
  obtain rfl := Option.some.inj hc1
  change x.2.cache (.blake2s (ptO cv j (sec j))) = some u at hc2
  exact .inr ⟨j, eq_some_false_of_ne (hkinv.1 j) hmj, by rw [hc2]; exact Option.some_ne_none u⟩

/-! ## The hop -/

section Inner

variable (mode : Mode) (A : Security.Compression.Adversary) (S : Node) {cv : Vector UInt32 8}
  {s₁ : OCache}

/-- **The hop with openings for the event**, from the table after the honest hash under the
public seed: the event of the real end is at most `2^-160` times the expected number of
compression queries of the program at a FORS leaf in the ideal end. -/
theorem prEvent_secret_inner (hcv : s₁.cache (.blake2s (seedQuery S)) = some cv)
    (hcov : s₁.Covered) (hout : LogOutside fShape s₁) :
    Pr{let z ← (($ᵗ (LIdx → Node) : ProbComp _) >>= fun sec =>
        (fun z => ((sec, z.1), z.2)) <$>
          runO ((simulateQ (opReal S sec) (openBody mode A S)).run fun _ => none) s₁)}[
        WinOS z.1.1 z.1.2] ≤
      1 / 2 ^ 160 * ∑' z, Pr{let u ← (($ᵗ (LIdx → Node) : ProbComp _) >>= fun sec =>
          (simulateQ (idealO (ptO cv) sec) (simulateQ wrapO (openBody mode A S))).run
            ((s₁, ∅), fun _ => none, false))}[u = z] *
        (z.2.1.1.log.countP fun e => !e.1 && fShape e.2 : ℕ) := by
  have hinj : ∀ (i i' : LIdx) (s s' : Node), ptO cv i s = ptO cv i' s' → i = i' :=
    fun _ _ _ _ h => (ptO_inj h).1
  set oa := simulateQ wrapO (openBody mode A S) with hoa
  set E := ∑' z, Pr{let u ← (($ᵗ (LIdx → Node) : ProbComp _) >>= fun sec =>
      (simulateQ (idealO (ptO cv) sec) oa).run ((s₁, ∅), fun _ => none, false))}[u = z] *
    ((z.2.1.1.log.countP fun e => !e.1 && fShape e.2 : ℕ) : ℝ≥0∞) with hE
  -- The real end over single compressions.
  have h1 : Pr{let z ← (($ᵗ (LIdx → Node) : ProbComp _) >>= fun sec =>
      (fun z => ((sec, z.1), z.2)) <$>
        runO ((simulateQ (opReal S sec) (openBody mode A S)).run fun _ => none) s₁)}[
      WinOS z.1.1 z.1.2] =
      Pr{let sec ← ($ᵗ (LIdx → Node) : ProbComp _); let z ← ((simulateQ (realO (ptO cv) sec) oa).run
        (s₁, fun _ => none))}[WinOS sec (z.1, z.2.2)] := by
    simp only [map_bind, Functor.map_map]
    refine prEvent_bind_congr_of_support _ _ _ fun sec _ => ?_
    have h := (real_evalDistEqO S sec cv (openBody mode A S) s₁ (fun _ => none) hcv).prEvent_eq
      fun w => WinOS sec (w.1, w.2.2)
    rw [prEvent_map, prEvent_map] at h
    exact h.symm
  -- The hop: the event is bad in the ideal end.
  have h2 := prEvent_realO_le_badM (pt := ptO cv) hinj (ε := 1 / 2 ^ 160)
    (prEvent_ptO_le cv) fShape (fShape_ptO cv) oa s₁ hcov (fun sec w => WinOS sec (w.1, w.2.2))
    fun sec z hz hw => badO_of_winOS mode A S hcv hz hw
  -- The logged points of the class are the program's.
  have h5 : ∑' z, Pr{let u ← (($ᵗ (LIdx → Node) : ProbComp _) >>= fun sec =>
      (simulateQ (idealO (ptO cv) sec) oa).run (initD (I := LIdx) (Sct := Node) s₁).1)}[u = z] *
        ((z.2.1.1.log.countP fun e => fShape e.2 : ℕ) : ℝ≥0∞) = E := by
    refine tsum_prEvent_mul_congr_of_support _ fun z hz => ?_
    rw [mem_support_bind_iff] at hz
    obtain ⟨sec, -, hz⟩ := hz
    rw [countP_of_logOutside (logOutside_idealO (safeOO_wrapO (safeO_openBody mode A S)) hout hz)]
  rw [h1]
  refine h2.trans ?_
  rw [h5]

end Inner

theorem runO_gameORS (mode : Mode) (A : Security.Compression.Adversary) :
    runO (gameORS mode A) OwnedCache.empty = (do
      let S ← ($ᵗ Node : ProbComp Node)
      let z₁ ← runO (probe S) OwnedCache.empty
      ($ᵗ (LIdx → Node) : ProbComp _) >>= fun sec =>
        (fun z => ((sec, z.1), z.2)) <$>
          runO ((simulateQ (opReal S sec) (openBody mode A S)).run fun _ => none) z₁.2) := by
  simp only [gameORS, runO_bind, runO_liftM, bind_map_left, runO_map]

/-- **The event of the real end of the twin is at most `openErr`.** -/
theorem prEvent_gameORS_le (mode : Mode) (A : Security.Compression.Adversary) :
    Pr{let z ← runO (gameORS mode A) OwnedCache.empty}[WinOS z.1.1 z.1.2] ≤ openErr mode A := by
  rw [runO_gameORS, openErr]
  unfold openRunI
  refine prEvent_bind_le_mul_tsum _ _ _ _ _ _ fun S _ => ?_
  refine prEvent_bind_le_mul_tsum _ _ _ _ _ _ fun z₁ hz₁ => ?_
  obtain ⟨⟨cv, hcv⟩, hcov⟩ := probe_spec S hz₁
  have hcv' : cvOf S z₁.2 = cv := by rw [cvOf, hcv]; rfl
  have hout : LogOutside fShape z₁.2 := logOutside_probe_F S hz₁
  have h := prEvent_secret_inner mode A S hcv hcov hout
  rw [hcv']
  exact h

/-- **`Events.unrevealed`: the unrevealed FORS secrets in the compression model**, at most
`openErr`. -/
theorem avg_unrevealed_le (mode : Mode) (A : Security.Compression.Adversary) :
    avgEv mode A (fun H mode o => UnrevealedEv H mode o ∧ ¬ AnyExhaustedEv H mode o) ≤
      openErr mode A := by
  have h : ∀ g, Pr{let o ← game3 (hashesAt g) mode (stdAdv g A)}[
      UnrevealedEv (hashesAt g) mode o ∧ ¬ AnyExhaustedEv (hashesAt g) mode o] ≤
      Pr{let w ← simulateQ (evalAt g) (gameORS mode A)}[WinOS w.1 w.2] := fun g =>
    (prEvent_mono_of_support _ _ _ fun _ _ h => h.1).trans
      ((prEvent_unrevealed_le_midX (hashesAt g) mode (stdAdv g A)).trans
        (prEvent_evalAt_gameORS g mode A).symm.le)
  refine (avg_mono h).trans ?_
  rw [avg_evalAt, prEvent_implR_eq]
  exact prEvent_gameORS_le mode A

end BonsaiProof.Compression
