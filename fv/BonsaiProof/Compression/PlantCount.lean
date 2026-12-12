import BonsaiProof.Compression.PlantWin

/-!
# The class count of the twin of `plantRed` and `Hops.tree`

The first stage of the twin makes no compression query of its own, and its recorded second stage
under a table is that of `game3`. So its class count is at most the recorded count of `game3`.

- `noDir_allStructureLog`, `clsCount_plantFirst`, `clsCount_plantTwin_le`: the logged queries of a
  run are at most the recorded ones.
- `outP`, `plantCountW`, `classCount_plantTwin_le`: the recorded count of the twin.
- `prEvent_outP_eq`, `plantCountW_le`: it is the recorded count of `game3`, for every memo class
  (`MemoOk`).
- `hop_tree`: **`Hops.tree`.**
-/

open OracleSpec OracleComp ENNReal

namespace BonsaiProof.Compression

open BonsaiSpec BonsaiSpec.Scheme BonsaiSpec.Concrete.Blake2 BonsaiSpec.Security
  BonsaiSpec.Security.Compression BonsaiSpec.Security.Notions BonsaiProof.Scheme
  BonsaiProof.StandardModel BonsaiProof.ROM

variable (mode : Mode) (A : Security.Compression.Adversary) (mc : Point → Bool)

theorem noDir_allStructureLog (S : Node) (sec : Address → Node)
    (sib : Address → Vector UInt8 64) :
    AllQueriesSatisfy ((allStructure (hkX S sec sib).logging (seeds0 mode S)).run #[]) NoDirX := by
  have e := Natural.eq_simulateQ (natural_allStructure (seeds0 mode S))
    (m := StateT (Array Scheme.Query) (OracleComp xSpec)) (hkX S sec sib).logging
  rw [e]
  refine (allQ_callPt_allStructure (seeds0 mode S)).simulateQ_run (fun t _ L => ?_) #[]
  change AllQueriesSatisfy (((hkX S sec sib).logging.query t).run L) NoDirX
  rw [logging_query_run]
  exact (allQueriesSatisfy_map_iff _ _ _).2 (noDir_hkX S sec sib t)

/-- The first stage logs no compression query of its own. -/
theorem clsCount_plantFirst (cls : Security.Compression.Query → Bool) {y : PFirst × OCache}
    (hy : y ∈ support (runO (plantFirst mode) OwnedCache.empty)) : clsCount cls y.2 = 0 := by
  unfold plantFirst at hy
  rw [runO_bind, runO_liftM, bind_map_left] at hy
  obtain ⟨S, -, hy⟩ := (mem_support_bind_iff _ _ _).mp hy
  rw [runO_bind, runO_liftM, bind_map_left] at hy
  obtain ⟨sec, -, hy⟩ := (mem_support_bind_iff _ _ _).mp hy
  rw [runO_bind, runO_liftM, bind_map_left] at hy
  obtain ⟨sib, -, hy⟩ := (mem_support_bind_iff _ _ _).mp hy
  rw [runO_bind] at hy
  obtain ⟨z, hz, hy⟩ := (mem_support_bind_iff _ _ _).mp hy
  rw [runO_pure, support_pure, Set.mem_singleton_iff] at hy
  subst hy
  have h := clsCount_le_of_noDir cls (noDir_allStructureLog mode S sec sib) hz
  have h0 : clsCount cls OwnedCache.empty = 0 := rfl
  exact Nat.le_zero.1 (h.trans (le_of_eq h0))

/-- The logged compression queries of a run of the twin are at most the recorded ones. -/
theorem clsCount_plantTwin_le (cls : Security.Compression.Query → Bool)
    {z : (PFirst × (Stage2Out × RecL)) × OCache}
    (hz : z ∈ support (runO (plantTwin mc mode A) OwnedCache.empty)) :
    clsCount cls z.2 ≤ z.1.2.2.countP cls := by
  unfold plantTwin at hz
  rw [runO_bind, mem_support_bind_iff] at hz
  obtain ⟨y₁, hy₁, hz⟩ := hz
  rw [runO_map, support_map] at hz
  obtain ⟨w, hw, rfl⟩ := hz
  have h1 : clsCount cls y₁.2 = 0 := clsCount_plantFirst mode cls hy₁
  have h2 := count_le_of_mem_support_runO_rec cls _ [] y₁.2 hw
  simpa [h1] using h2

/-- The output of the twin with a lazily sampled compression function. -/
noncomputable def outP : ProbComp (PFirst × (Stage2Out × RecL)) :=
  (simulateQ implR (plantTwin mc mode A)).run' ∅

/-- The weighted count of the recorded compression queries of the twin. -/
noncomputable def plantCountW (wt : Security.Compression.Query → ℕ) : ℝ≥0∞ :=
  ∑' z, Pr{let u ← outP mode A mc}[u = z] * (wtSum wt z.2.2 : ℝ≥0∞)

theorem classCount_plantTwin_le (cls : Security.Compression.Query → Bool) :
    classCount cls (plantTwin mc mode A) ≤
      plantCountW mode A mc (fun x => if cls x = true then 1 else 0) := by
  rw [classCount, plantCountW, outP, run'_implR_eq, tsum_prEvent_map_mul]
  refine tsum_prEvent_mul_le_tsum_of_support _ fun z hz => ?_
  rw [freshClassCount_pF, wtSum_ind]
  exact Nat.cast_le.2 (clsCount_plantTwin_le mode A mc cls hz)

/-- **An event of the recorded queries of the twin has the probability it has in `game3`.** -/
theorem prEvent_outP_eq {mc : Point → Bool} (hm : MemoOk mc) (E : RecL → Prop) :
    Pr{let z ← outP mode A mc}[E z.2.2] = Pr{let z ← out3 mode A}[E z.2] := by
  rw [outP, out3, ← avg_evalAt, ← avg_evalAt]
  refine avg_congr fun g => ?_
  rw [simulateQ_evalAt_plantTwin g mode A hm]
  unfold g3O
  simp only [simulateQ_bind, simulateQ_evalAt_liftM, simulateQ_evalAt_probe, pure_bind]
  have e1 : ∀ (X : ProbComp (Node × (Address → Node) × (Address → Vector UInt8 64)))
      (Y : Node × (Address → Node) × (Address → Vector UInt8 64) → ProbComp (Stage2Out × RecL)),
      Pr{let z ← X >>= fun x => (fun b => (((x.1, x.2.1, x.2.2, trOf g mode x.1 x.2.1 x.2.2) :
        PFirst), b)) <$> Y x}[E z.2.2] = Pr{let z ← X >>= Y}[E z.2] := fun X Y => by
    rw [← prEvent_map (X >>= Y) Prod.snd]
    rw [← prEvent_map (X >>= fun x => (fun b => (((x.1, x.2.1, x.2.2, trOf g mode x.1 x.2.1 x.2.2) :
        PFirst), b)) <$> Y x) (fun z => z.2.2)]
    simp only [map_bind, Functor.map_map]
  have e2 := e1 (do
      let S ← ($ᵗ Node : ProbComp Node)
      let sec ← ($ᵗ (Address → Node) : ProbComp _)
      let sib ← ($ᵗ (Address → Vector UInt8 64) : ProbComp _)
      pure (S, sec, sib)) fun x => simulateQ (evalAt g) (recd (g3Stage mode A x.2.1 x.2.2 x.1))
  simp only [bind_assoc, pure_bind] at e2
  exact e2

/-- The recorded list of the twin has at most `q` entries. -/
theorem length_outP_le {q qs : ℕ} (hA : A.QueryBound q qs) {z : PFirst × (Stage2Out × RecL)}
    (hz : z ∈ support (outP mode A mc)) : z.2.2.length ≤ q := by
  rw [outP, run'_implR_eq, support_map] at hz
  obtain ⟨y, hy, rfl⟩ := hz
  unfold plantTwin at hy
  rw [runO_bind, mem_support_bind_iff] at hy
  obtain ⟨y₁, -, hy⟩ := hy
  rw [runO_map, support_map] at hy
  obtain ⟨w, hw, rfl⟩ := hy
  have h := length_le_of_mem_support_runO_rec (isQueryBoundP_stage2 (direct_rootM mc mode _)
    (direct_sgnM mc mode _) hA mode _) [] _ hw
  simpa using h

/-- **The recorded count of the twin is at most that of `game3`.** -/
theorem plantCountW_le {mc : Point → Bool} (hm : MemoOk mc) {q qs : ℕ} (hA : A.QueryBound q qs)
    {wt : Security.Compression.Query → ℕ} {W : ℕ} (hW : ∀ x, wt x ≤ W) :
    plantCountW mode A mc wt ≤ g3CountW mode A wt := by
  have h := tsum_mul_le_add_of_prEvent_le (outP mode A mc) (out3 mode A) (fun z => wtSum wt z.2.2)
    (fun z => wtSum wt z.2) (W * q)
    (fun z hz => (wtSum_le hW z.2.2).trans (Nat.mul_le_mul_left W (length_outP_le mode A mc hA hz)))
    0 fun j => by
      rw [prEvent_outP_eq mode A hm (fun L => j < wtSum wt L), add_zero]
  rw [mul_zero, add_zero] at h
  exact h

/-- **`Hops.tree`: SM-TCR of H against `plantRed` in the compression model**, with the recorded
count of `game3` of the final compressions of H. -/
theorem hop_tree {q qs : ℕ} (hA : A.QueryBound q qs) :
    avg (fun g => tcrAdvantage (collection (hashesAt g)) (memberH (hashesAt g))
        (redTreeColl (hashesAt g) mode (stdAdv g A))) ≤
      1 / 2 ^ 160 * g3CountW mode A (fun x => if hShape x = true then 1 else 0) :=
  (avg_tcrAdvantage_tree_le mode A).trans (mul_le_mul_right
    ((classCount_plantTwin_le mode A clsH hShape).trans
      (plantCountW_le mode A memoOk_clsH hA (W := 1) fun x => by split <;> simp)) _)

end BonsaiProof.Compression
