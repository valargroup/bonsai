import BonsaiProof.Compression.TcrTwin

/-!
# The class count of the twin of `tcrRed` in the last hybrid

The twin of SM-TCR against `tcrRed` records the compression queries of its second stage. Under
every table its first stage is the first stage of the game of the last hybrid
(`tcrRed_choose_evalDistEq`), and its recorded second stage is that of the SM-UD adversary of
hybrid 5, so its weighted counts are those of hybrid 6.

- `clsCount_tcrTwin_le`, `classCount_tcrTwin_le`: the class count of the twin is at most the
  expected recorded count `tcrCountW`.
- `prEvent_cntT_eq`: the tails of a recorded count in the twin and in hybrid 6 are equal.
- `tcrCountW_le`: **`tcrCountW wt ≤ udCountW 5 wt`**.
-/

open OracleSpec OracleComp ENNReal

namespace BonsaiProof.Compression

open BonsaiSpec BonsaiSpec.Scheme BonsaiSpec.Security BonsaiSpec.Security.Notions
  BonsaiProof.Scheme BonsaiProof.Generic BonsaiProof.Generic.Wots BonsaiProof.StandardModel
  BonsaiProof.StandardModel.Collection BonsaiProof.StandardModel.Wots BonsaiProof.ROM

attribute [local irreducible] Wots.choose

/-- The weighted count of the recorded compression queries of the twin. -/
def cntT (wt : Security.Compression.Query → ℕ) : Option (Stage2Out × RecL) → ℕ
  | some y => wtSum wt y.2
  | none => 0

/-! ## The class count and the recorded count -/

theorem noDir_evalX (S : Node) (q : Notions.Query) : AllQueriesSatisfy (evalX S q) NoDirX := by
  cases q with
  | F a x => exact noDir_honQ _
  | G a V c => exact noDir_honQ _
  | H a L R => exact noDir_honQ _
  | T a X => exact (allQueriesSatisfy_map_iff _ _ _).2 (noDir_honQ _)

theorem noDir_stageT (S : Node) (t : tcrStage.Domain) (r : TcrRec) :
    AllQueriesSatisfy ((stageT S t).run r) NoDirX := by
  rcases t with n | q | q
  · exact (allQueriesSatisfy_map_iff _ _ _).2 ((allQueriesSatisfy_query_iff _ _).2 rfl)
  · exact (allQueriesSatisfy_map_iff _ _ _).2 (noDir_honQ _)
  · exact (allQueriesSatisfy_map_iff _ _ _).2 (noDir_evalX S q)

theorem noDir_mapM_F (S : Node) (l : List (Address × Node)) :
    AllQueriesSatisfy (l.mapM fun t => hashesX.F S t.1 t.2) NoDirX := by
  induction l with
  | nil => exact allQueriesSatisfy_pure _ _
  | cons t l ih =>
    rw [List.mapM_cons]
    exact allQueriesSatisfy_bind (noDir_honQ _) fun _ =>
      allQueriesSatisfy_bind ih fun _ => allQueriesSatisfy_pure _ _

/-- **The first stage makes no compression query.** -/
theorem noDir_stage1T {σ : Type} (choose : OracleComp tcrStage σ) :
    AllQueriesSatisfy (stage1T choose) NoDirX := by
  unfold stage1T
  exact allQueriesSatisfy_bind (noDir_liftM _) fun S =>
    allQueriesSatisfy_bind (allQ_run_of_step (stageT S) NoDirX (noDir_stageT S) choose _)
      fun z => allQueriesSatisfy_bind (noDir_mapM_F S _) fun _ => allQueriesSatisfy_pure _ _

/-- The logged compression queries of a class in a run of the twin are at most the recorded
ones. -/
theorem clsCount_tcrTwin_le (mode : Mode) (A : Security.Compression.Adversary)
    (cls : Security.Compression.Query → Bool)
    {z : (TcrOut UdSt × Option (Stage2Out × RecL)) × OCache}
    (hz : z ∈ support (runO (tcrTwin mode A) OwnedCache.empty)) :
    clsCount cls z.2 ≤ cntT (fun x => if cls x = true then 1 else 0) z.1.2 := by
  unfold tcrTwin tcrGameT at hz
  rw [runO_bind, mem_support_bind_iff] at hz
  obtain ⟨y, hy, hz⟩ := hz
  have h1 : clsCount cls y.2 = 0 :=
    Nat.le_zero.1 (clsCount_le_of_noDir cls (noDir_stage1T _) hy)
  rw [runO_map, support_map] at hz
  obtain ⟨w, hw, rfl⟩ := hz
  unfold tcrOb at hw
  split at hw
  · rw [runO_map, support_map] at hw
    obtain ⟨w', hw', rfl⟩ := hw
    have h2 := count_le_of_mem_support_runO_rec cls _ [] y.2 hw'
    simp only [List.countP_nil, add_zero, h1, zero_add] at h2
    simpa [cntT, wtSum_ind] using h2
  · rw [runO_pure, support_pure, Set.mem_singleton_iff] at hw
    subst hw
    simp [h1]

section Lazy

variable (mode : Mode) (A : Security.Compression.Adversary)

/-- The output of the twin with a lazily sampled compression function. -/
noncomputable def outT : ProbComp (TcrOut UdSt × Option (Stage2Out × RecL)) :=
  (simulateQ implR (tcrTwin mode A)).run' ∅

/-- **The weighted count of the recorded compression queries of the twin.** -/
noncomputable def tcrCountW (wt : Security.Compression.Query → ℕ) : ℝ≥0∞ :=
  ∑' z, Pr{let u ← outT mode A}[u = z] * (cntT wt z.2 : ℝ≥0∞)

/-- **The class count of the twin is at most its recorded count.** -/
theorem classCount_tcrTwin_le (cls : Security.Compression.Query → Bool) :
    classCount cls (tcrTwin mode A) ≤
      tcrCountW mode A (fun x => if cls x = true then 1 else 0) := by
  rw [classCount, tcrCountW, outT, run'_implR_eq, tsum_prEvent_map_mul]
  refine tsum_prEvent_mul_le_tsum_of_support _ fun z hz => ?_
  rw [freshClassCount_pF]
  exact Nat.cast_le.2 (clsCount_tcrTwin_le mode A cls hz)

/-! ## The recorded count against hybrid 6 -/

/-- **Under a table, an event of the recorded queries of the twin is the game of hybrid 6 with
the recorded second stage.** -/
theorem evalAt_tcrTwin_evalDistEq (g : Table) (E : RecL → Bool) :
    (fun z => (z.2.map fun y : Stage2Out × RecL => E y.2).getD false) <$>
        simulateQ (evalAt g) (tcrTwin mode A) =ᵈ
      hybFin g mode A 6 fun st S => (fun y : Bool × RecL => E y.2) <$>
        simulateQ (evalAt g) (recd (udDist mode A [] st S)) := by
  let K : Node → UdSt → ProbComp Bool := fun S st =>
    if gvU st = true then
      (fun y : Stage2Out × RecL => E y.2) <$>
        simulateQ (evalAt g) (recd (stage2 (rootX mode S st.1.1) (sgnX mode S st.1.1) mode A S))
    else pure false
  unfold tcrTwin tcrGameT stage1T hybFin
  simp only [simulateQ_bind, simulateQ_map, simulateQ_evalAt_liftM, map_bind, bind_assoc,
    pure_bind]
  refine EvalDistEq.bind_right _ fun S => ?_
  rw [simulateQ_evalAt_stageT]
  have hL : ∀ z : UdSt × TcrRec, (do
      let x ← simulateQ (evalAt g) (List.mapM (fun t => hashesX.F S t.1 t.2) z.2.1)
      (fun z => (z.2.map fun y : Stage2Out × RecL => E y.2).getD false) <$>
        (fun b => ((⟨S, z.1, z.2.1, z.2.2, x⟩ : TcrOut UdSt), b)) <$>
          simulateQ (evalAt g) (tcrOb mode A ⟨S, z.1, z.2.1, z.2.2, x⟩)) = K S z.1 := by
    intro z
    rw [simulateQ_evalAt_mapM_F, pure_bind]
    unfold tcrOb
    dsimp only [K]
    split
    · rw [simulateQ_map, Functor.map_map, Functor.map_map]
      rfl
    · simp
  simp only [hL]
  have hc : ((wots (hashesAt g)).tcrRed (wotsAdv mode A g)).choose = tcrPick₀ mode :=
    tcrRed_choose (hashesAt g) mode (stdAdv g A)
  have h := tcrRed_choose_evalDistEq (wots (hashesAt g)) (wots_lawful _) (wotsAdv mode A g) S
  rw [hc] at h
  refine (evalDistEq_of_eq (bind_map_left _ _ _).symm).trans ((h.bind_left _).trans ?_)
  refine EvalDistEq.bind_right _ fun (w : UdSt) => ?_
  have hgv : (wots (hashesAt g)).GameValid w.2.1 w.2.2 = gvU w :=
    gameValid_congr hash₀ (hashesAt g) w.2.1 w.2.2
  rw [hgv]
  dsimp only [K]
  have hu : (fun y : Bool × RecL => E y.2) <$> simulateQ (evalAt g) (recd (udDist mode A [] w S)) =
      (fun y : Stage2Out × RecL => E y.2) <$> simulateQ (evalAt g)
        (recd (stage2 (rootX mode S w.1.1) (sgnX mode S w.1.1) mode A S)) := by
    rw [udDist_eq_stage2, recd_map, simulateQ_map, Functor.map_map]
    rfl
  rw [hu]
  cases gvU w with
  | false =>
    simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte]
    exact (OracleComp.EvalDistEq.bind_const _ _).symm
  | true =>
    simp only [Bool.and_true, ↓reduceIte, bind_pure]
    exact EvalDistEq.rfl

/-- **The tails of a recorded count in the twin and in hybrid 6 are equal.** -/
theorem prEvent_cntT_eq (wt : Security.Compression.Query → ℕ) (j : ℕ) :
    Pr{let z ← outT mode A}[j < cntT wt z.2] = Pr{let o ← outI mode A 5}[j < cntW wt o] := by
  have convT : ∀ z : TcrOut UdSt × Option (Stage2Out × RecL), (j < cntT wt z.2) ↔
      ((z.2.map fun y : Stage2Out × RecL => decide (j < wtSum wt y.2)).getD false = true) := by
    rintro ⟨a, _ | y⟩ <;> simp [cntT]
  have conv : ∀ o : Option RecOut, (j < cntW wt o) ↔
      ((o.map fun y : RecOut => decide (j < wtSum wt y.2)).getD false = true) := by
    rintro (_ | y) <;> simp [cntW]
  simp only [convT, conv]
  rw [outT, outI, ← avg_evalAt, ← avg_evalAt]
  refine avg_congr fun g => ?_
  have hT := (evalAt_tcrTwin_evalDistEq mode A g fun L => decide (j < wtSum wt L)).prEvent_eq
    (· = true)
  rw [prEvent_map] at hT
  rw [hT]
  have hE : (fun y : RecOut => decide (j < wtSum wt y.2)) (false, []) = false := by
    simp [wtSum]
  have e1 := prTrue_smUd_udTwO g 5 false mode A (fun y : RecOut => decide (j < wtSum wt y.2)) hE
  simp only [Bool.false_eq_true, ↓reduceIte] at e1
  have e2 := prTrue_evalAt_gameIO (stepK 5) g ((udTwO 5 mode A).map
    fun y : RecOut => decide (j < wtSum wt y.2)) (udTw_inK 5 mode A)
  rw [gameIO_map, Functor.map_map, simulateQ_map, prTrue, prEvent_map] at e2
  rw [prTrue] at e1
  exact (e2.trans e1).symm

/-- The twin records at most as many compression queries as the adversary costs. -/
theorem cntT_le {q qs : ℕ} (hA : A.QueryBound q qs) {wt : Security.Compression.Query → ℕ}
    {W : ℕ} (hW : ∀ x, wt x ≤ W) {z : TcrOut UdSt × Option (Stage2Out × RecL)}
    (hz : z ∈ support (outT mode A)) : cntT wt z.2 ≤ W * q := by
  rw [outT, run'_implR_eq, support_map] at hz
  obtain ⟨y, hy, rfl⟩ := hz
  unfold tcrTwin tcrGameT at hy
  rw [runO_bind, mem_support_bind_iff] at hy
  obtain ⟨y₁, -, hy⟩ := hy
  rw [runO_map, support_map] at hy
  obtain ⟨w, hw, rfl⟩ := hy
  unfold tcrOb at hw
  split at hw
  · rw [runO_map, support_map] at hw
    obtain ⟨w', hw', rfl⟩ := hw
    have h := length_le_of_mem_support_runO_rec (isQueryBoundP_stage2
      (direct.rootX (fun p _ => direct_hashesX p) mode y₁.1.S y₁.1.st.1.1 (okRoles_true _))
      (fun root M => direct.sgnX (fun p _ => direct_hashesX p) (fun x => direct_liftM x) mode
        y₁.1.S y₁.1.st.1.1 root M (okRoles_true _)) hA mode y₁.1.S) [] _ hw'
    simp only [List.length_nil, zero_add] at h
    exact (wtSum_le hW _).trans (Nat.mul_le_mul_left W h)
  · rw [runO_pure, support_pure, Set.mem_singleton_iff] at hw
    subst hw
    exact Nat.zero_le _

/-- **The weighted count of the twin is that of hybrid 6.** -/
theorem tcrCountW_le {q qs : ℕ} (hA : A.QueryBound q qs) {wt : Security.Compression.Query → ℕ}
    {W : ℕ} (hW : ∀ x, wt x ≤ W) : tcrCountW mode A wt ≤ udCountW mode A 5 wt := by
  have h := tsum_mul_le_add_of_prEvent_le (outT mode A) (outI mode A 5) (fun z => cntT wt z.2)
    (cntW wt) (W * q) (fun z hz => cntT_le mode A hA hW hz) 0 fun j => by
      rw [prEvent_cntT_eq, add_zero]
  rw [mul_zero, add_zero] at h
  exact h

end Lazy

/-- **`Hops.tcr`**: the average SM-TCR advantage of `tcrRed` is at most `2^-160` times the
count of the chain class in hybrid 6. -/
theorem hop_tcr {q qs : ℕ} (mode : Mode) {A : Security.Compression.Adversary}
    (hA : A.QueryBound q qs) :
    avg (fun g => tcrAdvantage (collection (hashesAt g)) (memberF (hashesAt g))
        ((wots (hashesAt g)).tcrRed (wotsAdv mode A g))) ≤
      1 / 2 ^ 160 * udCount mode A 5 (udShape chainK) := by
  refine (avg_tcrAdvantage_le mode A).trans (mul_le_mul_right ?_ _)
  rw [← udCountW_ind]
  exact (classCount_tcrTwin_le mode A _).trans (tcrCountW_le mode A hA (W := 1) fun x => by
    split <;> omega)

end BonsaiProof.Compression
