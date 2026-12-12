import BonsaiProof.Compression.PreTwin
import BonsaiProof.Compression.HybridZero

/-!
# SM-PRE of the chains: the hop to the ideal world

- `preTwO_inK`, `preTwO_safeP`, `safe_preOut`: the conditions of the hop.
- `preErr`: `2^-160` times the class count of the chains in the ideal end.
- `avg_preAdvantage_le_ideal`: the average SM-PRE advantage of `preRed` is at most the
  probability of a preimage in the ideal end, plus `preErr`.
-/

open OracleSpec OracleComp ENNReal

namespace BonsaiProof.Compression

open BonsaiSpec BonsaiSpec.Scheme BonsaiSpec.Security BonsaiSpec.Security.Notions
  BonsaiProof.Scheme BonsaiProof.Generic BonsaiProof.Generic.Wots BonsaiProof.StandardModel
  BonsaiProof.StandardModel.Collection BonsaiProof.StandardModel.Wots BonsaiProof.ROM

variable (mode : Mode) (A : Security.Compression.Adversary)

/-- The challenges of the first stage are at chain addresses. -/
theorem preTwO_inK : AllQueriesSatisfy (preTwO mode A).pick (InKp chainK) := by
  change AllQueriesSatisfy (simulateQ embP (prePick₀ mode)) _
  refine (allQ_prePick₀ mode).simulateQ fun t ht => ?_
  rcases t with n | a | q
  · exact (allQueriesSatisfy_query_iff _ _).2 fun a h => by cases h
  · exact (allQueriesSatisfy_query_iff _ _).2 fun a' h => by
      cases h
      exact ht a rfl
  · exact (allQueriesSatisfy_query_iff _ _).2 fun a h => by cases h

/-- The first stage makes no honest hash query. -/
theorem preTwO_safeP (cls : Security.Compression.Query → Bool) :
    AllQueriesSatisfy (preTwO mode A).pick (SafeP cls) := by
  change AllQueriesSatisfy (simulateQ embP (prePick₀ mode)) _
  refine (allQ_prePick₀ mode).simulateQ fun t _ => ?_
  rcases t with n | a | q <;>
    exact (allQueriesSatisfy_query_iff _ _).2 fun p h => by cases h

theorem safe_preOut {cls : Security.Compression.Query → Bool} (l : List (Address × Node))
    (st : UdSt) (S : Node) (h : SafeRoles cls S) :
    AllQueriesSatisfy (preOut mode A l st S) (SafeX cls) := by
  unfold preOut
  split
  · exact (allQueriesSatisfy_map_iff _ _ _).2
      (allQ_run_recImpl (safe_stage2X mode A S st.1.1 h) [])
  · exact allQueriesSatisfy_pure _ _

/-- **The bound of the hop of SM-PRE**: `2^-160` times the class count of the chains in the
ideal end. -/
noncomputable def preErr : ℝ≥0∞ :=
  1 / 2 ^ 160 * classCount (udShape chainK) (gameIO chainK (preTwO mode A))

/-- The output of the ideal end of the hop with a lazily sampled compression function. -/
noncomputable def outPI : ProbComp (Option RecOut) :=
  (simulateQ implR (gameIO chainK (preTwO mode A))).run' ∅

/-- The output of the real end of the hop with a lazily sampled compression function. -/
noncomputable def outPR : ProbComp (Option RecOut) :=
  (simulateQ implR (gameRO chainK (preTwO mode A))).run' ∅

/-- **The real end of the hop for any event of its output.** -/
theorem prEvent_outPR_le (P : Option RecOut → Prop) :
    Pr{let o ← outPR mode A}[P o] ≤ Pr{let o ← outPI mode A}[P o] + preErr mode A := by
  have h := prEvent_gameRO_le chainK (Tw := preTwO mode A) (preTwO_safeP mode A _)
    (fun l st S => safe_preOut mode A l st S (safeRoles_chainK S)) (fun y => P y.1)
  rw [outPR, outPI, prEvent_implR_eq, prEvent_implR_eq, preErr, classCount]
  simpa only [freshClassCount_pF] using h

/-- **The ideal end of the hop for any event of its output**: the reverse direction. -/
theorem prEvent_outPI_le (P : Option RecOut → Prop) :
    Pr{let o ← outPI mode A}[P o] ≤ Pr{let o ← outPR mode A}[P o] + preErr mode A := by
  have h := prEvent_gameIO_le chainK (Tw := preTwO mode A) (preTwO_safeP mode A _)
    (fun l st S => safe_preOut mode A l st S (safeRoles_chainK S)) (fun y => P y.1)
  rw [outPR, outPI, prEvent_implR_eq, prEvent_implR_eq, preErr, classCount]
  simpa only [freshClassCount_pF] using h

/-- **The average SM-PRE advantage of `preRed`** is the probability of a preimage in the real
end of the hop. -/
theorem avg_preAdvantage :
    avg (fun g => preAdvantage (collection (hashesAt g)) (memberF (hashesAt g))
        ((wots (hashesAt g)).preRed (wotsAdv mode A g))) =
      Pr{let o ← outPR mode A}[(o.map Prod.fst).getD false = true] := by
  have h2 := prTrue_implR_map (fun o : Option RecOut => (o.map Prod.fst).getD false)
    (gameRO chainK (preTwO mode A))
  rw [outPR, ← h2, prTrue, ← avg_evalAt]
  refine avg_congr fun g => ?_
  have eR : (fun o : Option RecOut => (o.map Prod.fst).getD false) <$>
      gameRO chainK (preTwO mode A) =
      (fun o : Option Bool => o.getD false) <$> gameRO chainK ((preTwO mode A).map Prod.fst) := by
    rw [gameRO_map, Functor.map_map]
  rw [eR, ← prTrue_smUd_preTwO g mode A, ← prTrue_evalAt_gameRO chainK g _ (preTwO_inK mode A)]

/-- **The hop of SM-PRE**: the average advantage is at most the probability of a preimage in
the ideal end plus `preErr`. -/
theorem avg_preAdvantage_le_ideal :
    avg (fun g => preAdvantage (collection (hashesAt g)) (memberF (hashesAt g))
        ((wots (hashesAt g)).preRed (wotsAdv mode A g))) ≤
      Pr{let o ← outPI mode A}[(o.map Prod.fst).getD false = true] + preErr mode A := by
  rw [avg_preAdvantage]
  exact prEvent_outPR_le mode A _

/-! ## The counts -/

theorem preTwO_noDir : AllQueriesSatisfy (preTwO mode A).pick NoDirP := by
  change AllQueriesSatisfy (simulateQ embP (prePick₀ mode)) _
  refine (allQ_prePick₀ mode).simulateQ fun t _ => ?_
  rcases t with n | a | q <;>
    exact (allQueriesSatisfy_query_iff _ _).2 fun x h => by cases h

/-- A run of the second stage of the twin: its logged compression queries of a class are at
most the recorded ones, and the recorded ones are at most the cost of the adversary. -/
theorem preOut_spec {q qs : ℕ} (hA : A.QueryBound q qs) (cls : Security.Compression.Query → Bool)
    (l : List (Address × Node)) (st : UdSt) (S : Node) {s₂ : OCache} (h0 : clsCount cls s₂ = 0)
    {y : RecOut × OCache} (hy : y ∈ support (runO (preOut mode A l st S) s₂)) :
    clsCount cls y.2 ≤ y.1.2.countP cls ∧ y.1.2.countP cls ≤ q := by
  unfold preOut at hy
  split at hy
  · rw [runO_map, support_map] at hy
    obtain ⟨w, hw, rfl⟩ := hy
    have h1 := count_le_of_mem_support_runO_rec cls _ [] s₂ hw
    have h2 := length_le_of_mem_support_runO_rec (isQueryBoundP_stage2
      (direct.rootX (fun p _ => direct_hashesX p) mode S st.1.1 (okRoles_true _))
      (fun root M => direct.sgnX (fun p _ => direct_hashesX p) (fun x => direct_liftM x) mode
        S st.1.1 root M (okRoles_true _)) hA mode S) [] s₂ hw
    have h3 := List.countP_le_length (p := cls) (l := w.1.2)
    simp only [List.countP_nil, List.length_nil, h0, add_zero, zero_add] at h1 h2
    exact ⟨h1, h3.trans h2⟩
  · rw [runO_pure, support_pure, Set.mem_singleton_iff] at hy
    subst hy
    exact ⟨h0.le, Nat.zero_le _⟩

theorem outP_spec {q qs : ℕ} (hA : A.QueryBound q qs) (cls : Security.Compression.Query → Bool)
    {z : Option RecOut × OCache}
    (hz : (∃ s₂ : OCache, (∀ cls, clsCount cls s₂ = 0) ∧ (z = (none, s₂) ∨
      ∃ l st S y, z.1 = some y ∧ (y, z.2) ∈ support (runO ((preTwO mode A).out l st S) s₂)))) :
    clsCount cls z.2 ≤ cntO cls z.1 ∧ cntO cls z.1 ≤ q := by
  obtain ⟨s₂, h0, hz' | ⟨l, st, S, y, hy, hsup⟩⟩ := hz
  · rw [hz']
    exact ⟨(h0 cls).le, Nat.zero_le _⟩
  · have hc : cntO cls z.1 = y.2.countP cls := by rw [hy]; rfl
    rw [hc]
    exact preOut_spec mode A hA cls l st S (h0 cls) hsup

/-- **The count of a class in the ideal end of the hop of SM-PRE.** -/
noncomputable def preCountI (cls : Security.Compression.Query → Bool) : ℝ≥0∞ :=
  ∑' o, Pr{let u ← outPI mode A}[u = o] * (cntO cls o : ℝ≥0∞)

/-- **The count of a class in the real end of the hop of SM-PRE.** -/
noncomputable def preCountR (cls : Security.Compression.Query → Bool) : ℝ≥0∞ :=
  ∑' o, Pr{let u ← outPR mode A}[u = o] * (cntO cls o : ℝ≥0∞)

theorem preErr_le_count {q qs : ℕ} (hA : A.QueryBound q qs) :
    preErr mode A ≤ 1 / 2 ^ 160 * preCountI mode A (udShape chainK) := by
  refine mul_le_mul_right ?_ _
  rw [preCountI, outPI, run'_implR_eq, tsum_prEvent_map_mul, classCount]
  refine tsum_prEvent_mul_le_tsum_of_support _ fun z hz => ?_
  rw [freshClassCount_pF]
  exact Nat.cast_le.2 (outP_spec mode A hA _
    (mem_support_runO_gameIO chainK (preTwO_noDir mode A) hz)).1

theorem cntO_outPI_le {q qs : ℕ} (hA : A.QueryBound q qs) (cls : Security.Compression.Query → Bool)
    {o : Option RecOut} (ho : o ∈ support (outPI mode A)) : cntO cls o ≤ q := by
  rw [outPI, run'_implR_eq, support_map] at ho
  obtain ⟨z, hz, rfl⟩ := ho
  exact (outP_spec mode A hA cls (mem_support_runO_gameIO chainK (preTwO_noDir mode A) hz)).2

/-- **A count moves from the ideal end of the hop to its real end** at the cost of the hop. -/
theorem preCountI_le {q qs : ℕ} (hA : A.QueryBound q qs) (cls : Security.Compression.Query → Bool) :
    preCountI mode A cls ≤ preCountR mode A cls + q * preErr mode A :=
  tsum_mul_le_add_of_prEvent_le _ _ _ _ q (fun _ ho => cntO_outPI_le mode A hA cls ho) _
    fun j => prEvent_outPI_le mode A fun o => j < cntO cls o

/-! ## The real end of the hop and hybrid 6 -/

/-- The real world of SM-UD against an adversary with the first stage of an SM-PRE adversary
is the first stage under the oracles of SM-PRE, with the targets read without their hidden
messages. -/
theorem smUd_true_evalDistEq (H : Hashes Id)
    (adv : PreAdversary Node Notions.Query Address Node Node)
    (D : List (Address × Node) → adv.State → Node → ProbComp Bool) :
    smUd (collection H) (memberF H) true ⟨adv.State, adv.choose, D⟩ =ᵈ (do
      let S ← ($ᵗ Node : ProbComp Node)
      let z ← (simulateQ (stageOracles (preChallenge (memberF H) S) (collection H) S)
        adv.choose).run ([], [])
      let b ← D (z.2.1.map fun (t : Address × Node × Node) => (t.1, t.2.2)) z.1 S
      pure (b && Valid (z.2.1.map fun (t : Address × Node × Node) => (memberF H).tweak t.1)
        z.2.2)) := by
  unfold smUd
  refine EvalDistEq.bind_right _ fun S => ?_
  let proj : List (Address × Node × Node) × List Tweak → List (Address × Node) × List Tweak :=
    fun r => (r.1.map fun t => (t.1, t.2.2), r.2)
  have hrun := evalDistEq_simulateQ_run_map
    (stageOracles (udChallenge (memberF H) S true) (collection H) S)
    (stageOracles (preChallenge (memberF H) S) (collection H) S) proj (fun t st => by
      rcases t with n | a | q
      · simp [stageOracles, proj]
      · simp [stageOracles, udChallenge, preChallenge, record, proj]
      · simp [stageOracles, collectionOracle, proj]) adv.choose ([], [])
  have h0 : proj ([], []) = ([], []) := rfl
  rw [h0] at hrun
  refine (hrun.bind_left _).trans ?_
  have key : ∀ {α β γ : Type} (x : ProbComp α) (f : α → β) (g : β → ProbComp γ),
      (f <$> x) >>= g = x >>= fun a => g (f a) := fun x f g => bind_map_left _ _ _
  refine (evalDistEq_of_eq (key _ _ _)).trans ?_
  refine EvalDistEq.bind_right _ fun z => ?_
  obtain ⟨st, tg, co⟩ := z
  simp only [Prod.map, id, proj]
  refine EvalDistEq.bind_right _ fun b => ?_
  rw [List.map_map]
  exact EvalDistEq.rfl

section Table

variable (g : Table)

/-- **Under a table, an event of the recorded queries of the real end of the hop is the game of
hybrid 6 with the recorded second stage.** -/
theorem prTrue_gameRO_pre (E : RecL → Bool) (hE : E [] = false) :
    prTrue (simulateQ (evalAt g) ((fun o : Option RecOut => (o.map fun y => E y.2).getD false) <$>
        gameRO chainK (preTwO mode A))) =
      prTrue (hybFin g mode A 6 fun st S => (fun y : Bool × RecL => E y.2) <$>
        simulateQ (evalAt g) (recd (udDist mode A [] st S))) := by
  have eR : (fun o : Option RecOut => (o.map fun y => E y.2).getD false) <$>
      gameRO chainK (preTwO mode A) =
      (fun o : Option Bool => o.getD false) <$>
        gameRO chainK ((preTwO mode A).map fun y => E y.2) := by
    rw [gameRO_map, Functor.map_map]
  rw [eR, prTrue_evalAt_gameRO chainK g _ (preTwO_inK mode A)]
  have hp : simulateQ (atImpl g) (simulateQ embP (prePick₀ mode)) =
      ((wots (hashesAt g)).preRed (wotsAdv mode A g)).choose :=
    (simulateQ_atImpl_embP g _).trans (preRed_choose (hashesAt g) mode (stdAdv g A)).symm
  have h : ∀ (p p' : OracleComp udStage UdSt)
      (d : List (Address × Node) → UdSt → Node → ProbComp Bool), p = p' →
      (⟨UdSt, p, d⟩ : UdAdversary Node Notions.Query Address Node) = ⟨UdSt, p', d⟩ := by
    rintro _ _ _ rfl
    rfl
  let D' : UdSt → Node → ProbComp Bool := fun st S =>
    if gvU st = true then (fun y : Stage2Out × RecL => E y.2) <$>
      simulateQ (evalAt g) (recd (stage2 (rootX mode S st.1.1) (sgnX mode S st.1.1) mode A S))
    else pure false
  have hD : ∀ l st S, simulateQ (evalAt g) ((fun y : RecOut => E y.2) <$> preOut mode A l st S) =
      D' st S := fun l st S => by
    unfold preOut
    dsimp only [D']
    split
    · rw [Functor.map_map, simulateQ_map]
    · simp [hE]
  have e : ((preTwO mode A).map fun y => E y.2).toC.at g =
      ⟨UdSt, ((wots (hashesAt g)).preRed (wotsAdv mode A g)).choose, fun _ st S => D' st S⟩ := by
    refine (h (simulateQ (atImpl g) (simulateQ embP (prePick₀ mode)))
      ((wots (hashesAt g)).preRed (wotsAdv mode A g)).choose
      (fun l st S => simulateQ (evalAt g) ((fun y : RecOut => E y.2) <$> preOut mode A l st S))
      hp).trans ?_
    congr 1
    funext l st S
    exact hD l st S
  rw [e, prTrue]
  refine ((smUd_true_evalDistEq (hashesAt g) _ _).prEvent_eq _).trans ?_
  unfold hybFin
  refine EvalDistEq.prEvent_eq ?_ _
  refine EvalDistEq.bind_right _ fun S => ?_
  have hfin := preRed_fin_evalDistEq (wots (hashesAt g)) (wots_lawful _) (wotsAdv mode A g) S
    fun st => D' st S
  refine EvalDistEq.trans ?_ (hfin.trans ?_)
  · refine EvalDistEq.bind_right _ fun z => ?_
    have hgv : (wots (hashesAt g)).GameValid z.1.2.1 z.1.2.2 = gvU z.1 :=
      gameValid_congr hash₀ (hashesAt g) z.1.2.1 z.1.2.2
    rw [hgv]
    dsimp only [D']
    cases gvU z.1
    · simp only [Bool.false_eq_true, ↓reduceIte, pure_bind, Bool.false_and]
      exact EvalDistEq.rfl
    · simp only [↓reduceIte, Bool.and_true]
      exact EvalDistEq.rfl
  · refine EvalDistEq.bind_right _ fun (w : UdSt) => ?_
    have hgv : (wots (hashesAt g)).GameValid w.2.1 w.2.2 = gvU w :=
      gameValid_congr hash₀ (hashesAt g) w.2.1 w.2.2
    have hu : (fun y : Bool × RecL => E y.2) <$> simulateQ (evalAt g) (recd (udDist mode A [] w S)) =
        (fun y : Stage2Out × RecL => E y.2) <$> simulateQ (evalAt g)
          (recd (stage2 (rootX mode S w.1.1) (sgnX mode S w.1.1) mode A S)) := by
      rw [udDist_eq_stage2, recd_map, simulateQ_map, Functor.map_map]
      rfl
    rw [hgv]
    dsimp only [D']
    rw [hu]
    cases gvU w
    · simp only [Bool.false_eq_true, ↓reduceIte, pure_bind, Bool.and_false]
      exact (OracleComp.EvalDistEq.bind_const _ _).symm
    · simp only [↓reduceIte, Bool.and_true, bind_pure]
      exact EvalDistEq.rfl

end Table

/-- **The tails of a recorded count in the real end of the hop and in hybrid 6 are equal.** -/
theorem prEvent_cntO_outPR_eq (cls : Security.Compression.Query → Bool) (j : ℕ) :
    Pr{let o ← outPR mode A}[j < cntO cls o] = Pr{let o ← outI mode A 5}[j < cntO cls o] := by
  have conv : ∀ o : Option RecOut, (j < cntO cls o) ↔
      ((o.map fun y : RecOut => decide (j < y.2.countP cls)).getD false = true) := by
    rintro (_ | y) <;> simp [cntO]
  simp only [conv]
  have hE : (fun L : RecL => decide (j < L.countP cls)) [] = false := by simp
  have h1 := prTrue_implR_map (fun o : Option RecOut =>
    (o.map fun y : RecOut => decide (j < y.2.countP cls)).getD false) (gameRO chainK (preTwO mode A))
  have h2 := prTrue_implR_map (fun o : Option RecOut =>
    (o.map fun y : RecOut => decide (j < y.2.countP cls)).getD false)
    (gameIO (stepK 5) (udTwO 5 mode A))
  rw [outPR, outI, ← h1, ← h2, prTrue, prTrue, ← avg_evalAt, ← avg_evalAt]
  refine avg_congr fun g => ?_
  have eL := prTrue_gameRO_pre mode A g (fun L : RecL => decide (j < L.countP cls)) hE
  rw [prTrue] at eL
  rw [eL]
  have eI : (fun o : Option RecOut => (o.map fun y : RecOut => decide (j < y.2.countP cls)).getD
      false) <$> gameIO (stepK 5) (udTwO 5 mode A) =
      (fun o : Option Bool => o.getD false) <$> gameIO (stepK 5)
        ((udTwO 5 mode A).map fun y : RecOut => decide (j < y.2.countP cls)) := by
    rw [gameIO_map, Functor.map_map]
  rw [eI]
  have e1 := prTrue_smUd_udTwO g 5 false mode A (fun y : RecOut => decide (j < y.2.countP cls))
    (by simp)
  simp only [Bool.false_eq_true, ↓reduceIte] at e1
  have e2 := (prTrue_evalAt_gameIO (stepK 5) g _ (udTw_inK 5 mode A)).trans e1
  rw [prTrue, prTrue] at e2
  exact e2.symm

theorem cntO_outPR_le {q qs : ℕ} (hA : A.QueryBound q qs) (cls : Security.Compression.Query → Bool)
    {o : Option RecOut} (ho : o ∈ support (outPR mode A)) : cntO cls o ≤ q := by
  rw [outPR, run'_implR_eq, support_map] at ho
  obtain ⟨z, hz, rfl⟩ := ho
  exact (outP_spec mode A hA cls (mem_support_runO_gameRO chainK (preTwO_noDir mode A) hz)).2

/-- **The count of the real end of the hop is the count of hybrid 6.** -/
theorem preCountR_le {q qs : ℕ} (hA : A.QueryBound q qs) (cls : Security.Compression.Query → Bool) :
    preCountR mode A cls ≤ udCount mode A 5 cls := by
  have h := tsum_mul_le_add_of_prEvent_le (outPR mode A) (outI mode A 5) (cntO cls) (cntO cls) q
    (fun _ ho => cntO_outPR_le mode A hA cls ho) 0 fun j => by
      rw [prEvent_cntO_outPR_eq, add_zero]
  rw [mul_zero, add_zero] at h
  exact h

/-- **The hop of SM-PRE bounds itself**: `preErr ≤ 2^-160 · udCount 5 (chain) + t · preErr`. -/
theorem preErr_le {q qs : ℕ} (hA : A.QueryBound q qs) :
    preErr mode A ≤ 1 / 2 ^ 160 * udCount mode A 5 (udShape chainK) +
      (q / 2 ^ 160 : ℝ≥0∞) * preErr mode A := by
  refine (preErr_le_count mode A hA).trans ?_
  refine (mul_le_mul_right ((preCountI_le mode A hA _).trans
    (add_le_add (preCountR_le mode A hA _) le_rfl)) _).trans (le_of_eq ?_)
  rw [mul_add, ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul, mul_one]
  ring

end BonsaiProof.Compression
