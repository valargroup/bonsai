import BonsaiProof.Compression.StcrTwin
import BonsaiProof.Compression.HybridZero
import BonsaiProof.Compression.TcrCount

/-!
# The class count of the twin of S-TCR(Prop) in hybrid 0, and `Hops.stcr`

The twin of S-TCR(Prop) against `stcrRed` records the compression queries of its second stage.
Under a table, without an exhausted counter search, its first stage is the first stage of the
game of WOTS+C against `redWots` (`WotsC.stcr_fst`), valid in the game, and its recorded second
stage is the recorded second stage of `redWots` (`simulateQ_evalAt_recd_stage2G`), so an event of
its recorded queries is at most as probable as in hybrid 0 (`prTrue_hybFin_zero_ge`). With the
exhaustion term, the weighted counts of the twin are those of hybrid 0 (`udCountR`).

- `noDir_stcrFirst`: the first stage makes no compression query.
- `cntS`, `clsCount_stcrTwin_le`, `outS3`, `stcrCountW`, `classCount_stcrTwin_le`: the class
  count of the twin is at most its recorded count.
- `GoodV`, `prEvent_notGoodV_le`, `prEvent_rec_stcrTwin_le`: **under a table, an event of the
  recorded queries of the twin against hybrid 0.**
- `prEvent_cntS_le`, `stcrCountW_le`: **the weighted count of the twin against hybrid 0.**
- `hop_stcr`: **`Hops.stcr`.**
-/

open OracleSpec OracleComp ENNReal

namespace BonsaiProof.Compression

open BonsaiSpec BonsaiSpec.Scheme BonsaiSpec.Security BonsaiSpec.Security.Notions
  BonsaiProof.Scheme BonsaiProof.Generic BonsaiProof.Generic.Wots BonsaiProof.StandardModel
  BonsaiProof.StandardModel.Collection BonsaiProof.StandardModel.Wots BonsaiProof.ROM

/- Unfolding the first stage of `redWots` evaluates the sampler of a table of all addresses. -/
attribute [local irreducible] Wots.choose

/-! ## The first stage makes no compression query -/

theorem noDir_searchFrom {β : Type} (attempt : UInt32 → OracleComp xSpec (Option β))
    (h : ∀ c, AllQueriesSatisfy (attempt c) NoDirX) (fuel : ℕ) (c : UInt32) :
    AllQueriesSatisfy (searchFrom attempt fuel c) NoDirX := by
  induction fuel generalizing c with
  | zero => exact allQueriesSatisfy_pure _ _
  | succ fuel ih =>
    rw [searchFrom]
    refine allQueriesSatisfy_bind (h c) fun r => ?_
    split
    · exact allQueriesSatisfy_pure _ _
    · exact ih _

theorem noDir_stageG (S : Node) (t : stcrStage.Domain) (r : StcrRec) :
    AllQueriesSatisfy ((stageG S t).run r) NoDirX := by
  rcases t with n | q | q
  · exact (allQueriesSatisfy_map_iff _ _ _).2 ((allQueriesSatisfy_query_iff _ _).2 rfl)
  · refine (allQueriesSatisfy_map_iff _ _ _).2 (noDir_searchFrom _ (fun c => ?_) _ _)
    exact allQueriesSatisfy_bind (noDir_honQ _) fun _ => allQueriesSatisfy_pure _ _
  · exact (allQueriesSatisfy_map_iff _ _ _).2 (noDir_evalX S q)

theorem noDir_mapM_digX (S : Node) (l : List (Position × Node × Option UInt32)) :
    AllQueriesSatisfy (l.mapM (digGX S)) NoDirX := by
  induction l with
  | nil => exact allQueriesSatisfy_pure _ _
  | cons t l ih =>
    rw [List.mapM_cons]
    refine allQueriesSatisfy_bind ?_ fun _ => allQueriesSatisfy_bind ih fun _ =>
      allQueriesSatisfy_pure _ _
    unfold digGX
    split
    · exact noDir_honQ _
    · exact allQueriesSatisfy_pure _ _

/-- **The first stage of the twin makes no compression query.** -/
theorem noDir_stcrFirst (mode : Mode) : AllQueriesSatisfy (stcrFirst mode) NoDirX := by
  unfold stcrFirst
  exact allQueriesSatisfy_bind (noDir_liftM _) fun S =>
    allQueriesSatisfy_bind (allQ_run_of_step (stageG S) NoDirX (noDir_stageG S) _ _)
      fun z => allQueriesSatisfy_bind (noDir_mapM_digX S _) fun _ => allQueriesSatisfy_pure _ _

/-! ## The class count and the recorded count -/

/-- The weighted count of the recorded compression queries of the twin. -/
def cntS (wt : Security.Compression.Query → ℕ) (y : Stage2Out × RecL) : ℕ := wtSum wt y.2

/-- The logged compression queries of a class in a run of the twin are at most the recorded
ones. -/
theorem clsCount_stcrTwin_le (mode : Mode) (A : Security.Compression.Adversary)
    (cls : Security.Compression.Query → Bool)
    {z : (StcrA × (Stage2Out × RecL)) × OCache}
    (hz : z ∈ support (runO (stcrTwin mode A) OwnedCache.empty)) :
    clsCount cls z.2 ≤ cntS (fun x => if cls x = true then 1 else 0) z.1.2 := by
  unfold stcrTwin at hz
  rw [runO_bind, mem_support_bind_iff] at hz
  obtain ⟨y, hy, hz⟩ := hz
  have h1 : clsCount cls y.2 = 0 :=
    Nat.le_zero.1 (clsCount_le_of_noDir cls (noDir_stcrFirst mode) hy)
  rw [runO_map, support_map] at hz
  obtain ⟨w, hw, rfl⟩ := hz
  have h2 := count_le_of_mem_support_runO_rec cls _ [] y.2 hw
  simp only [List.countP_nil, add_zero, h1, zero_add] at h2
  simpa [cntS, wtSum_ind] using h2

/-! ## Under a table: the recorded queries against hybrid 0 -/

/-- The signer over the memo of G is the signer, and the first stage is valid in the game of
WOTS+C. -/
def GoodV (H : Hashes Id) (mode : Mode) (S : Node) (w : Wots.State × (List Entry × List Tweak)) :
    Prop :=
  GoodS H mode S w ∧ (wotsC H).GameValid w.2.1 w.2.2 = true

/-- The bad first stages have at most the probability of the exhaustion term. -/
theorem prEvent_notGoodV_le (H : Hashes Id) (mode : Mode) (A' : StandardModel.Adversary) :
    Pr{let x ← stageW H mode A'}[¬ GoodV H mode x.1 x.2] ≤ StandardModel.exhaustion H mode := by
  have hX : StandardModel.exhaustion H mode =
      prEvent ((fun x : Prop => x) <$> (do
        let S ← ($ᵗ Node : ProbComp Node)
        let sec ← ($ᵗ (Address → Node) : ProbComp _)
        let sib ← ($ᵗ (Address → Vector UInt8 64) : ProbComp _)
        let T ← ($ᵗ (Address → Node) : ProbComp _)
        (pure (Exhausted H mode S (mix sec T) sib) : ProbComp Prop))) := by
    unfold StandardModel.exhaustion
    refine prEvent_congr_evalDistEq ?_
    rw [id_map']
    refine EvalDistEq.bind_right _ fun S => ?_
    refine (mix_evalDistEq fun secs => (fun sib => Exhausted H mode S secs sib) <$>
      ($ᵗ (Address → Vector UInt8 64) : ProbComp _)).symm.trans ?_
    refine EvalDistEq.bind_right _ fun sec => ?_
    simp only [map_eq_bind_pure_comp, Function.comp_def]
    exact OracleComp.EvalDistEq.bind_bind_swap _ _ _
  rw [hX]
  unfold stageW
  refine prEvent_bind_le_bind _ _ _ _ _ fun S _ => ?_
  refine le_of_eq_of_le (EvalDistEq.prEvent_eq
    ((stage_redWots_evalDistEq mode H A' S).bind_left fun w => pure (S, w)) _) ?_
  simp only [bind_assoc, pure_bind]
  refine prEvent_bind_le_bind _ _ _ _ _ fun sec _ => ?_
  refine prEvent_bind_le_bind _ _ _ _ _ fun sib _ => ?_
  refine prEvent_bind_le_bind _ _ _ _ _ fun T _ => ?_
  by_cases hex : Exhausted H mode S (mix sec T) sib
  · refine (prEvent_le_one _).trans (le_of_eq ?_)
    simp [hex]
  · obtain ⟨hmemo, hmem, hnd, hcoll⟩ := body_honest H mode S T sec (mix sec T) sib
      (fun p x => mix_forsSecret sec T p x) (fun p c => mix_otsSecret sec T p c) hex
    have hg : GoodV H mode S ((sec, sib, (eagerRun H S T (body H mode sec sib) (fun _ => none)
        ([], [])).1.2), (eagerRun H S T (body H mode sec sib) (fun _ => none) ([], [])).2) :=
      ⟨fun M => good_of H mode S sec (mix sec T) sib _ _ (fun p x => mix_forsSecret sec T p x)
        hmemo hex hmem M, gameValid_of H _ _ hnd hcoll⟩
    refine le_of_eq_of_le (prEvent_eq_zero_of_forall_mem_support _ _ fun x hx h => ?_) zero_le
    rw [support_pure, Set.mem_singleton_iff] at hx
    subst hx
    exact h hg

/-- The recorded second stage of `redWots` under a table. -/
theorem snd_evalAt_recd_stage2X (g : Table) (mode : Mode) (A : Security.Compression.Adversary)
    (S : Node) (st : Wots.State) :
    Prod.snd <$> simulateQ (evalAt g) (recd (stage2 (rootX mode S st) (sgnX mode S st) mode A S)) =
      recU g mode A S st := by
  rw [simulateQ_evalAt_recd_stage2 g
    (direct.rootX (fun p _ => direct_hashesX p) mode S st (okRoles_true S))
    (fun root M => direct.sgnX (fun p _ => direct_hashesX p) (fun x => direct_liftM x) mode S st
      root M (okRoles_true S)) mode A S (simulateQ_evalAt_rootX g mode S st)
    (evalS_sgnX g mode S st)]
  rfl

section Lazy

variable (mode : Mode) (A : Security.Compression.Adversary)

/-- **Under a table, an event of the recorded queries of the twin is at most as probable as in
the game of hybrid 0**, up to the exhaustion term. -/
theorem prEvent_rec_stcrTwin_le (g : Table) (E : RecL → Bool) :
    Pr{let z ← simulateQ (evalAt g) (stcrTwin mode A)}[E z.2.2 = true] ≤
      prTrue (hybFin g mode A 0 fun st S => (fun y : Bool × RecL => E y.2) <$>
        simulateQ (evalAt g) (recd (udDist mode A [] st S))) +
        StandardModel.exhaustion (hashesAt g) mode := by
  refine le_trans ?_ (add_le_add (prTrue_hybFin_zero_ge g mode A E)
    (prEvent_notGoodV_le (hashesAt g) mode (stdAdv g A)))
  have hsearch : (wotsC (hashesAt g)).search = smallest := funext (search_wotsC _)
  unfold stcrTwin
  rw [simulateQ_bind, simulateQ_evalAt_stcrFirst g mode A]
  unfold stageW
  simp only [bind_assoc, pure_bind]
  refine prEvent_bind_le_add_of_forall_le ($ᵗ Node : ProbComp Node) _ _
    (fun S => (wotsC (hashesAt g)).stage (redWots (hashesAt g) mode (stdAdv g A)) S >>= fun w =>
      pure (S, w))
    (fun z : StcrA × (Stage2Out × RecL) => E z.2.2 = true) (fun b => b = true)
    (fun x => ¬ GoodV (hashesAt g) mode x.1 x.2) fun S => ?_
  have hfst : Prod.fst <$> (simulateQ (stageOracles (sTcrChallenge (memberG (hashesAt g))
      qualifies smallest S) (collection (hashesAt g)) S) ((wotsC (hashesAt g)).stcrRed
        (redWots (hashesAt g) mode (stdAdv g A))).choose).run ([], []) =
      (wotsC (hashesAt g)).stage (redWots (hashesAt g) mode (stdAdv g A)) S := by
    have h := (wotsC (hashesAt g)).stcr_fst S (wots_lawful _)
      (redWots (hashesAt g) mode (stdAdv g A)).choose ([], []) ([], [])
    unfold WotsC.stcrOracles at h
    rw [hsearch] at h
    exact h
  have h2 : Pr{let b ← ((wotsC (hashesAt g)).stage (redWots (hashesAt g) mode (stdAdv g A)) S >>=
      fun z => (E <$> recU g mode A S z.1) >>= fun b =>
        pure (b && (wotsC (hashesAt g)).GameValid z.2.1 z.2.2))}[b = true] =
      Pr{let b ← ((simulateQ (stageOracles (sTcrChallenge (memberG (hashesAt g))
        qualifies smallest S) (collection (hashesAt g)) S) ((wotsC (hashesAt g)).stcrRed
          (redWots (hashesAt g) mode (stdAdv g A))).choose).run ([], []) >>=
      fun z => (E <$> recU g mode A S z.1.1) >>= fun b =>
        pure (b && (wotsC (hashesAt g)).GameValid z.1.2.1 z.1.2.2))}[b = true] := by
    have hc := congrArg (fun X : ProbComp (Wots.State × (List Entry × List Tweak)) =>
      Pr{let b ← (X >>= fun z => (E <$> recU g mode A S z.1) >>= fun b =>
        pure (b && (wotsC (hashesAt g)).GameValid z.2.1 z.2.2))}[b = true]) hfst
    refine hc.symm.trans ?_
    exact congrArg (fun Y : ProbComp Bool => Pr{let b ← Y}[b = true])
      (bind_map_left (m := ProbComp) _ _ _)
  have h3 : Pr{let x ← ((wotsC (hashesAt g)).stage (redWots (hashesAt g) mode (stdAdv g A)) S >>=
      fun w => pure (S, w))}[¬ GoodV (hashesAt g) mode x.1 x.2] =
      Pr{let z ← (simulateQ (stageOracles (sTcrChallenge (memberG (hashesAt g))
        qualifies smallest S) (collection (hashesAt g)) S) ((wotsC (hashesAt g)).stcrRed
          (redWots (hashesAt g) mode (stdAdv g A))).choose).run ([], [])}[
        ¬ GoodV (hashesAt g) mode S z.1] := by
    have h3c := congrArg (fun X : ProbComp (Wots.State × (List Entry × List Tweak)) =>
      Pr{let w ← X}[¬ GoodV (hashesAt g) mode S w]) hfst
    refine Eq.trans ?_ ((h3c.symm.trans (prEvent_map _ _ _)))
    rw [bind_pure_comp, prEvent_map]
    rfl
  refine le_trans ?_ (le_of_eq (congrArg₂ (· + ·) h2.symm h3.symm))
  refine prEvent_bind_le_bind_add _ _ _ _ _ _ fun z hz hgood => ?_
  have hv : GoodV (hashesAt g) mode S z.1 := not_not.mp hgood
  clear hgood
  have hinv : z.2.1 = tgOf z.1.2 := by
    have h := (wotsC (hashesAt g)).stcr_inv S (wots_lawful _)
      (redWots (hashesAt g) mode (stdAdv g A)).choose ([], []) ([], []) ⟨rfl, by simp, by simp⟩
    unfold WotsC.stcrOracles at h
    rw [hsearch] at h
    exact (h z hz).1
  obtain ⟨⟨(st : Wots.State), (red : List Entry × List Tweak)⟩, tg, co⟩ := z
  dsimp only at hinv hv ⊢
  subst hinv
  rw [simulateQ_map, prEvent_map]
  dsimp only [stcrOb]
  rw [simulateQ_evalAt_recd_stage2G g mode A S st _ hv.1]
  refine le_of_eq ?_
  have hL : Pr{let y ← simulateQ (evalAt g) (recd (stage2 (rootX mode S st) (sgnX mode S st)
      mode A S))}[E y.2 = true] = Pr{let L ← recU g mode A S st}[E L = true] := by
    rw [← snd_evalAt_recd_stage2X g mode A S st, prEvent_map]
  refine hL.trans ?_
  have hR : ((E <$> recU g mode A S st) >>= fun b =>
      pure (b && (wotsC (hashesAt g)).GameValid red.1 red.2)) = E <$> recU g mode A S st := by
    rw [show (wotsC (hashesAt g)).GameValid red.1 red.2 = true from hv.2]
    simp
  rw [hR, prEvent_map]

end Lazy

section Lazy

variable (mode : Mode) (A : Security.Compression.Adversary)

/-- The output of the twin with a lazily sampled compression function. -/
noncomputable def outS3 : ProbComp (StcrA × (Stage2Out × RecL)) :=
  (simulateQ implR (stcrTwin mode A)).run' ∅

/-- **The weighted count of the recorded compression queries of the twin.** -/
noncomputable def stcrCountW (wt : Security.Compression.Query → ℕ) : ℝ≥0∞ :=
  ∑' z, Pr{let u ← outS3 mode A}[u = z] * (cntS wt z.2 : ℝ≥0∞)

/-- **The class count of the twin is at most its recorded count.** -/
theorem classCount_stcrTwin_le (cls : Security.Compression.Query → Bool) :
    classCount cls (stcrTwin mode A) ≤
      stcrCountW mode A (fun x => if cls x = true then 1 else 0) := by
  rw [classCount, stcrCountW, outS3, run'_implR_eq, tsum_prEvent_map_mul]
  refine tsum_prEvent_mul_le_tsum_of_support _ fun z hz => ?_
  rw [freshClassCount_pF]
  exact Nat.cast_le.2 (clsCount_stcrTwin_le mode A cls hz)

/-- The twin records at most as many compression queries as the adversary costs. -/
theorem cntS_le {q qs : ℕ} (hA : A.QueryBound q qs) {wt : Security.Compression.Query → ℕ}
    {W : ℕ} (hW : ∀ x, wt x ≤ W) {z : StcrA × (Stage2Out × RecL)}
    (hz : z ∈ support (outS3 mode A)) : cntS wt z.2 ≤ W * q := by
  rw [outS3, run'_implR_eq, support_map] at hz
  obtain ⟨y, hy, rfl⟩ := hz
  unfold stcrTwin at hy
  rw [runO_bind, mem_support_bind_iff] at hy
  obtain ⟨y₁, -, hy⟩ := hy
  rw [runO_map, support_map] at hy
  obtain ⟨w, hw, rfl⟩ := hy
  have h := length_le_of_mem_support_runO_rec (isQueryBoundP_stage2
    (direct_rootG mode y₁.1.S y₁.1.st.1) (direct_sgnG mode y₁.1.S y₁.1.st.1 _) hA mode y₁.1.S)
    [] _ hw
  simp only [List.length_nil, zero_add] at h
  exact (wtSum_le hW _).trans (Nat.mul_le_mul_left W h)

/-- **The recorded queries of the twin against hybrid 0.** With a lazily sampled compression
function, an event of the compression queries that the twin records is at most as probable as
in the real end of hybrid 0, up to the average exhaustion term. -/
theorem prEvent_outS3_le (E : RecL → Bool) (hE : E [] = false) :
    Pr{let z ← outS3 mode A}[E z.2.2 = true] ≤
      Pr{let o ← outR mode A 0}[(o.map fun y : RecOut => E y.2).getD false = true] +
        exhAvg mode := by
  have h2 := prTrue_implR_map (fun o : Option RecOut => (o.map fun y : RecOut => E y.2).getD false)
    (gameRO (stepK 0) (udTwO 0 mode A))
  rw [outS3, outR, ← avg_evalAt, ← h2, prTrue, ← avg_evalAt, exhAvg, ← avg_add]
  refine avg_mono fun g => ?_
  have eR : (fun o : Option RecOut => (o.map fun y : RecOut => E y.2).getD false) <$>
      gameRO (stepK 0) (udTwO 0 mode A) =
      (fun o : Option Bool => o.getD false) <$>
        gameRO (stepK 0) ((udTwO 0 mode A).map fun y : RecOut => E y.2) := by
    rw [gameRO_map, Functor.map_map]
  rw [eR]
  have e2 := prTrue_smUd_udTwO g 0 true mode A (fun y : RecOut => E y.2) hE
  simp only [↓reduceIte] at e2
  have e3 := (prTrue_evalAt_gameRO (stepK 0) g _ (udTw_inK 0 mode A)).trans e2
  rw [prTrue] at e3
  rw [e3]
  exact prEvent_rec_stcrTwin_le mode A g E

/-- The tails of a recorded count of the twin against hybrid 0. -/
theorem prEvent_cntS_le (wt : Security.Compression.Query → ℕ) (j : ℕ) :
    Pr{let z ← outS3 mode A}[j < cntS wt z.2] ≤
      Pr{let o ← outR mode A 0}[j < cntW wt o] + exhAvg mode := by
  have e1 : (fun z : StcrA × (Stage2Out × RecL) => j < cntS wt z.2) =
      fun z => (fun L => decide (j < wtSum wt L)) z.2.2 = true :=
    funext fun z => propext (by simp [cntS])
  have e2 : (fun o : Option RecOut => j < cntW wt o) =
      fun o => (o.map fun y : RecOut => (fun L => decide (j < wtSum wt L)) y.2).getD false = true :=
    funext fun o => propext (by rcases o with _ | y <;> simp [cntW])
  rw [e1, e2]
  exact prEvent_outS3_le mode A (fun L => decide (j < wtSum wt L)) (by simp [wtSum])

/-- **The weighted count of the twin is at most that of hybrid 0**, plus the largest weight times
the cost of the adversary times the average exhaustion term. -/
theorem stcrCountW_le {q qs : ℕ} (hA : A.QueryBound q qs) {wt : Security.Compression.Query → ℕ}
    {W : ℕ} (hW : ∀ x, wt x ≤ W) :
    stcrCountW mode A wt ≤ udCountR mode A wt + (W * q : ℕ) * exhAvg mode :=
  tsum_mul_le_add_of_prEvent_le (outS3 mode A) (outR mode A 0) (fun z => cntS wt z.2) (cntW wt)
    (W * q) (fun _ hz => cntS_le mode A hA hW hz) (exhAvg mode) fun j => prEvent_cntS_le mode A wt j

end Lazy

/-- **`Hops.stcr`: S-TCR(Prop) of `stcrRed` in the compression model.** The average advantage is
at most `2^-160` times the count of the finals of G in hybrid 0, plus three terms of second order
(`n_T = q_G`, `N₁ = q_G · 2^32`) and the average exhaustion term, once alone and once times
`q / 2^160`. -/
theorem hop_stcr (mode : Mode) {A : Security.Compression.Adversary} {q qs : ℕ}
    (hA : A.QueryBound q qs) :
    avg (fun g => sTcrAdvantage (collection (hashesAt g)) (memberG (hashesAt g)) qualifies smallest
        ((wotsC (hashesAt g)).stcrRed (redWots (hashesAt g) mode (stdAdv g A)))) ≤
      1 / 2 ^ 160 * udCountR mode A (fun x => if gFinal x = true then 1 else 0) +
        ((1 / 2 ^ 160 * (2 ^ 32 : ℕ) * (1 / 2 ^ 256 * q * q) +
          (TargetCounts.qG TargetCounts.bonsai * 2 ^ 32 : ℕ) * (1 / 2 ^ 256) * q +
          1 / 2 ^ 256 * q * (TargetCounts.qG TargetCounts.bonsai * (1 / 2 ^ 160) * q)) +
          (1 / 2 ^ 160 * ((1 * q : ℕ) * exhAvg mode) + exhAvg mode)) := by
  have hc : classCount gFinal (stcrTwin mode A) ≤
      udCountR mode A (fun x => if gFinal x = true then 1 else 0) + (1 * q : ℕ) * exhAvg mode :=
    (classCount_stcrTwin_le mode A gFinal).trans (stcrCountW_le mode A hA (W := 1) fun x => by
      split <;> omega)
  refine (avg_sTcrAdvantage_le mode hA).trans ?_
  calc 1 / 2 ^ 160 * classCount gFinal (stcrTwin mode A) +
        (1 / 2 ^ 160 * (2 ^ 32 : ℕ) * (1 / 2 ^ 256 * q * q) +
          (TargetCounts.qG TargetCounts.bonsai * 2 ^ 32 : ℕ) * (1 / 2 ^ 256) * q +
          1 / 2 ^ 256 * q * (TargetCounts.qG TargetCounts.bonsai * (1 / 2 ^ 160) * q)) +
        exhAvg mode
      ≤ 1 / 2 ^ 160 * (udCountR mode A (fun x => if gFinal x = true then 1 else 0) +
          (1 * q : ℕ) * exhAvg mode) +
        (1 / 2 ^ 160 * (2 ^ 32 : ℕ) * (1 / 2 ^ 256 * q * q) +
          (TargetCounts.qG TargetCounts.bonsai * 2 ^ 32 : ℕ) * (1 / 2 ^ 256) * q +
          1 / 2 ^ 256 * q * (TargetCounts.qG TargetCounts.bonsai * (1 / 2 ^ 160) * q)) +
        exhAvg mode := by gcongr
    _ = _ := by ring

end BonsaiProof.Compression
