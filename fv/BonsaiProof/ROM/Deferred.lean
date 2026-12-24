import BonsaiProof.ROM.LabelGames
import BonsaiProof.Scheme.WotsCAntichain
import VCVio.OracleComp.QueryTracking.RandomOracle.ExpectedPotential

/-!
# Deferred draws, and the probability of a conflict

The masked label game has the distribution of the deferred game followed by a fill that draws the
pending cells, and a conflict there has probability at most `q / 2^160`.

- `fillRun st` draws the pending cells of a state of the deferred game; the cells drawn before
  the fill are the named ones.
- `intertwines_fill`: a step of the deferred game and then the fill is the fill and then the step
  of the masked game.
- `prEvent_mask_eq_defer`: an event of the final state of the masked game has the probability of
  the event after the deferred game and the fill.
- `prEvent_mask_conflict_le`: for a computation with at most `q` hash queries of non-honest
  owners, run in the masked game, and a secret `s` drawn independently with point probabilities
  at most `1 / 2^160`: a conflict has probability at most `q / 2^160`. The proof passes to the
  deferred game and the fill, and draws `s` last. Each logged call of F is charged once: when
  the label of the parent of its address is drawn, or, at an address without parent, when `s`
  is drawn.
-/

open OracleSpec OracleComp ENNReal

namespace BonsaiProof.ROM

open BonsaiSpec.Scheme BonsaiSpec.Security.Oracle BonsaiSpec.Security.Games BonsaiProof.Scheme
  BonsaiProof.StandardModel
open BonsaiProof.Scheme.Encodings (zeroNode)

/-! ## The fill -/

/-- The queries that draw the cells of a list. -/
def fillP : List Address → OracleComp labSpec Unit
  | [] => pure ()
  | A :: l => liftM (labSpec.query A) >>= fun _ => fillP l

theorem fillP_append (l : List Address) (A : Address) :
    fillP (l ++ [A]) = fillP l >>= fun _ => liftM (labSpec.query A) >>= fun _ => pure () := by
  induction l with
  | nil => simp [fillP]
  | cons B l ih => simp [fillP, ih]

/-- The labels after the cells of the list are drawn. -/
def fillLab (l : List Address) (lab : LabCache) : ProbComp LabCache :=
  Prod.snd <$> (simulateQ labSpec.randomOracle (fillP l)).run lab

/-- **The fill.** The pending cells are drawn; the cells drawn before the fill are the named
ones. -/
def fillRun (st : LState (List Address)) : ProbComp (LState (Address → Bool)) :=
  (fun lab => ((st.1.1, lab, fun A => (st.1.2.1 A).isSome), st.2)) <$> fillLab st.1.2.2 st.1.2.1

/-- The fill only adds labels. -/
theorem le_of_mem_support_fillLab {l : List Address} {lab lab' : LabCache}
    (h : lab' ∈ support (fillLab l lab)) : lab ≤ lab' := by
  rw [fillLab, support_map] at h
  obtain ⟨w, hw, rfl⟩ := h
  exact OracleComp.simulateQ_run_preservesInv labSpec.randomOracle (fun c => lab ≤ c)
    (fun t c hc y hy => hc.trans (QueryImpl.withCaching_cache_le _ _ _ _ hy)) _ lab le_rfl w hw

/-- A draw of a label and then the fill is the fill and then the draw. -/
theorem evalDist_draw_fill_swap {β : Type} [MeasurableSpace β] (A : Address) (l : List Address)
    (lab : LabCache) (f : Node → LabCache → ProbComp β) :
    𝒟[(labSpec.randomOracle A).run lab >>= fun z => fillLab l z.2 >>= fun c => f z.1 c] =
      𝒟[fillLab l lab >>= fun c => (labSpec.randomOracle A).run c >>= fun z => f z.1 z.2] := by
  simp only [fillLab, bind_map_left]
  exact randomOracle.evalDist_run_bind_simulateQ_run_swap A (fillP l) lab fun u _ c => f u c

/-- The fill with one more pending cell draws that cell last. -/
theorem fillLab_append (l : List Address) (A : Address) (lab : LabCache) :
    fillLab (l ++ [A]) lab =
      fillLab l lab >>= fun c => Prod.snd <$> (labSpec.randomOracle A).run c := by
  simp only [fillLab, fillP_append, simulateQ_bind, StateT.run_bind, map_bind, bind_map_left,
    simulateQ_spec_query, simulateQ_pure, StateT.run_pure, map_pure]
  refine bind_congr fun w => ?_
  rw [map_eq_bind_pure_comp]
  rfl

/-- On a filled state, the parent of `A` is named with the label `X` exactly when it was drawn
with the label `X` before the fill. -/
theorem maskMatch_fill {main : hashSpec.QueryCache} {lab lab' : LabCache} (hle : lab ≤ lab')
    (A : Address) (X : Node) :
    MaskMatch (main, lab', fun B => (lab B).isSome) A X ↔ Linked lab A X := by
  constructor
  · rintro ⟨c, hc, hl, hn⟩
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hn
    have h' : lab' c = some v := hle hv
    have hl' : lab' c = some X := hl
    rw [h'] at hl'
    exact ⟨c, hc, hv.trans hl'⟩
  · rintro ⟨c, hc, hl⟩
    exact ⟨c, hc, hle hl, by simp [hl]⟩

/-- After a draw at `A`, the drawn cells are those drawn before, and `A`. -/
theorem isSome_after_draw {A : Address} {lab : LabCache} {z : Node × LabCache}
    (hz : z ∈ support ((labSpec.randomOracle A).run lab)) :
    (fun B => (z.2 B).isSome) = Function.update (fun B => (lab B).isSome) A true := by
  funext B
  rw [randomOracle.run_eq] at hz
  by_cases hB : B = A
  · subst hB
    rw [Function.update_self]
    cases h : lab B with
    | some v =>
      rw [h, support_pure, Set.mem_singleton_iff] at hz
      rw [hz]
      simp [h]
    | none =>
      rw [h, mem_support_bind_iff] at hz
      obtain ⟨u, -, hz⟩ := hz
      rw [support_pure, Set.mem_singleton_iff] at hz
      rw [hz]
      simp
  · rw [Function.update_of_ne hB]
    cases h : lab A with
    | some v =>
      rw [h, support_pure, Set.mem_singleton_iff] at hz
      rw [hz]
    | none =>
      rw [h, mem_support_bind_iff] at hz
      obtain ⟨u, -, hz⟩ := hz
      rw [support_pure, Set.mem_singleton_iff] at hz
      rw [hz]
      exact congrArg Option.isSome (QueryCache.cacheQuery_of_ne _ _ hB)

/-! ## The masked game is the deferred game and the fill -/

/-- The base state of the fill. -/
def fillB (b : LBase (List Address)) : ProbComp (LBase (Address → Bool)) :=
  (fun lab => (b.1, lab, fun A => (b.2.1 A).isSome)) <$> fillLab b.2.2 b.2.1

/-- A read in the deferred game and then the fill is the fill and then the read of the masked
game. -/
theorem evalDist_draw_fillB {β : Type} [MeasurableSpace β] (A : Address)
    (b : LBase (List Address)) (f : Node → LBase (Address → Bool) → ProbComp β) :
    𝒟[(drawOp A).run b >>= fun z => fillB z.2 >>= fun b' => f z.1 b'] =
      𝒟[fillB b >>= fun b' => (nameOp A).run b' >>= fun z => f z.1 z.2] := by
  obtain ⟨main, lab, l⟩ := b
  simp only [drawOp_run, nameOp_run, fillB, bind_map_left, Functor.map_map]
  rw [← evalDist_draw_fill_swap A l lab fun u c =>
    f u (main, c, Function.update (fun B => (lab B).isSome) A true)]
  refine evalDist_bind_congr_of_support _ _ _ fun z hz => ?_
  rw [isSome_after_draw hz]

/-- A query to the main cache commutes with the fill. -/
theorem evalDist_pub_fillB {β : Type} [MeasurableSpace β] (t : Point)
    (b : LBase (List Address)) (f : t.Out → LBase (Address → Bool) → ProbComp β) :
    𝒟[(pubOp t).run b >>= fun z => fillB z.2 >>= fun b' => f z.1 b'] =
      𝒟[fillB b >>= fun b' => (pubOp t).run b' >>= fun z => f z.1 z.2] := by
  obtain ⟨main, lab, l⟩ := b
  simp only [pubOp_run, fillB, bind_map_left]
  exact OracleComp.evalDist_bind_bind_swap ((hashSpec.randomOracle t).run main) (fillLab l lab)
    fun (z : t.Out × hashSpec.QueryCache) c => f z.1 (z.2, c, fun A => (lab A).isSome)

/-- One hash query in the deferred game and then the fill is the fill and then the query in the
masked game. -/
theorem evalDist_labStep_fillB {β : Type} [MeasurableSpace β] (S : Node) (o : Owner) (t : Point)
    (b : LBase (List Address)) (f : t.Out → LBase (Address → Bool) → ProbComp β) :
    𝒟[(labStep S deferOps o t).run b >>= fun z => fillB z.2 >>= fun b' => f z.1 b'] =
      𝒟[fillB b >>= fun b' => (labStep S maskOps o t).run b' >>= fun z => f z.1 z.2] := by
  by_cases hc : IsCellPoint S t
  · obtain ⟨A, X, rfl⟩ : ∃ A X, t = .blake2s noPersonalization (fBytes S A X) := hc
    by_cases ho : o = .post
    · subst ho
      by_cases hX : X = zeroNode
      · subst hX
        rw [labStep_cell_post_read, labStep_cell_post_read]
        simp only [StateT.run_map, bind_map_left]
        exact evalDist_draw_fillB A b fun u b' => f (toOut _ u) b'
      · rw [labStep_cell_post_touch S _ A hX, labStep_cell_post_touch S _ A hX]
        obtain ⟨main, lab, l⟩ := b
        simp only [deferOps, maskOps, StateT.run_map, StateT.run_mk, bind_map_left, map_pure,
          pure_bind, fillB, fillLab_append, drawOp_run, bind_assoc, Functor.map_map]
    · rw [labStep_cell S _ ho, labStep_cell S _ ho]
      by_cases hh : o.honest = true
      · simp only [deferOps, maskOps, StateT.run_mk, hh, ↓reduceIte, pure_bind]
      · by_cases hl : Linked b.2.1 A X
        · have h₁ : (deferOps.cls o A X (fBytes S A X)).run b =
              (toOut (fBytes S A X) <$> drawOp A).run b := by
            simp only [deferOps, StateT.run_mk, hh, hl, Bool.false_eq_true, ↓reduceIte]
          rw [h₁]
          simp only [StateT.run_map, bind_map_left]
          refine (evalDist_draw_fillB A b fun u b' => f (toOut _ u) b').trans ?_
          refine evalDist_bind_congr_of_support _ _ _ fun b' hb' => ?_
          rw [fillB, support_map] at hb'
          obtain ⟨lab', hlab', rfl⟩ := hb'
          have hm := (maskMatch_fill (main := b.1) (le_of_mem_support_fillLab hlab') A X).mpr hl
          have h₂ : (maskOps.cls o A X (fBytes S A X)).run
              (b.1, lab', fun A => (b.2.1 A).isSome) =
              (toOut (fBytes S A X) <$> nameOp A).run (b.1, lab', fun A => (b.2.1 A).isSome) := by
            simp only [maskOps, StateT.run_mk, hh, hm, Bool.false_eq_true, ↓reduceIte]
          rw [h₂]
          simp only [StateT.run_map, bind_map_left]
        · have h₁ : (deferOps.cls o A X (fBytes S A X)).run b =
              (pubOp (.blake2s noPersonalization (fBytes S A X))).run b := by
            simp only [deferOps, StateT.run_mk, hh, hl, Bool.false_eq_true, ↓reduceIte]
          rw [h₁]
          refine (evalDist_pub_fillB (.blake2s noPersonalization (fBytes S A X)) b f).trans ?_
          refine evalDist_bind_congr_of_support _ _ _ fun b' hb' => ?_
          rw [fillB, support_map] at hb'
          obtain ⟨lab', hlab', rfl⟩ := hb'
          have hm : ¬ MaskMatch (b.1, lab', fun A => (b.2.1 A).isSome) A X := fun h =>
            hl ((maskMatch_fill (le_of_mem_support_fillLab hlab') A X).mp h)
          have h₂ : (maskOps.cls o A X (fBytes S A X)).run
              (b.1, lab', fun A => (b.2.1 A).isSome) =
              (pubOp (.blake2s noPersonalization (fBytes S A X))).run
                (b.1, lab', fun A => (b.2.1 A).isSome) := by
            simp only [maskOps, StateT.run_mk, hh, hm, Bool.false_eq_true, ↓reduceIte]
          rw [h₂]
  · by_cases ho : o = .post
    · subst ho
      rw [labStep_post_of_not_cell S _ hc, labStep_post_of_not_cell S _ hc]
      simp only [StateT.run_pure, pure_bind]
    · rw [labStep_of_not_cell S _ ho hc, labStep_of_not_cell S _ ho hc]
      exact evalDist_pub_fillB t b f

theorem fillRun_eq (st : LState (List Address)) :
    fillRun st = (fun b => (b, st.2)) <$> fillB st.1 := by
  simp only [fillRun, fillB, Functor.map_map]

/-- **The fill intertwines the deferred game with the masked game.** -/
theorem intertwines_fill (S : Node) :
    QueryImpl.Intertwines fillRun (labImpl S deferOps) (labImpl S maskOps) := by
  intro t st β _ f
  rcases t with n | ⟨o, t⟩
  · simp only [labImpl_run_inl, bind_map_left]
    exact OracleComp.evalDist_bind_bind_swap _ _ fun u s' => f u s'
  · simp only [labImpl_run_inr, fillRun_eq, bind_map_left]
    exact evalDist_labStep_fillB S o t st.1 fun u b => f u (b, qlogStep o t st.2)

/-- **The masked game is the deferred game and the fill.** An event of the final state of the
masked game, from no labels, has the probability of the event after the run of the deferred game
and the fill. -/
theorem prEvent_mask_eq_defer (S : Node) {α : Type} (oa : OracleComp ownedGameSpec α)
    (main₀ : hashSpec.QueryCache) (P : LState (Address → Bool) → Prop) :
    Pr{let z ← (simulateQ (labImpl S maskOps) oa).run ((main₀, ∅, fun _ => false), [])}[P z.2] =
      Pr{let z ← (simulateQ (labImpl S deferOps) oa).run ((main₀, ∅, []), [])
         let w ← fillRun z.2}[P w] := by
  classical
  have h := (intertwines_fill S).evalDist_simulateQ_run oa ((main₀, ∅, []), [])
    (γ := Bool) fun _ st => (pure (decide (P st)) : ProbComp Bool)
  have hinit : fillRun ((main₀, ∅, []), []) =
      pure ((main₀, ∅, fun _ => false), []) := by
    simp only [fillRun, fillLab, fillP, simulateQ_pure, StateT.run_pure, map_pure]
    rfl
  rw [hinit, pure_bind] at h
  have e₁ := prEvent_eq_evalDist_decide
    ((simulateQ (labImpl S maskOps) oa).run ((main₀, ∅, fun _ => false), [])) fun z => P z.2
  have e₂ := prEvent_eq_evalDist_decide
    ((simulateQ (labImpl S deferOps) oa).run ((main₀, ∅, []), []) >>= fun z => fillRun z.2) P
  rw [bind_assoc, h, ← e₁] at e₂
  simpa only [prEvent_norm] using e₂.symm

/-! ## Guesses in the query log -/

/-- The point is a call of F at an address whose parent is `B`: a guess of the label of `B`. -/
def guessAt (S : Node) (B : Address) (t : Point) : Bool :=
  (cellOf S t).any fun AX => par AX.1 == some B

/-- The point is a call of F at an address without parent: a guess of SK.seed. -/
def guessRoot (S : Node) (t : Point) : Bool :=
  (cellOf S t).any fun AX => (par AX.1).isNone

/-- The point is a call of F at an address whose parent is drawn. -/
def chargedPt (S : Node) (lab : LabCache) (t : Point) : Bool :=
  (cellOf S t).any fun AX => (par AX.1).any fun c => (lab c).isSome

/-- The number of logged calls of F at addresses whose parent is drawn. -/
def labCharged (S : Node) (lab : LabCache) (ql : List Point) : ℕ := ql.countP (chargedPt S lab)

/-- Drawing the label of `B` charges the guesses of that label. -/
theorem labCharged_draw (S : Node) {lab : LabCache} {B : Address} (hB : lab B = none) (u : Node)
    (ql : List Point) :
    labCharged S (lab.cacheQuery B u) ql = labCharged S lab ql + ql.countP (guessAt S B) := by
  have hpt : ∀ t, (chargedPt S (lab.cacheQuery B u) t = (chargedPt S lab t || guessAt S B t)) ∧
      ¬ (chargedPt S lab t = true ∧ guessAt S B t = true) := by
    intro t
    unfold chargedPt guessAt
    cases cellOf S t with
    | none => simp
    | some AX =>
      cases hp : par AX.1 with
      | none => simp [hp]
      | some c =>
        by_cases hc : c = B
        · subst hc
          simp [hp, hB]
        · have : (lab.cacheQuery B u) c = lab c := QueryCache.cacheQuery_of_ne _ _ hc
          simp [hp, hc]
  unfold labCharged
  induction ql with
  | nil => rfl
  | cons t ql ih =>
    obtain ⟨h₁, h₂⟩ := hpt t
    simp only [List.countP_cons, ih, h₁]
    cases h₃ : chargedPt S lab t <;> cases h₄ : guessAt S B t <;> simp_all <;> omega

theorem labCharged_qlogStep (S : Node) (lab : LabCache) (o : Owner) (t : Point)
    (ql : List Point) : labCharged S lab ql ≤ labCharged S lab (qlogStep o t ql) := by
  unfold qlogStep labCharged
  split
  · exact le_rfl
  · rw [List.countP_cons]
    exact Nat.le_add_right _ _

/-- Each logged point is charged at most once: at the draw of a parent, or as a guess of
SK.seed. -/
theorem labCharged_add_root_le (S : Node) (lab : LabCache) (ql : List Point) :
    labCharged S lab ql + ql.countP (guessRoot S) ≤ ql.length := by
  have hpt : ∀ t, ¬ (chargedPt S lab t = true ∧ guessRoot S t = true) := by
    intro t
    unfold chargedPt guessRoot
    cases cellOf S t with
    | none => simp
    | some AX => cases hp : par AX.1 <;> simp [hp]
  unfold labCharged
  induction ql with
  | nil => simp
  | cons t ql ih =>
    have h := hpt t
    simp only [List.countP_cons, List.length_cons]
    cases h₃ : chargedPt S lab t <;> cases h₄ : guessRoot S t <;> simp_all <;> omega

/-! ## Conflicts at drawn parents -/

/-- A conflict at an address with a parent: the main cache holds the point of F at some address
with the label of its parent. -/
def LinkConflict (S : Node) (main : hashSpec.QueryCache) (lab : LabCache) : Prop :=
  ∃ A X, Linked lab A X ∧ main (.blake2s noPersonalization (fBytes S A X)) ≠ none

/-- Every call of F under `S` in the main cache is logged. -/
def MainLogged (S : Node) (main : hashSpec.QueryCache) (ql : List Point) : Prop :=
  ∀ A X, main (.blake2s noPersonalization (fBytes S A X)) ≠ none →
    .blake2s noPersonalization (fBytes S A X) ∈ ql

theorem labConflict_iff {S s : Node} {main : hashSpec.QueryCache} {lab : LabCache} :
    LabConflict S s main lab ↔ LinkConflict S main lab ∨
      ∃ A, par A = none ∧ main (.blake2s noPersonalization (fBytes S A s)) ≠ none := by
  constructor
  · rintro ⟨A, X, hE, hm⟩
    rcases expected_iff.mp hE with hl | ⟨hp, rfl⟩
    · exact .inl ⟨A, X, hl, hm⟩
    · exact .inr ⟨A, hp, hm⟩
  · rintro (⟨A, X, hl, hm⟩ | ⟨A, hp, hm⟩)
    · exact ⟨A, X, hl.expected, hm⟩
    · exact ⟨A, s, expected_iff.mpr (.inr ⟨hp, rfl⟩), hm⟩

/-- A uniform node takes each value with probability `2^-160`. -/
theorem prEvent_node_eq_le (v : Node) :
    Pr{let u ← ($ᵗ Node : ProbComp Node)}[u = v] ≤ 1 / 2 ^ 160 := by
  rw [SampleableType.prEvent_uniformSample_eq_singleton_natCard, WotsCAntichain.natCard_node,
    one_div]
  norm_num

/-- A secret with point probabilities at most `ε` is guessed by the payload of one of the logged
points that satisfy `g` with probability at most `ε` times their number. -/
theorem prEvent_payload_le {ms : ProbComp Node} {ε : ℝ≥0∞} (S : Node)
    (hε : ∀ v, Pr{let u ← ms}[u = v] ≤ ε) (ql : List Point) (g : Point → Bool) :
    Pr{let u ← ms}[∃ t ∈ ql.filter g, (cellOf S t).map (·.2) = some u] ≤
      ql.countP g * ε := by
  rw [List.countP_eq_length_filter]
  refine prEvent_exists_mem_list_le ms _ (fun t u => (cellOf S t).map (·.2) = some u)
    fun t _ => ?_
  cases h : (cellOf S t).map (·.2) with
  | none => simp
  | some v =>
    exact (prEvent_mono _ _ _ fun u hu => (Option.some.inj hu).symm).trans (hε v)

/-- **Drawing a label hits a logged guess** with probability at most `2^-160` times the number of
guesses of that label. -/
theorem prEvent_draw_linkConflict_le {S : Node} {main : hashSpec.QueryCache} {lab : LabCache}
    {ql : List Point} (hlog : MainLogged S main ql) (hc : ¬ LinkConflict S main lab)
    (B : Address) :
    Pr{let u ← ($ᵗ Node : ProbComp Node)}[LinkConflict S main (lab.cacheQuery B u)] ≤
      ql.countP (guessAt S B) * (1 / 2 ^ 160) := by
  refine (prEvent_mono _ _ _ fun u hu => ?_).trans
    (prEvent_payload_le S prEvent_node_eq_le ql (guessAt S B))
  obtain ⟨A, X, ⟨c, hp, hl⟩, hm⟩ := hu
  by_cases hcB : c = B
  · subst hcB
    rw [QueryCache.cacheQuery_self] at hl
    refine ⟨_, List.mem_filter.mpr ⟨hlog A X hm, ?_⟩, ?_⟩
    · simp [guessAt, cellOf_fBytes, hp]
    · simp only [cellOf_fBytes, Option.map_some]
      exact hl.symm
  · rw [QueryCache.cacheQuery_of_ne _ _ hcB] at hl
    exact (hc ⟨A, X, ⟨c, hp, hl⟩, hm⟩).elim

/-- The bad states of the potential argument: some call of F in the main cache is not logged, or
there is a conflict at a drawn parent. -/
def DeferBad (S : Node) (st : LState (List Address)) : Prop :=
  MainLogged S st.1.1 st.2 → LinkConflict S st.1.1 st.1.2.1

/-- A step of the deferred game leaves the base state up to the pending cells, or fills the main
cache, or draws a label. The log of a query to the main cache at a call of F holds its point. -/
theorem defer_step_cases (S : Node) (o : Owner) (t : Point) (b : LBase (List Address)) :
    (∀ z ∈ support ((labStep S deferOps o t).run b), z.2.1 = b.1 ∧ z.2.2.1 = b.2.1) ∨
    (∀ z ∈ support ((labStep S deferOps o t).run b), z.2.2.1 = b.2.1 ∧
      (z.2.1 = b.1 ∨ z.2.1 = b.1.cacheQuery t z.1) ∧
      ∀ A X, t = .blake2s noPersonalization (fBytes S A X) →
        o.honest = false ∧ ¬ Linked b.2.1 A X) ∨
    (∃ (A : Address) (g : Node → t.Out), b.2.1 A = none ∧
      (labStep S deferOps o t).run b =
        (fun u => (g u, (b.1, b.2.1.cacheQuery A u, b.2.2))) <$> ($ᵗ Node)) := by
  have hdraw : ∀ (A : Address) (g : Node → t.Out),
      (labStep S deferOps o t).run b = (g <$> drawOp A).run b →
      (∀ z ∈ support ((labStep S deferOps o t).run b), z.2.1 = b.1 ∧ z.2.2.1 = b.2.1) ∨
      (∃ (A : Address) (g : Node → t.Out), b.2.1 A = none ∧
        (labStep S deferOps o t).run b =
          (fun u => (g u, (b.1, b.2.1.cacheQuery A u, b.2.2))) <$> ($ᵗ Node)) := by
    intro A g h
    cases hA : b.2.1 A with
    | some v =>
      left
      intro z hz
      rw [h, StateT.run_map, drawOp_run_of_some hA, map_pure, support_pure,
        Set.mem_singleton_iff] at hz
      rw [hz]
      exact ⟨rfl, rfl⟩
    | none =>
      right
      refine ⟨A, g, hA, ?_⟩
      rw [h, StateT.run_map, drawOp_run_of_none hA, Functor.map_map]
  have hpub : (labStep S deferOps o t).run b = (pubOp t).run b →
      ∀ z ∈ support ((labStep S deferOps o t).run b), z.2.2.1 = b.2.1 ∧
        (z.2.1 = b.1 ∨ z.2.1 = b.1.cacheQuery t z.1) := by
    intro h z hz
    rw [h] at hz
    rcases mem_support_pubOp hz with ⟨-, e⟩ | ⟨-, e⟩ <;> rw [e]
    · exact ⟨rfl, .inl rfl⟩
    · exact ⟨rfl, .inr rfl⟩
  by_cases hc : IsCellPoint S t
  · obtain ⟨A, X, rfl⟩ : ∃ A X, t = .blake2s noPersonalization (fBytes S A X) := hc
    by_cases ho : o = .post
    · subst ho
      by_cases hX : X = zeroNode
      · subst hX
        rcases hdraw A (toOut _) (by rw [labStep_cell_post_read]; rfl) with h | h
        · exact .inl h
        · exact .inr (.inr h)
      · left
        intro z hz
        rw [labStep_cell_post_touch S _ A hX] at hz
        simp only [deferOps, StateT.run_map, StateT.run_mk, map_pure, support_pure,
          Set.mem_singleton_iff] at hz
        rw [hz]
        exact ⟨rfl, rfl⟩
    · by_cases hh : o.honest = true
      · left
        intro z hz
        rw [labStep_cell S _ ho] at hz
        simp only [deferOps, StateT.run_mk, hh, ↓reduceIte, support_pure,
          Set.mem_singleton_iff] at hz
        rw [hz]
        exact ⟨rfl, rfl⟩
      · by_cases hl : Linked b.2.1 A X
        · rcases hdraw A (toOut _) (by
            rw [labStep_cell S _ ho]
            simp only [deferOps, StateT.run_mk, hh, hl, Bool.false_eq_true, ↓reduceIte])
            with h | h
          · exact .inl h
          · exact .inr (.inr h)
        · right; left
          intro z hz
          obtain ⟨h₁, h₂⟩ := hpub (by
            rw [labStep_cell S _ ho]
            simp only [deferOps, StateT.run_mk, hh, hl, Bool.false_eq_true, ↓reduceIte]) z hz
          refine ⟨h₁, h₂, fun A' X' e => ?_⟩
          obtain ⟨rfl, rfl⟩ := fBytes_inj (Point.blake2s.inj e).2
          exact ⟨by simpa using hh, hl⟩
  · by_cases ho : o = .post
    · subst ho
      left
      intro z hz
      rw [labStep_post_of_not_cell S _ hc] at hz
      simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
      rw [hz]
      exact ⟨rfl, rfl⟩
    · right; left
      intro z hz
      obtain ⟨h₁, h₂⟩ := hpub (by rw [labStep_of_not_cell S _ ho hc]) z hz
      exact ⟨h₁, h₂, fun A X e => (hc ⟨A, X, e⟩).elim⟩

/-! ## The three phases of the potential argument -/

open Classical in
/-- The credit of a state: the charged guesses, and one unit for a state that is not bad. -/
noncomputable def deferCredit (S : Node) (st : LState (List Address)) : ℝ≥0∞ :=
  labCharged S st.1.2.1 st.2 * (1 / 2 ^ 160) + if DeferBad S st then 0 else 1

/-- **One step of the deferred game from a state that is not bad.** The probability that the
step makes the state bad is paid by the growth of the charged guesses. -/
theorem defer_credit_step (S : Node) (t : ownedGameSpec.Domain) (st : LState (List Address))
    (hst : ¬ DeferBad S st) :
    ∃ w : ℝ≥0∞, Pr{let z ← (labImpl S deferOps t).run st}[DeferBad S z.2] ≤ w ∧
      ∀ z ∈ support ((labImpl S deferOps t).run st),
        w + labCharged S st.1.2.1 st.2 * (1 / 2 ^ 160) ≤
          labCharged S z.2.1.2.1 z.2.2 * (1 / 2 ^ 160) := by
  obtain ⟨hlog, hnc⟩ := Classical.not_imp.mp hst
  rcases t with n | ⟨o, t⟩
  · refine ⟨0, le_of_eq (prEvent_eq_zero_of_forall_mem_support _ _ fun z hz => ?_),
      fun z hz => ?_⟩ <;>
    · rw [labImpl_run_inl, support_map] at hz
      obtain ⟨_, -, rfl⟩ := hz
      first
        | exact hst
        | exact (zero_add _).le
  · obtain ⟨b, ql⟩ := st
    have hsub := subset_qlogStep o t ql
    rcases defer_step_cases S o t b with h | h | ⟨A, g, hA, h⟩
    · refine ⟨0, le_of_eq (prEvent_eq_zero_of_forall_mem_support _ _ fun z hz => ?_),
        fun z hz => ?_⟩ <;>
      · rw [labImpl_run_inr, support_map] at hz
        obtain ⟨w, hw, rfl⟩ := hz
        obtain ⟨e₁, e₂⟩ := h w hw
        first
          | (refine Classical.not_imp.mpr ⟨fun A X hm => hsub (hlog A X ?_), ?_⟩
             · simpa only [e₁] using hm
             · simpa only [e₁, e₂] using hnc)
          | (simp only [e₂, zero_add]
             exact mul_le_mul_left (Nat.cast_le.mpr (labCharged_qlogStep S _ o t ql)) _)
    · refine ⟨0, le_of_eq (prEvent_eq_zero_of_forall_mem_support _ _ fun z hz => ?_),
        fun z hz => ?_⟩
      · rw [labImpl_run_inr, support_map] at hz
        obtain ⟨w, hw, rfl⟩ := hz
        obtain ⟨e₂, e₁, hcell⟩ := h w hw
        rcases e₁ with e₁ | e₁
        · refine Classical.not_imp.mpr ⟨fun A X hm => hsub (hlog A X ?_), ?_⟩
          · simpa only [e₁] using hm
          · simpa only [e₁, e₂] using hnc
        · refine Classical.not_imp.mpr ⟨fun A X hm => ?_, ?_⟩
          · by_cases ht : .blake2s noPersonalization (fBytes S A X) = t
            · subst ht
              simp [qlogStep_of_not_honest (hcell A X rfl).1]
            · simp only [e₁] at hm
              rw [QueryCache.cacheQuery_of_ne _ _ ht] at hm
              exact hsub (hlog A X hm)
          · rintro ⟨A, X, hl, hm⟩
            simp only [e₂] at hl
            by_cases ht : .blake2s noPersonalization (fBytes S A X) = t
            · exact (hcell A X ht.symm).2 hl
            · simp only [e₁] at hm
              rw [QueryCache.cacheQuery_of_ne _ _ ht] at hm
              exact hnc ⟨A, X, hl, hm⟩
      · rw [labImpl_run_inr, support_map] at hz
        obtain ⟨w, hw, rfl⟩ := hz
        simp only [(h w hw).1, zero_add]
        exact mul_le_mul_left (Nat.cast_le.mpr (labCharged_qlogStep S _ o t ql)) _
    · refine ⟨(qlogStep o t ql).countP (guessAt S A) * (1 / 2 ^ 160), ?_, fun z hz => ?_⟩
      · rw [labImpl_run_inr, h, Functor.map_map, prEvent_map]
        have hlog' : MainLogged S b.1 (qlogStep o t ql) := fun A X hm => hsub (hlog A X hm)
        exact (prEvent_mono _ _ _ fun u hu => hu hlog').trans
          (prEvent_draw_linkConflict_le hlog' hnc A)
      · rw [labImpl_run_inr, h, Functor.map_map, support_map] at hz
        obtain ⟨u, -, rfl⟩ := hz
        simp only
        rw [labCharged_draw S hA, ← add_mul, Nat.cast_add, add_comm]
        exact mul_le_mul_left (add_le_add
          (Nat.cast_le.mpr (labCharged_qlogStep S _ o t ql)) le_rfl) _

/-- The charged guesses only grow along a step of the deferred game. -/
theorem labCharged_le_of_mem_support_defer (S : Node) (t : ownedGameSpec.Domain)
    (st : LState (List Address)) {z : ownedGameSpec.Range t × LState (List Address)}
    (hz : z ∈ support ((labImpl S deferOps t).run st)) :
    (labCharged S st.1.2.1 st.2 : ℝ≥0∞) * (1 / 2 ^ 160) ≤
      labCharged S z.2.1.2.1 z.2.2 * (1 / 2 ^ 160) := by
  have hle := (sle_of_mem_support_labImpl S deferOps_mono t st hz).1.2
  refine mul_le_mul_left (Nat.cast_le.mpr ?_) _
  have h₁ : labCharged S st.1.2.1 st.2 ≤ labCharged S z.2.1.2.1 st.2 := by
    refine List.countP_mono_left fun t _ ht => ?_
    unfold chargedPt at ht ⊢
    cases hc : cellOf S t with
    | none => simp [hc] at ht
    | some AX =>
      cases hp : par AX.1 with
      | none => simp [hc, hp] at ht
      | some c =>
        simp only [hc, hp, Option.any_some] at ht ⊢
        exact QueryCache.isSome_mono hle ht
  refine h₁.trans ?_
  rcases t with n | ⟨o, t⟩
  · rw [labImpl_run_inl, support_map] at hz
    obtain ⟨_, -, rfl⟩ := hz
    exact le_rfl
  · rw [labImpl_run_inr, support_map] at hz
    obtain ⟨w, -, rfl⟩ := hz
    exact labCharged_qlogStep S _ o t st.2

/-- The run of the deferred game does not lose credit. -/
theorem credit_defer (S : Node) {α : Type} (oa : OracleComp ownedGameSpec α)
    (st : LState (List Address)) :
    deferCredit S st ≤ ∑' z, Pr{let u ← (simulateQ (labImpl S deferOps) oa).run st}[u = z] *
      deferCredit S z.2 := by
  classical
  exact expected_credit_of_increments (labImpl S deferOps) (DeferBad S)
    (fun st => labCharged S st.1.2.1 st.2 * (1 / 2 ^ 160))
    (fun t st _ hz => labCharged_le_of_mem_support_defer S t st hz) (defer_credit_step S) oa st

/-- `DeferBad` for a main cache, a query log and labels. -/
def FillBad (S : Node) (main : hashSpec.QueryCache) (ql : List Point) (lab : LabCache) : Prop :=
  MainLogged S main ql → LinkConflict S main lab

/-- Some call of F in the main cache is not logged, or there is a conflict under `s`. -/
def SecretBad (S : Node) (main : hashSpec.QueryCache) (ql : List Point) (lab : LabCache)
    (s : Node) : Prop :=
  MainLogged S main ql → LabConflict S s main lab

open Classical in
/-- The credit of labels against a fixed main cache and query log. -/
noncomputable def fillCredit (S : Node) (main : hashSpec.QueryCache) (ql : List Point)
    (lab : LabCache) : ℝ≥0∞ :=
  labCharged S lab ql * (1 / 2 ^ 160) +
    if FillBad S main ql lab then 0 else 1

/-- The fill does not lose credit. -/
theorem credit_fill (S : Node) (main : hashSpec.QueryCache) (ql : List Point) (l : List Address)
    (lab : LabCache) :
    fillCredit S main ql lab ≤
      ∑' c, Pr{let u ← fillLab l lab}[u = c] * fillCredit S main ql c := by
  classical
  have hstep : ∀ (A : Address) (lab : LabCache), ∀ z ∈ support ((labSpec.randomOracle A).run lab),
      z.2 = lab ∨ (lab A = none ∧ z.2 = lab.cacheQuery A z.1) := by
    intro A lab z hz
    have h := mem_support_drawOp (γ := Unit) (A := A) (b := (∅, lab, ())) (z := (z.1, (∅, z.2, ())))
      (by rw [drawOp_run, support_map]; exact ⟨z, hz, rfl⟩)
    rcases h with ⟨-, e⟩ | ⟨hn, e⟩
    · exact .inl (congrArg (fun b : LBase Unit => b.2.1) e)
    · exact .inr ⟨hn, congrArg (fun b : LBase Unit => b.2.1) e⟩
  have h := expected_credit_of_increments labSpec.randomOracle
    (FillBad S main ql)
    (fun lab => labCharged S lab ql * (1 / 2 ^ 160)) (fun A lab z hz => ?_)
    (fun A lab hlab => ?_) (fillP l) lab
  · rw [fillLab, tsum_prEvent_map_mul]
    exact h
  · rcases hstep A lab z hz with e | ⟨hn, e⟩
    · rw [e]
    · rw [e]
      simp only [labCharged_draw S hn]
      exact mul_le_mul_left (Nat.cast_le.mpr (Nat.le_add_right _ _)) _
  · obtain ⟨hlog, hnc⟩ := Classical.not_imp.mp hlab
    cases hA : lab A with
    | some v =>
      refine ⟨0, ?_, fun z hz => ?_⟩
      · rw [randomOracle.run_eq, hA]
        exact le_of_eq (prEvent_eq_zero_of_forall_mem_support _ _ fun z hz => by
          rw [support_pure, Set.mem_singleton_iff] at hz
          rw [hz]
          exact hlab)
      · rcases hstep A lab z hz with e | ⟨hn, -⟩
        · rw [e, zero_add]
        · rw [hA] at hn
          cases hn
    | none =>
      refine ⟨ql.countP (guessAt S A) * (1 / 2 ^ 160), ?_, fun z hz => ?_⟩
      · rw [randomOracle.run_eq, hA]
        simp only [bind_pure_comp, prEvent_map]
        exact (prEvent_mono _ _ _ fun u hu => hu hlog).trans
          (prEvent_draw_linkConflict_le hlog hnc A)
      · rw [randomOracle.run_eq, hA, mem_support_bind_iff] at hz
        obtain ⟨u, -, hz⟩ := hz
        rw [support_pure, Set.mem_singleton_iff] at hz
        rw [hz]
        simp only
        rw [labCharged_draw S hA, ← add_mul, Nat.cast_add, add_comm]

open Classical in
/-- Drawing the secret does not lose credit, when every logged point is charged. -/
theorem credit_secret (S : Node) {ms : ProbComp Node}
    (hε : ∀ v, Pr{let u ← ms}[u = v] ≤ 1 / 2 ^ 160) (main : hashSpec.QueryCache)
    (ql : List Point) (lab : LabCache) :
    fillCredit S main ql lab ≤ ∑' s, Pr{let u ← ms}[u = s] *
      (ql.length * (1 / 2 ^ 160) +
        if SecretBad S main ql lab s then 0 else 1) := by
  have hsum : (∑' s, Pr{let u ← ms}[u = s] * ((ql.length : ℝ≥0∞) * (1 / 2 ^ 160) +
        if SecretBad S main ql lab s then 0 else 1)) =
      ql.length * (1 / 2 ^ 160) +
        Pr{let s ← ms}[¬ (SecretBad S main ql lab s)] := by
    have hc := tsum_prEvent_mul_of_const_on_support ms
      (f := fun _ => (ql.length : ℝ≥0∞) * (1 / 2 ^ 160)) (fun _ _ => rfl)
    calc _ = (∑' s, Pr{let u ← ms}[u = s] * ((ql.length : ℝ≥0∞) * (1 / 2 ^ 160))) +
          ∑' s, if ¬ (SecretBad S main ql lab s) then
            Pr{let u ← ms}[u = s] else 0 := by
          rw [← tsum_add]
          refine tsum_congr fun s => ?_
          by_cases h : SecretBad S main ql lab s
          · rw [ite_eq_left_of_eq_true _ _ (eq_true h),
              ite_eq_right_of_eq_false _ _ (eq_false (not_not.mpr h)), add_zero, add_zero]
          · rw [ite_eq_right_of_eq_false _ _ (eq_false h),
              ite_eq_left_of_eq_true _ _ (eq_true h), mul_add, mul_one]
      _ = _ := by rw [hc, prEvent_eq_tsum_ite]
  rw [hsum, fillCredit]
  have hle := labCharged_add_root_le S lab ql
  by_cases hb : FillBad S main ql lab
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hb), add_zero]
    exact (mul_le_mul_left (Nat.cast_le.mpr (by omega)) _).trans le_self_add
  · obtain ⟨hlog, hnc⟩ := Classical.not_imp.mp hb
    have hroot : Pr{let s ← ms}[SecretBad S main ql lab s] ≤
        ql.countP (guessRoot S) * (1 / 2 ^ 160) := by
      refine (prEvent_mono _ _ _ fun s hs => ?_).trans
        (prEvent_payload_le S hε ql (guessRoot S))
      rcases labConflict_iff.mp (hs hlog) with h | ⟨A, hp, hm⟩
      · exact (hnc h).elim
      · exact ⟨_, List.mem_filter.mpr ⟨hlog A s hm, by simp [guessRoot, cellOf_fBytes, hp]⟩, by
          simp [cellOf_fBytes]⟩
    have hone := prEvent_add_prEvent_not_eq_prEvent_true ms
      fun s => SecretBad S main ql lab s
    rw [prEvent_true_eq_one] at hone
    rw [ite_eq_right_of_eq_false _ _ (eq_false hb)]
    calc _ = labCharged S lab ql * (1 / 2 ^ 160) +
          (Pr{let s ← ms}[SecretBad S main ql lab s] +
            Pr{let s ← ms}[¬ (SecretBad S main ql lab s)]) := by rw [hone]
      _ ≤ labCharged S lab ql * (1 / 2 ^ 160) + (ql.countP (guessRoot S) * (1 / 2 ^ 160) +
            Pr{let s ← ms}[¬ (SecretBad S main ql lab s)]) :=
          add_le_add le_rfl (add_le_add hroot le_rfl)
      _ ≤ _ := by
          rw [← add_assoc, ← add_mul, ← Nat.cast_add]
          exact add_le_add (mul_le_mul_left (Nat.cast_le.mpr hle) _) le_rfl

/-- **Counting.** A run of a label game on a computation with at most `q` hash queries of
non-honest owners adds at most `q` points to the log. -/
theorem length_log_le_of_mem_support_labImpl {γ α : Type} (S : Node) (ops : LabOps γ)
    {oa : OracleComp ownedGameSpec α} {q : ℕ}
    (hq : IsQueryBoundP oa (IsOtherQuery Owner.honest) q) (st : LState γ) :
    ∀ z ∈ support ((simulateQ (labImpl S ops) oa).run st), z.2.2.length ≤ st.2.length + q := by
  refine IsQueryBoundP.cost_le_of_mem_support_run_simulateQ (fun st : LState γ => st.2.length)
    (fun t _ s z hz => ?_) (fun t ht s z hz => ?_) hq st
  · rw [log_labImpl_step S ops t s z hz]
    rcases t with n | ⟨o, x⟩
    · exact Nat.le_succ _
    · simp only [qlogStep]
      split <;> simp
  · rw [log_labImpl_step S ops t s z hz]
    rcases t with n | ⟨o, x⟩
    · exact le_rfl
    · have ho : o.honest = true := by simpa [IsOtherQuery] using ht
      simp [qlogStep, ho]

/-- **A conflict in the masked game has probability at most `q / 2^160`.** Run a computation with
at most `q` hash queries of non-honest owners in the masked game, from a main cache without calls
of F under `S`, and independently draw a secret `s` with point probabilities at most `2^-160`.
The final state has a conflict under `s` with probability at most `q / 2^160`. -/
theorem prEvent_mask_conflict_le (S : Node) {ms : ProbComp Node}
    (hε : ∀ v, Pr{let u ← ms}[u = v] ≤ 1 / 2 ^ 160) {α : Type}
    {oa : OracleComp ownedGameSpec α} {q : ℕ}
    (hq : IsQueryBoundP oa (IsOtherQuery Owner.honest) q) {main₀ : hashSpec.QueryCache}
    (h₀ : ∀ A X, main₀ (.blake2s noPersonalization (fBytes S A X)) = none) :
    Pr{let s ← ms
       let z ← (simulateQ (labImpl S maskOps) oa).run ((main₀, ∅, fun _ => false), [])}[
        LabConflict S s z.2.1.1 z.2.1.2.1] ≤ q / 2 ^ 160 := by
  classical
  set D := (simulateQ (labImpl S deferOps) oa).run ((main₀, ∅, []), []) with hD
  -- the three phases as one computation
  let X : ProbComp ((hashSpec.QueryCache × List Point × LabCache) × Node) :=
    (D >>= fun z => (fun c => (z.2.1.1, z.2.2, c)) <$> fillLab z.2.1.2.2 z.2.1.2.1) >>=
      fun y => (fun s => (y, s)) <$> ms
  have h1 : Pr{let s ← ms
               let z ← (simulateQ (labImpl S maskOps) oa).run ((main₀, ∅, fun _ => false), [])}[
        LabConflict S s z.2.1.1 z.2.1.2.1] =
      Pr{let x ← X}[LabConflict S x.2 x.1.1 x.1.2.2] := by
    have hc := prEvent_bind_congr_of_forall ms
      (fun _ => (simulateQ (labImpl S maskOps) oa).run ((main₀, ∅, fun _ => false), []))
      (fun _ => D >>= fun z => fillRun z.2)
      (fun s z => LabConflict S s z.2.1.1 z.2.1.2.1) (fun s w => LabConflict S s w.1.1 w.1.2.1)
      fun s => by
        have := prEvent_mask_eq_defer S oa main₀ fun st => LabConflict S s st.1.1 st.1.2.1
        simpa only [prEvent_norm] using this
    have hs := prEvent_bind_bind_swap ms (D >>= fun z => fillRun z.2)
      fun s w => pure (LabConflict S s w.1.1 w.1.2.1)
    simp only [prEvent_norm] at hc hs
    simp only [prEvent_norm, X]
    rw [hc, hs]
    simp only [fillRun, bind_map_left]
  rw [h1]
  have hinit : deferCredit S ((main₀, ∅, []), []) = 1 := by
    have hnb : ¬ DeferBad S ((main₀, ∅, []), []) := Classical.not_imp.mpr
      ⟨fun A X hm => (hm (h₀ A X)).elim, fun ⟨A, X, _, hm⟩ => hm (h₀ A X)⟩
    simp [deferCredit, labCharged, hnb]
  have hcredit : (1 : ℝ≥0∞) ≤ ∑' x, Pr{let u ← X}[u = x] *
      (x.1.2.1.length * (1 / 2 ^ 160) +
        if SecretBad S x.1.1 x.1.2.1 x.1.2.2 x.2 then 0 else 1) := by
    refine credit_bind (g := fun y => fillCredit S y.1 y.2.1 y.2.2) (credit_bind
      (g := fun z => deferCredit S z.2) (hinit ▸ credit_defer S oa _) fun z => ?_) fun y => ?_
    · rw [tsum_prEvent_map_mul]
      exact credit_fill S z.2.1.1 z.2.2 z.2.1.2.2 z.2.1.2.1
    · rw [tsum_prEvent_map_mul]
      exact credit_secret S hε y.1 y.2.1 y.2.2
  refine (prEvent_mono _ _ _ fun x hx => ?_).trans ((prEvent_le_expected_of_credit X
    (fun x => SecretBad S x.1.1 x.1.2.1 x.1.2.2 x.2)
    (fun x => x.1.2.1.length * (1 / 2 ^ 160)) hcredit).trans
    (tsum_prEvent_mul_le_of_forall_mem_support _ fun x hx => ?_))
  · exact fun _ => hx
  · simp only [X, mem_support_bind_iff, support_map, Set.mem_image] at hx
    obtain ⟨y, ⟨z, hz, c, -, rfl⟩, s, -, rfl⟩ := hx
    have hlen := length_log_le_of_mem_support_labImpl S deferOps hq _ z hz
    rw [List.length_nil, zero_add] at hlen
    rw [← mul_one_div (q : ℝ≥0∞)]
    exact mul_le_mul_left (Nat.cast_le.mpr hlen) _

end BonsaiProof.ROM
