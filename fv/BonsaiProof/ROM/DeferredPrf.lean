import BonsaiProof.ROM.Deferred
import VCVio.OracleComp.SimSemantics.StateT.UntilBad.Bind

/-!
# The deferred game with an oblivious SK.prf

The deferred game of `BonsaiProof/ROM/Deferred.lean`, with the honest queries at points with a
20-byte key answered from a second cache at their canonical points, whatever their key. SK.prf
does not enter it, so a guess of SK.prf and a guess of a label are charged to one budget.

**Statements.**

- `deferPrfImpl S`: the oblivious deferred game. `mergeD prf` reads its state as a state of the
  deferred game for the SK.prf `prf`: the points keyed by `prf` read the second cache.
- `dominated_deferPrf`: the deferred game on a computation whose honest queries at points with a
  20-byte key are forced to the key `prf` is dominated by the oblivious deferred game, read
  through `mergeD prf`, until a query of a non-honest owner keyed by `prf` is logged.
- `credit_deferPrf`, `credit_secret_prf`: the potential argument of the deferred game, on the
  oblivious deferred game, and the last draw of SK.seed and SK.prf together.
- `prEvent_deferPrf_le`: for a computation with at most `q` hash queries of non-honest owners,
  run in the oblivious deferred game and the fill, and SK.seed and SK.prf drawn independently
  with point probabilities at most `2^-160`: a conflict under SK.seed, or a logged query keyed
  by SK.prf, has probability at most `q / 2^160`.

**Proof.** A step of the deferred game reads and writes the main cache only at the point it
queries (`labStep_defer_merge`), so it commutes with the merge off the points keyed by `prf`. An
honest query at a point with a 20-byte key, forced to `prf`, reads and writes the merged cache
where the oblivious game reads and writes the second cache. A logged point is charged once: as a
guess of the label of the parent of its address, as a guess of SK.seed, or, at a point with a
20-byte key, as a guess of SK.prf (`labCharged_add_root_add_key20_le`).
-/

open OracleSpec OracleComp ENNReal

namespace BonsaiProof.ROM

open BonsaiSpec.Scheme BonsaiSpec.Security.Oracle BonsaiSpec.Security.Games BonsaiProof.Scheme
  BonsaiProof.StandardModel
open BonsaiProof.Scheme.Encodings (zeroNode)

/-! ## The oblivious deferred game -/

/-- The state of the oblivious deferred game: the state of the deferred game and the second
cache. -/
abbrev DState := LState (List Address) × hashSpec.QueryCache

/-- A query that the oblivious deferred game answers from the second cache: an honest owner other
than `post`, at a point with a 20-byte key. -/
def prfDiverted (o : Owner) (t : Point) : Bool :=
  o != .post && o.honest && (key20Class.sec t).isSome

/-- **The oblivious deferred game.** The honest queries at points with a 20-byte key, except those
of `post`, are answered from the second cache at their canonical points; all other queries by the
deferred game. -/
def deferPrfImpl (S : Node) : QueryImpl ownedGameSpec (StateT DState ProbComp) :=
  ⟨fun
    | .inl n => StateT.mk fun st =>
      (fun z => (z.1, (z.2, st.2))) <$> (labImpl S deferOps (.inl n)).run st.1
    | .inr (o, t) => StateT.mk fun st =>
      if prfDiverted o t then
        (fun z => (z.1, (st.1, z.2))) <$> (key20Class.canon.oracle t).run st.2
      else
        (fun z => (z.1, (z.2, st.2))) <$> (labImpl S deferOps (.inr (o, t))).run st.1⟩

/-- The state of the deferred game for the SK.prf `prf` that a state of the oblivious deferred
game stands for. -/
def mergeD (prf : Node) (st : DState) : LState (List Address) :=
  ((mergeCache key20Class prf st.1.1.1 st.2, st.1.1.2.1, st.1.1.2.2), st.1.2)

/-- The queries that the oblivious deferred game answers from the second cache. -/
def divertedQ : ownedGameSpec.Domain → Bool
  | .inl _ => false
  | .inr (o, t) => prfDiverted o t

theorem deferPrfImpl_run_of_not (S : Node) {t : ownedGameSpec.Domain}
    (ht : divertedQ t = false) (st : DState) :
    (deferPrfImpl S t).run st =
      (fun z => (z.1, (z.2, st.2))) <$> (labImpl S deferOps t).run st.1 := by
  rcases t with n | ⟨o, t⟩
  · rfl
  · simp only [divertedQ] at ht
    simp only [deferPrfImpl, StateT.run_mk, ht, Bool.false_eq_true, ↓reduceIte]

theorem deferPrfImpl_run_of_diverted (S : Node) {o : Owner} {t : Point}
    (ht : prfDiverted o t = true) (st : DState) :
    (deferPrfImpl S (.inr (o, t))).run st =
      (fun z => (z.1, (st.1, z.2))) <$> (key20Class.canon.oracle t).run st.2 := by
  simp only [deferPrfImpl, StateT.run_mk, ht, ↓reduceIte]

/-! ## A step of the deferred game commutes with the merge -/

/-- The base state of the deferred game with the main cache merged with the second cache `side`
for the SK.prf `prf`. -/
def mergeB (prf : Node) (side : hashSpec.QueryCache) (b : LBase (List Address)) :
    LBase (List Address) :=
  (mergeCache key20Class prf b.1 side, b.2.1, b.2.2)

theorem pubOp_merge {prf : Node} (side : hashSpec.QueryCache) {t : Point}
    (ht : key20Class.sec t ≠ some prf) (b : LBase (List Address)) :
    (fun z => (z.1, mergeB prf side z.2)) <$> (pubOp t).run b =
      (pubOp t).run (mergeB prf side b) := by
  have hm : (mergeB prf side b).1 t = b.1 t := by
    simp only [mergeB, mergeCache_apply, ht, ↓reduceIte]
  rw [pubOp_run, pubOp_run, Functor.map_map, randomOracle.run_eq, randomOracle.run_eq, hm]
  cases hr : b.1 t with
  | some u => simp [mergeB]
  | none =>
    simp only [bind_pure_comp, Functor.map_map]
    refine congrArg (· <$> _) (funext fun u => ?_)
    simp only [mergeB, mergeCache_cacheQuery key20Class b.1 side ht u]

theorem drawOp_merge (prf : Node) (side : hashSpec.QueryCache) (A : Address)
    (b : LBase (List Address)) :
    (fun z => (z.1, mergeB prf side z.2)) <$> (drawOp A).run b =
      (drawOp A).run (mergeB prf side b) := by
  rw [drawOp_run, drawOp_run, Functor.map_map]
  rfl

/-- **A step of the deferred game commutes with the merge** at a point that is not keyed by
`prf`: it reads and writes the main cache only at that point. -/
theorem labStep_defer_merge (S : Node) {prf : Node} (side : hashSpec.QueryCache) (o : Owner)
    {t : Point} (ht : key20Class.sec t ≠ some prf) (b : LBase (List Address)) :
    (fun z => (z.1, mergeB prf side z.2)) <$> (labStep S deferOps o t).run b =
      (labStep S deferOps o t).run (mergeB prf side b) := by
  have hpure : ∀ {β : Type} (u : β), (fun z => (z.1, mergeB prf side z.2)) <$>
      (pure (u, b) : ProbComp (β × LBase (List Address))) = pure (u, mergeB prf side b) :=
    fun _ => map_pure _ _
  by_cases hc : IsCellPoint S t
  · obtain ⟨A, X, rfl⟩ : ∃ A X, t = .blake2s noPersonalization (fBytes S A X) := hc
    by_cases ho : o = .post
    · subst ho
      by_cases hX : X = zeroNode
      · subst hX
        rw [labStep_cell_post_read, StateT.run_map, StateT.run_map, Functor.map_map]
        simp only [deferOps]
        rw [← drawOp_merge prf side A b, Functor.map_map]
      · rw [labStep_cell_post_touch S _ A hX]
        simp only [deferOps, StateT.run_map, StateT.run_mk, map_pure]
        rfl
    · rw [labStep_cell S _ ho]
      simp only [deferOps, StateT.run_mk]
      by_cases hh : o.honest = true
      · simp only [hh, ↓reduceIte]
        exact hpure _
      · have hl : Linked (mergeB prf side b).2.1 A X ↔ Linked b.2.1 A X := Iff.rfl
        by_cases hL : Linked b.2.1 A X
        · simp only [hh, hL, hl, Bool.false_eq_true, ↓reduceIte, StateT.run_map, Functor.map_map]
          rw [← drawOp_merge prf side A b, Functor.map_map]
        · simp only [hh, hL, hl, Bool.false_eq_true, ↓reduceIte]
          exact pubOp_merge side (by simp [key20Class]) b
  · by_cases ho : o = .post
    · subst ho
      rw [labStep_post_of_not_cell S _ hc, StateT.run_pure, StateT.run_pure]
      exact hpure _
    · rw [labStep_of_not_cell S _ ho hc]
      exact pubOp_merge side ht b

/-- A step of the deferred game at a point that is not keyed by `prf` commutes with
`mergeD prf`. -/
theorem labImpl_defer_mergeD (S : Node) {prf : Node} (side : hashSpec.QueryCache) (o : Owner)
    {t : Point} (ht : key20Class.sec t ≠ some prf) (st : LState (List Address)) :
    (fun z => (z.1, mergeD prf (z.2, side))) <$> (labImpl S deferOps (.inr (o, t))).run st =
      (labImpl S deferOps (.inr (o, t))).run (mergeD prf (st, side)) := by
  rw [labImpl_run_inr, labImpl_run_inr, Functor.map_map]
  have h := congrArg (fun m => (fun z => (z.1, (z.2, qlogStep o t st.2))) <$> m)
    (labStep_defer_merge S side o ht st.1)
  simp only [Functor.map_map] at h
  exact h

/-! ## Domination until a query keyed by SK.prf -/

/-- Forcing leaves a query at a point without a 20-byte key. -/
theorem compose_force20_of_none {σ : Type} (impl : QueryImpl ownedGameSpec (StateT σ ProbComp))
    (prf : Node) (o : Owner) {t : Point} (ht : key20Class.sec t = none) :
    (impl ∘ₛ forceImpl key20Class prf) (.inr (o, t)) = impl (.inr (o, t)) := by
  rw [QueryImpl.apply_compose]
  cases t with
  | blake2bKey20 k p i => simp [key20Class] at ht
  | _ =>
    cases ho : o.honest
    · simp only [forceImpl, ho, Bool.false_eq_true, ↓reduceIte]
      exact simulateQ_spec_query impl _
    · simp only [forceImpl, ho, ↓reduceIte]
      exact simulateQ_spec_query impl _

/-- Forcing sends an honest query at a point with a 20-byte key to the point keyed by `prf`. -/
theorem compose_force20_of_honest {σ : Type}
    (impl : QueryImpl ownedGameSpec (StateT σ ProbComp)) (prf : Node) {o : Owner}
    (ho : o.honest = true) (k : Node) (person : Vector UInt8 16) (i : Bytes) :
    (impl ∘ₛ forceImpl key20Class prf) (.inr (o, .blake2bKey20 k person i)) =
      impl (.inr (o, .blake2bKey20 prf person i)) := by
  rw [QueryImpl.apply_compose]
  simp only [forceImpl, ho, ↓reduceIte]
  exact simulateQ_spec_query impl _

/-- A query of a non-honest owner is not rewritten by forcing. -/
theorem compose_force20_of_not_honest {σ : Type}
    (impl : QueryImpl ownedGameSpec (StateT σ ProbComp)) (prf : Node) {o : Owner}
    (ho : o.honest = false) (t : Point) :
    (impl ∘ₛ forceImpl key20Class prf) (.inr (o, t)) = impl (.inr (o, t)) := by
  rw [QueryImpl.apply_compose]
  simp only [forceImpl, ho, Bool.false_eq_true, ↓reduceIte]
  exact simulateQ_spec_query impl _

theorem evalDistEq_of_eq {α : Type} {mx my : ProbComp α} (h : mx = my) : mx =ᵈ my :=
  h ▸ EvalDistEq.rfl

/-- **The deferred game for a forced SK.prf, against the oblivious deferred game.** On a
computation whose honest queries at points with a 20-byte key are forced to `prf`, each step of
the deferred game from a merged state is a step of the oblivious deferred game read through the
merge, until a query of a non-honest owner keyed by `prf` is logged. -/
theorem dominated_deferPrf (S prf : Node) :
    QueryImpl.DominatedUntilBad (deferPrfImpl S)
      (labImpl S deferOps ∘ₛ forceImpl key20Class prf) (mergeD prf) (fun _ => True)
      (fun st => SecretQueried key20Class prf st.1.2) := by
  refine QueryImpl.DominatedUntilBad.of_evalDistEq_or_bad fun t st _ _ => ?_
  rcases t with n | ⟨o, t⟩
  · left
    refine evalDistEq_of_eq ?_
    have hc : (labImpl S deferOps ∘ₛ forceImpl key20Class prf) (.inl n) =
        labImpl S deferOps (.inl n) := by
      rw [QueryImpl.apply_compose]
      exact simulateQ_spec_query _ _
    rw [hc, deferPrfImpl_run_of_not S rfl, labImpl_run_inl, labImpl_run_inl, Functor.map_map,
      Functor.map_map]
  · cases hs : key20Class.sec t with
    | none =>
      left
      refine evalDistEq_of_eq ?_
      rw [compose_force20_of_none _ prf o hs,
        deferPrfImpl_run_of_not S (by simp [divertedQ, prfDiverted, hs]), Functor.map_map]
      exact labImpl_defer_mergeD S st.2 o (by simp [hs]) st.1
    | some k =>
      cases t with
      | blake2bKey20 k' person i =>
        obtain rfl : k' = k := by simpa [key20Class] using hs
        cases ho : o.honest with
        | false =>
          rw [compose_force20_of_not_honest _ prf ho,
            deferPrfImpl_run_of_not S (by simp [divertedQ, prfDiverted, ho])]
          by_cases hk : k' = prf
          · right
            intro z hz
            rw [support_map, labImpl_run_inr, support_map] at hz
            obtain ⟨w, ⟨y, -, rfl⟩, rfl⟩ := hz
            exact ⟨.blake2bKey20 k' person i, by simp [qlogStep_of_not_honest ho],
              by rw [hs, hk]⟩
          · left
            refine evalDistEq_of_eq ?_
            rw [Functor.map_map]
            exact labImpl_defer_mergeD S st.2 o (by simpa [hs] using hk) st.1
        | true =>
          left
          refine evalDistEq_of_eq ?_
          rw [compose_force20_of_honest _ prf ho]
          have hnc : ∀ k'', ¬ IsCellPoint S (.blake2bKey20 k'' person i) := by
            rintro k'' ⟨A, X, h⟩
            cases h
          by_cases hp : o = .post
          · subst hp
            rw [deferPrfImpl_run_of_not S (by simp [divertedQ, prfDiverted]), Functor.map_map,
              labImpl_run_inr, labImpl_run_inr, labStep_post_of_not_cell S _ (hnc _),
              labStep_post_of_not_cell S _ (hnc _)]
            simp [mergeD, qlogStep_of_honest ho]
            rfl
          · rw [deferPrfImpl_run_of_diverted S (by simp [prfDiverted, hp, ho, hs]),
              labImpl_run_inr, labStep_of_not_cell S _ hp (hnc _), pubOp_run, Functor.map_map,
              Functor.map_map, PointMap.oracle_blake2bKey20, randomOracle.run_eq]
            have hm : (mergeD prf st).1.1 (.blake2bKey20 prf person i) =
                st.2 (.blake2bKey20 (Vector.replicate 20 0) person i) := by
              simp only [mergeD, mergeCache_apply, key20Class, ↓reduceIte]
              rfl
            rw [hm]
            simp only [StateT.run_mk, key20Class, qlogStep_of_honest ho]
            cases hr : st.2 (.blake2bKey20 (Vector.replicate 20 0) person i) with
            | some u => simp [PointMap.lazyStep, mergeD]
            | none =>
              simp only [PointMap.lazyStep, bind_pure_comp, Functor.map_map]
              refine congrArg (· <$> _) (funext fun u => ?_)
              have hw := mergeCache_write key20Class st.1.1.1 st.2
                (t := .blake2bKey20 prf person i) (s := prf) rfl u
              simp only [mergeD, Prod.mk.injEq, and_true, true_and]
              exact hw
      | _ => simp [key20Class] at hs

/-! ## The potential argument -/

/-- The run of the oblivious deferred game does not lose the credit of the deferred game. -/
theorem credit_deferPrf (S : Node) {α : Type} (oa : OracleComp ownedGameSpec α) (st : DState) :
    deferCredit S st.1 ≤ ∑' z, Pr{let u ← (simulateQ (deferPrfImpl S) oa).run st}[u = z] *
      deferCredit S z.2.1 := by
  classical
  refine expected_credit_of_increments (deferPrfImpl S) (fun st => DeferBad S st.1)
    (fun st => labCharged S st.1.1.2.1 st.1.2 * (1 / 2 ^ 160)) (fun t st z hz => ?_)
    (fun t st hst => ?_) oa st
  · cases hd : divertedQ t
    · rw [deferPrfImpl_run_of_not S hd, support_map] at hz
      obtain ⟨y, hy, rfl⟩ := hz
      exact labCharged_le_of_mem_support_defer S t st.1 hy
    · rcases t with n | ⟨o, x⟩
      · cases hd
      · rw [deferPrfImpl_run_of_diverted S hd, support_map] at hz
        obtain ⟨y, -, rfl⟩ := hz
        exact le_rfl
  · cases hd : divertedQ t
    · obtain ⟨w, hw, hfee⟩ := defer_credit_step S t st.1 hst
      refine ⟨w, ?_, fun z hz => ?_⟩
      · rw [deferPrfImpl_run_of_not S hd, prEvent_map]
        exact hw
      · rw [deferPrfImpl_run_of_not S hd, support_map] at hz
        obtain ⟨y, hy, rfl⟩ := hz
        exact hfee y hy
    · rcases t with n | ⟨o, x⟩
      · cases hd
      · refine ⟨0, le_of_eq (prEvent_eq_zero_of_forall_mem_support _ _ fun z hz => ?_),
          fun z hz => ?_⟩ <;>
        · rw [deferPrfImpl_run_of_diverted S hd, support_map] at hz
          obtain ⟨y, -, rfl⟩ := hz
          first
            | exact hst
            | exact (zero_add _).le

/-- A point with a 20-byte key. -/
def key20Pt (t : Point) : Bool := (key20Class.sec t).isSome

/-- **Each logged point is charged at most once**: at the draw of the label of the parent of its
address, as a guess of SK.seed, or as a guess of SK.prf. -/
theorem labCharged_add_root_add_key20_le (S : Node) (lab : LabCache) (ql : List Point) :
    labCharged S lab ql + ql.countP (guessRoot S) + ql.countP key20Pt ≤ ql.length := by
  have hcell : ∀ t, key20Pt t = true → cellOf S t = none := by
    intro t ht
    cases hc : cellOf S t with
    | none => rfl
    | some AX =>
      obtain ⟨A, X⟩ := AX
      rw [eq_of_cellOf hc] at ht
      simp [key20Pt, key20Class, Call.point] at ht
  have hpt : ∀ t, ¬ (chargedPt S lab t = true ∧ guessRoot S t = true) ∧
      ¬ (chargedPt S lab t = true ∧ key20Pt t = true) ∧
      ¬ (guessRoot S t = true ∧ key20Pt t = true) := by
    intro t
    refine ⟨?_, fun h => ?_, fun h => ?_⟩
    · unfold chargedPt guessRoot
      cases cellOf S t with
      | none => simp
      | some AX => cases hp : par AX.1 <;> simp [hp]
    · have := h.1
      simp [chargedPt, hcell t h.2] at this
    · have := h.1
      simp [guessRoot, hcell t h.2] at this
  unfold labCharged
  induction ql with
  | nil => simp
  | cons t ql ih =>
    obtain ⟨h₁, h₂, h₃⟩ := hpt t
    simp only [List.countP_cons, List.length_cons]
    cases h₄ : chargedPt S lab t <;> cases h₅ : guessRoot S t <;> cases h₆ : key20Pt t <;>
      simp_all <;> omega

/-- A guess of SK.prf in a log is a guess among its points with a 20-byte key. -/
theorem prEvent_secretQueried_key20_le {ms : ProbComp Node} {ε : ℝ≥0∞}
    (hε : ∀ v, Pr{let u ← ms}[u = v] ≤ ε) (ql : List Point) :
    Pr{let p ← ms}[SecretQueried key20Class p ql] ≤ ql.countP key20Pt * ε := by
  rw [List.countP_eq_length_filter]
  refine (prEvent_mono _ _ (fun p => SecretQueried key20Class p (ql.filter key20Pt))
    fun p hp => ?_).trans (prEvent_secretQueried_le key20Class hε _)
  obtain ⟨t, ht, hs⟩ := hp
  exact ⟨t, List.mem_filter.mpr ⟨ht, by simp [key20Pt, hs]⟩, hs⟩

open Classical in
/-- **Drawing SK.seed and SK.prf does not lose credit**, when every logged point is charged. -/
theorem credit_secret_prf (S : Node) {ms : ProbComp (Node × Node)}
    (hs : ∀ v, Pr{let x ← ms}[x.1 = v] ≤ 1 / 2 ^ 160)
    (hp : ∀ v, Pr{let x ← ms}[x.2 = v] ≤ 1 / 2 ^ 160) (main : hashSpec.QueryCache)
    (ql : List Point) (lab : LabCache) :
    fillCredit S main ql lab ≤ ∑' x, Pr{let u ← ms}[u = x] *
      (ql.length * (1 / 2 ^ 160) +
        if SecretBad S main ql lab x.1 ∨ SecretQueried key20Class x.2 ql then 0 else 1) := by
  set B : Node × Node → Prop := fun x =>
    SecretBad S main ql lab x.1 ∨ SecretQueried key20Class x.2 ql with hB
  have hsum : (∑' x, Pr{let u ← ms}[u = x] * ((ql.length : ℝ≥0∞) * (1 / 2 ^ 160) +
        if B x then 0 else 1)) = ql.length * (1 / 2 ^ 160) + Pr{let x ← ms}[¬ B x] := by
    have hc := tsum_prEvent_mul_of_const_on_support ms
      (f := fun _ => (ql.length : ℝ≥0∞) * (1 / 2 ^ 160)) (fun _ _ => rfl)
    calc _ = (∑' x, Pr{let u ← ms}[u = x] * ((ql.length : ℝ≥0∞) * (1 / 2 ^ 160))) +
          ∑' x, if ¬ B x then Pr{let u ← ms}[u = x] else 0 := by
          rw [← tsum_add]
          refine tsum_congr fun x => ?_
          by_cases h : B x
          · rw [ite_eq_left_of_eq_true _ _ (eq_true h),
              ite_eq_right_of_eq_false _ _ (eq_false (not_not.mpr h)), add_zero, add_zero]
          · rw [ite_eq_right_of_eq_false _ _ (eq_false h),
              ite_eq_left_of_eq_true _ _ (eq_true h), mul_add, mul_one]
      _ = _ := by rw [hc, prEvent_eq_tsum_ite]
  rw [hsum, fillCredit]
  have hle := labCharged_add_root_add_key20_le S lab ql
  by_cases hb : FillBad S main ql lab
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hb), add_zero]
    exact (mul_le_mul_left (Nat.cast_le.mpr (by omega)) _).trans le_self_add
  · obtain ⟨hlog, hnc⟩ := Classical.not_imp.mp hb
    have hs' : ∀ v, Pr{let u ← Prod.fst <$> ms}[u = v] ≤ 1 / 2 ^ 160 := fun v => by
      rw [prEvent_map]
      exact hs v
    have hp' : ∀ v, Pr{let u ← Prod.snd <$> ms}[u = v] ≤ 1 / 2 ^ 160 := fun v => by
      rw [prEvent_map]
      exact hp v
    have hroot : Pr{let x ← ms}[SecretBad S main ql lab x.1] ≤
        ql.countP (guessRoot S) * (1 / 2 ^ 160) := by
      have h := prEvent_payload_le S hs' ql (guessRoot S)
      rw [prEvent_map] at h
      refine (prEvent_mono _ _ _ fun x hx => ?_).trans h
      rcases labConflict_iff.mp (hx hlog) with h | ⟨A, hpA, hm⟩
      · exact (hnc h).elim
      · exact ⟨_, List.mem_filter.mpr ⟨hlog A x.1 hm, by simp [guessRoot, cellOf_fBytes, hpA]⟩,
          by simp [cellOf_fBytes]⟩
    have hprf : Pr{let x ← ms}[SecretQueried key20Class x.2 ql] ≤
        ql.countP key20Pt * (1 / 2 ^ 160) := by
      have h := prEvent_secretQueried_key20_le hp' ql
      rwa [prEvent_map] at h
    have hB' : Pr{let x ← ms}[B x] ≤
        (ql.countP (guessRoot S) + ql.countP key20Pt : ℕ) * (1 / 2 ^ 160) := by
      rw [Nat.cast_add, add_mul]
      exact (prEvent_or_le _ _ _).trans (add_le_add hroot hprf)
    have hone := prEvent_add_prEvent_not_eq_prEvent_true ms B
    rw [prEvent_true_eq_one] at hone
    rw [ite_eq_right_of_eq_false _ _ (eq_false hb)]
    calc _ = labCharged S lab ql * (1 / 2 ^ 160) +
          (Pr{let x ← ms}[B x] + Pr{let x ← ms}[¬ B x]) := by rw [hone]
      _ ≤ labCharged S lab ql * (1 / 2 ^ 160) +
          ((ql.countP (guessRoot S) + ql.countP key20Pt : ℕ) * (1 / 2 ^ 160) +
            Pr{let x ← ms}[¬ B x]) := add_le_add le_rfl (add_le_add hB' le_rfl)
      _ ≤ _ := by
          rw [← add_assoc, ← add_mul, ← Nat.cast_add]
          exact add_le_add (mul_le_mul_left (Nat.cast_le.mpr (by omega)) _) le_rfl

/-- The log after one step of the oblivious deferred game. -/
theorem log_deferPrf_step (S : Node) (t : ownedGameSpec.Domain) (st : DState) :
    ∀ z ∈ support ((deferPrfImpl S t).run st), z.2.1.2 =
      match t with
      | .inl _ => st.1.2
      | .inr (o, x) => qlogStep o x st.1.2 := by
  intro z hz
  cases hd : divertedQ t
  · rw [deferPrfImpl_run_of_not S hd, support_map] at hz
    obtain ⟨y, hy, rfl⟩ := hz
    have h := log_labImpl_step S deferOps t st.1 y hy
    rcases t with n | ⟨o, x⟩ <;> exact h
  · rcases t with n | ⟨o, x⟩
    · cases hd
    · rw [deferPrfImpl_run_of_diverted S hd, support_map] at hz
      obtain ⟨y, -, rfl⟩ := hz
      have ho : o.honest = true := by simp_all [divertedQ, prfDiverted]
      exact (qlogStep_of_honest ho x st.1.2).symm

/-- **Counting.** A run of the oblivious deferred game on a computation with at most `q` hash
queries of non-honest owners adds at most `q` points to the log. -/
theorem length_log_le_of_mem_support_deferPrf (S : Node) {α : Type}
    {oa : OracleComp ownedGameSpec α} {q : ℕ}
    (hq : IsQueryBoundP oa (IsOtherQuery Owner.honest) q) (st : DState) :
    ∀ z ∈ support ((simulateQ (deferPrfImpl S) oa).run st),
      z.2.1.2.length ≤ st.1.2.length + q := by
  refine IsQueryBoundP.cost_le_of_mem_support_run_simulateQ (fun st : DState => st.1.2.length)
    (fun t _ s z hz => ?_) (fun t ht s z hz => ?_) hq st
  · rw [log_deferPrf_step S t s z hz]
    rcases t with n | ⟨o, x⟩
    · exact Nat.le_succ _
    · simp only [qlogStep]
      split <;> simp
  · rw [log_deferPrf_step S t s z hz]
    rcases t with n | ⟨o, x⟩
    · exact le_rfl
    · have ho : o.honest = true := by simpa [IsOtherQuery] using ht
      simp [qlogStep, ho]

/-- The oblivious deferred game keeps a logged query keyed by `prf`. -/
theorem preservesInv_deferPrf_secretQueried (S prf : Node) :
    QueryImpl.PreservesInv (deferPrfImpl S) fun st => SecretQueried key20Class prf st.1.2 := by
  intro t st hst z hz
  refine hst.mono key20Class ?_
  rw [log_deferPrf_step S t st z hz]
  rcases t with n | ⟨o, x⟩
  · exact List.Subset.refl _
  · exact subset_qlogStep o x st.1.2

/-- **A conflict under SK.seed, or a guess of SK.prf, in the oblivious deferred game.** Run a
computation with at most `q` hash queries of non-honest owners in the oblivious deferred game,
from a main cache without calls of F under `S`, and fill the pending cells; draw SK.seed and
SK.prf, independently of the run, with point probabilities at most `2^-160` each. The filled
labels give a conflict under SK.seed, or the log holds a query keyed by SK.prf, with probability
at most `q / 2^160`. -/
theorem prEvent_deferPrf_le (S : Node) {ms : ProbComp (Node × Node)}
    (hs : ∀ v, Pr{let x ← ms}[x.1 = v] ≤ 1 / 2 ^ 160)
    (hp : ∀ v, Pr{let x ← ms}[x.2 = v] ≤ 1 / 2 ^ 160) {α : Type}
    {oa : OracleComp ownedGameSpec α} {q : ℕ}
    (hq : IsQueryBoundP oa (IsOtherQuery Owner.honest) q) {main₀ : hashSpec.QueryCache}
    (h₀ : ∀ A X, main₀ (.blake2s noPersonalization (fBytes S A X)) = none) :
    Pr{let x ← ms
       let z ← (simulateQ (deferPrfImpl S) oa).run (((main₀, ∅, []), []), ∅)
       let c ← fillLab z.2.1.1.2.2 z.2.1.1.2.1}[
        LabConflict S x.1 z.2.1.1.1 c ∨ SecretQueried key20Class x.2 z.2.1.2] ≤ q / 2 ^ 160 := by
  classical
  set D := (simulateQ (deferPrfImpl S) oa).run (((main₀, ∅, []), []), ∅) with hD
  let Y : ProbComp (hashSpec.QueryCache × List Point × LabCache) :=
    D >>= fun z => (fun c => (z.2.1.1.1, z.2.1.2, c)) <$> fillLab z.2.1.1.2.2 z.2.1.1.2.1
  let X : ProbComp ((hashSpec.QueryCache × List Point × LabCache) × (Node × Node)) :=
    Y >>= fun y => (fun x => (y, x)) <$> ms
  have h1 : Pr{let x ← ms
                let z ← D
                let c ← fillLab z.2.1.1.2.2 z.2.1.1.2.1}[
        LabConflict S x.1 z.2.1.1.1 c ∨ SecretQueried key20Class x.2 z.2.1.2] =
      Pr{let w ← X}[
        LabConflict S w.2.1 w.1.1 w.1.2.2 ∨ SecretQueried key20Class w.2.2 w.1.2.1] := by
    have hs := prEvent_bind_bind_swap ms Y fun x y =>
      pure (LabConflict S x.1 y.1 y.2.2 ∨ SecretQueried key20Class x.2 y.2.1)
    simp only [prEvent_norm, X, Y, bind_map_left, bind_assoc, map_bind] at hs ⊢
    exact hs
  rw [h1]
  have hinit : deferCredit S ((((main₀, ∅, []), []), ∅) : DState).1 = 1 := by
    have hnb : ¬ DeferBad S ((main₀, ∅, []), []) := Classical.not_imp.mpr
      ⟨fun A X hm => (hm (h₀ A X)).elim, fun ⟨A, X, _, hm⟩ => hm (h₀ A X)⟩
    simp [deferCredit, labCharged, hnb]
  have hcredit : (1 : ℝ≥0∞) ≤ ∑' w, Pr{let u ← X}[u = w] *
      (w.1.2.1.length * (1 / 2 ^ 160) +
        if SecretBad S w.1.1 w.1.2.1 w.1.2.2 w.2.1 ∨ SecretQueried key20Class w.2.2 w.1.2.1
        then 0 else 1) := by
    refine credit_bind (g := fun y => fillCredit S y.1 y.2.1 y.2.2) (credit_bind
      (g := fun z => deferCredit S z.2.1) (hinit ▸ credit_deferPrf S oa _) fun z => ?_)
      fun y => ?_
    · rw [tsum_prEvent_map_mul]
      exact credit_fill S z.2.1.1.1 z.2.1.2 z.2.1.1.2.2 z.2.1.1.2.1
    · rw [tsum_prEvent_map_mul]
      exact credit_secret_prf S hs hp y.1 y.2.1 y.2.2
  refine (prEvent_mono _ _ _ fun w hw => ?_).trans ((prEvent_le_expected_of_credit X
    (fun w => SecretBad S w.1.1 w.1.2.1 w.1.2.2 w.2.1 ∨ SecretQueried key20Class w.2.2 w.1.2.1)
    (fun w => w.1.2.1.length * (1 / 2 ^ 160)) hcredit).trans
    (tsum_prEvent_mul_le_of_forall_mem_support _ fun w hw => ?_))
  · exact hw.imp (fun h _ => h) id
  · simp only [X, Y, mem_support_bind_iff, support_map, Set.mem_image] at hw
    obtain ⟨y, ⟨z, hz, c, -, rfl⟩, x, -, rfl⟩ := hw
    have hlen := length_log_le_of_mem_support_deferPrf S hq _ z hz
    rw [List.length_nil, zero_add] at hlen
    rw [← mul_one_div (q : ℝ≥0∞)]
    exact mul_le_mul_left (Nat.cast_le.mpr hlen) _

end BonsaiProof.ROM
