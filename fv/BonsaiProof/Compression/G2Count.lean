import BonsaiProof.Compression.G3Count
import BonsaiProof.Compression.HopPrfBound

/-!
# The class counts of G2 against the recorded compression queries of `game3`

The classes of the hops for SK.seed and SK.prf are counted in G2 (`game2P`), the classes of the
terms that T6-B bounds by an event of `game3` in the recorded second stage of `game3` (`g3O`).
This file links the two: with a lazily sampled compression function, the run of G2 with its log
is equal in distribution to the run of `game3` with the tables sampled up front, so a class
count of G2 is at most the count of the class among the recorded compression queries of `game3`.

- `x3Spec`, `body3F`: the game from the public seed with the secrets and the values keyed by
  SK.prf as queries.
- `impl2M`, `impl3M`: the two handlers of these queries, lazily sampled and from tables.
- `lazy_eagerO`: lazy sampling is sampling up front, under the lazily sampled compression
  function with its log.
- `g3P`, `runO_game2P_evalDistEq`: `game3` with a compression oracle, and G2 against it.
- `classCount_game2P_le`: **the class counts of G2 are at most the recorded counts of `game3`.**
-/

open OracleSpec OracleComp ENNReal

namespace BonsaiProof.Compression

open BonsaiSpec BonsaiSpec.Scheme BonsaiSpec.Security BonsaiSpec.Security.Notions
  BonsaiProof.Scheme BonsaiProof.StandardModel BonsaiProof.ROM

/-! ## The program -/

/-- The oracles of the proof, the secrets by address and the values keyed by SK.prf. -/
abbrev x3Spec := (xSpec + (Address →ₒ Node)) + prfSpec

/-- A computation over the oracles of the proof with the two further oracles. -/
def lift3 {α : Type} (x : OracleComp xSpec α) : OracleComp x3Spec α :=
  liftM (liftM x : OracleComp (xSpec + (Address →ₒ Node)) α)

/-- A hash family of the proof with the two further oracles. -/
def hashes3F (Hx : Hashes (OracleComp xSpec)) : Hashes (OracleComp x3Spec) :=
  ⟨fun p => lift3 (Hx.query p)⟩

/-- The secret at an address, as a query. -/
def secQ3 (A : Address) : OracleComp x3Spec Node := liftM (x3Spec.query (.inl (.inr A)))

/-- The value keyed by SK.prf at a role and an input, as a query. -/
def prfQ3 (input : PrfInput) : OracleComp x3Spec (Vector UInt8 64) :=
  liftM (x3Spec.query (.inr input))

/-- **The game from the public seed, with the secrets and the values keyed by SK.prf as
queries.** -/
def body3F (mode : Mode) (A : Security.Compression.Adversary) (S : Node) :
    OracleComp x3Spec Run :=
  seedsRunC ⟨fun t => lift3 (unifX t)⟩ ⟨fun x => lift3 (compX x)⟩ (hashes3F hashesC)
    (routedM (hashes3F hashesX) S secQ3 fun _ input => prfQ3 input) A (seeds0 mode S)

/-- The queries of the program in G2: lazily sampled secrets and values. -/
def impl2M (S : Node) : QueryImpl x3Spec M2 :=
  (((QueryImpl.id' xSpec).liftTarget (StateT prfSpec.QueryCache (OracleComp xSpec))).liftTarget
      M2 + (⟨fun A => lazy2 (S, A)⟩ : QueryImpl (Address →ₒ Node) M2)) +
    (⟨fun input => liftM (lazyPrf input)⟩ : QueryImpl prfSpec M2)

/-- The queries of the program in `game3`: the tables, and lazily sampled randomizer
candidates. -/
noncomputable def impl3M (S : Node) (sec : Address → Node) (sib : Address → Vector UInt8 64) :
    QueryImpl x3Spec (StateT prfSpec.QueryCache (OracleComp xSpec)) :=
  ((QueryImpl.id' xSpec).liftTarget (StateT prfSpec.QueryCache (OracleComp xSpec)) +
      (⟨fun A => pure (sec A)⟩ :
        QueryImpl (Address →ₒ Node) (StateT prfSpec.QueryCache (OracleComp xSpec)))) +
    (⟨k20With S sib fun t => lazyPrf t⟩ :
      QueryImpl prfSpec (StateT prfSpec.QueryCache (OracleComp xSpec)))

theorem simulateQ_impl2M_lift3 (S : Node) {α : Type} (x : OracleComp xSpec α) :
    simulateQ (impl2M S) (lift3 x) = lift2 x := by
  rw [impl2M, lift3, QueryImpl.simulateQ_add_liftM_left, QueryImpl.simulateQ_add_liftM_left,
    simulateQ_liftTarget, simulateQ_liftTarget, simulateQ_id']
  rfl

theorem simulateQ_impl3M_lift3 (S : Node) (sec : Address → Node)
    (sib : Address → Vector UInt8 64) {α : Type} (x : OracleComp xSpec α) :
    simulateQ (impl3M S sec sib) (lift3 x) =
      (liftM x : StateT prfSpec.QueryCache (OracleComp xSpec) α) := by
  rw [impl3M, lift3, QueryImpl.simulateQ_add_liftM_left, QueryImpl.simulateQ_add_liftM_left,
    simulateQ_liftTarget, simulateQ_id']

/-- **In G2 the program is the game of `game2P`.** -/
theorem simulateQ_impl2M_body3F (mode : Mode) (A : Security.Compression.Adversary) (S : Node) :
    Run.win <$> simulateQ (impl2M S) (body3F mode A S) = body2 mode A S := by
  have e := map_seedsRunC (simulateQ' (impl2M S)) ⟨fun t => lift3 (unifX t)⟩
    ⟨fun x => lift3 (compX x)⟩ (hashes3F hashesC)
    (routedM (hashes3F hashesX) S secQ3 fun _ input => prfQ3 input) A (seeds0 mode S)
  have hH : ∀ Hx : Hashes (OracleComp xSpec),
      (hashes3F Hx).map (simulateQ' (impl2M S)) = hashes2X Hx := fun Hx => by
    simp only [Hashes.map, hashes3F, hashes2X]
    exact congrArg Hashes.mk (funext fun p => simulateQ_impl2M_lift3 S _)
  rw [routedM_map, hH, hH] at e
  have h1 : ∀ A', simulateQ (impl2M S) (secQ3 A') = lazy2 (S, A') := fun A' => by
    rw [secQ3, simulateQ_spec_query]
    rfl
  have h2 : ∀ input, simulateQ (impl2M S) (prfQ3 input) = (liftM (lazyPrf input) : M2 _) :=
    fun input => by
      rw [prfQ3, simulateQ_spec_query]
      rfl
  simp only [simulateQ_impl2M_lift3, h1, h2] at e
  rw [body2, body3F, e]
  rfl

/-- The game of `game3` from the public seed and the tables, with a compression oracle. -/
noncomputable def body3 (mode : Mode) (A : Security.Compression.Adversary) (S : Node)
    (sec : Address → Node) (sib : Address → Vector UInt8 64) :
    StateT prfSpec.QueryCache (OracleComp xSpec) Run :=
  seedsRunC ⟨fun t => liftM (unifX t)⟩ ⟨fun x => liftM (compX x)⟩
    (hashesC.map (MonadHom.ofLift (OracleComp xSpec)
      (StateT prfSpec.QueryCache (OracleComp xSpec))))
    (hashes3X S sec sib) A (seeds0 mode S)

/-- **In `game3` the program is the game with the tables.** -/
theorem simulateQ_impl3M_body3F (mode : Mode) (A : Security.Compression.Adversary) (S : Node)
    (sec : Address → Node) (sib : Address → Vector UInt8 64) :
    simulateQ (impl3M S sec sib) (body3F mode A S) = body3 mode A S sec sib := by
  have e := map_seedsRunC (simulateQ' (impl3M S sec sib)) ⟨fun t => lift3 (unifX t)⟩
    ⟨fun x => lift3 (compX x)⟩ (hashes3F hashesC)
    (routedM (hashes3F hashesX) S secQ3 fun _ input => prfQ3 input) A (seeds0 mode S)
  have hH : ∀ Hx : Hashes (OracleComp xSpec),
      (hashes3F Hx).map (simulateQ' (impl3M S sec sib)) =
        Hx.map (MonadHom.ofLift (OracleComp xSpec)
          (StateT prfSpec.QueryCache (OracleComp xSpec))) := fun Hx => by
    simp only [Hashes.map, hashes3F]
    exact congrArg Hashes.mk (funext fun p => simulateQ_impl3M_lift3 S sec sib _)
  have h1 : ∀ A', simulateQ (impl3M S sec sib) (secQ3 A') =
      (pure (sec A') : StateT prfSpec.QueryCache (OracleComp xSpec) Node) := fun A' => by
    rw [secQ3, simulateQ_spec_query]
    rfl
  have h2 : ∀ input, simulateQ (impl3M S sec sib) (prfQ3 input) =
      k20With S sib (fun t => lazyPrf t) input := fun input => by
    rw [prfQ3, simulateQ_spec_query]
    rfl
  rw [routedM_map, hH, hH] at e
  simp only [simulateQ_impl3M_lift3, h1, h2] at e
  rw [body3, body3F, e]
  rfl

/-! ## Lazy sampling and tables sampled up front -/

theorem run2M_bind (S : Node) {α : Type} (t : x3Spec.Domain)
    (k : x3Spec.Range t → OracleComp x3Spec α) (c1 : secSpec.QueryCache)
    (c2 : prfSpec.QueryCache) :
    ((simulateQ (impl2M S) (liftM (x3Spec.query t) >>= k)).run' c1).run' c2 =
      ((impl2M S t).run c1).run c2 >>= fun p =>
        ((simulateQ (impl2M S) (k p.1.1)).run' p.1.2).run' p.2 := by
  simp only [simulateQ_bind, simulateQ_spec_query, StateT.run'_eq, StateT.run_bind,
    StateT.run_map, map_bind]

theorem run3M_bind (S : Node) (sec : Address → Node) (sib : Address → Vector UInt8 64)
    {α : Type} (t : x3Spec.Domain) (k : x3Spec.Range t → OracleComp x3Spec α)
    (c3 : prfSpec.QueryCache) :
    (simulateQ (impl3M S sec sib) (liftM (x3Spec.query t) >>= k)).run' c3 =
      (impl3M S sec sib t).run c3 >>= fun p => (simulateQ (impl3M S sec sib) (k p.1)).run' p.2 := by
  simp only [simulateQ_bind, simulateQ_spec_query, StateT.run'_eq, StateT.run_bind, map_bind]

theorem run2M_x (S : Node) (t : xSpec.Domain) (c1 : secSpec.QueryCache)
    (c2 : prfSpec.QueryCache) :
    ((impl2M S (.inl (.inl t))).run c1).run c2 =
      (fun u => ((u, c1), c2)) <$> (liftM (xSpec.query t) : OracleComp xSpec _) := by
  simp [impl2M]

theorem run3M_x (S : Node) (sec : Address → Node) (sib : Address → Vector UInt8 64)
    (t : xSpec.Domain) (c3 : prfSpec.QueryCache) :
    (impl3M S sec sib (.inl (.inl t))).run c3 =
      (fun u => (u, c3)) <$> (liftM (xSpec.query t) : OracleComp xSpec _) := by
  simp [impl3M]

theorem run2M_sec_some (S : Node) (A : Address) (c1 : secSpec.QueryCache)
    (c2 : prfSpec.QueryCache) {u : Node} (hc : c1 (S, A) = some u) :
    ((impl2M S (.inl (.inr A))).run c1).run c2 = pure ((u, c1), c2) := by
  simp [impl2M, lazy2, hc]

theorem run2M_sec_none (S : Node) (A : Address) (c1 : secSpec.QueryCache)
    (c2 : prfSpec.QueryCache) (hc : c1 (S, A) = none) :
    ((impl2M S (.inl (.inr A))).run c1).run c2 =
      (fun u => ((u, c1.cacheQuery (S, A) u), c2)) <$>
        (liftM ($ᵗ Node : ProbComp Node) : OracleComp xSpec Node) := by
  simp [impl2M, lazy2, hc]
  rw [run_liftM_prob]
  simp

theorem run3M_sec (S : Node) (sec : Address → Node) (sib : Address → Vector UInt8 64)
    (A : Address) (c3 : prfSpec.QueryCache) :
    (impl3M S sec sib (.inl (.inr A))).run c3 = pure (sec A, c3) := by
  simp [impl3M]

theorem run2M_prf_some (S : Node) (x : PrfInput) (c1 : secSpec.QueryCache)
    (c2 : prfSpec.QueryCache) {u : Vector UInt8 64} (hc : c2 x = some u) :
    ((impl2M S (.inr x)).run c1).run c2 = pure ((u, c1), c2) := by
  change ((StateT.lift (lazyPrf x) : M2 _).run c1).run c2 = _
  simp [StateT.run_lift, lazyPrf, hc]

theorem run2M_prf_none (S : Node) (x : PrfInput) (c1 : secSpec.QueryCache)
    (c2 : prfSpec.QueryCache) (hc : c2 x = none) :
    ((impl2M S (.inr x)).run c1).run c2 =
      (fun u => ((u, c1), c2.cacheQuery x u)) <$>
        (liftM ($ᵗ Vector UInt8 64 : ProbComp _) : OracleComp xSpec _) := by
  change ((StateT.lift (lazyPrf x) : M2 _).run c1).run c2 = _
  simp [StateT.run_lift, lazyPrf, hc]

theorem run3M_prf_sib (S : Node) (sec : Address → Node) (sib : Address → Vector UInt8 64)
    {x : PrfInput} {A : Address} (hx : sibCall S x = some A) (c3 : prfSpec.QueryCache) :
    (impl3M S sec sib (.inr x)).run c3 = pure (sib A, c3) := by
  simp [impl3M, k20With, hx]

theorem run3M_prf_some (S : Node) (sec : Address → Node) (sib : Address → Vector UInt8 64)
    {x : PrfInput} (hx : sibCall S x = none) (c3 : prfSpec.QueryCache) {u : Vector UInt8 64}
    (hc : c3 x = some u) :
    (impl3M S sec sib (.inr x)).run c3 = pure (u, c3) := by
  simp [impl3M, k20With, hx, lazyPrf, hc]

theorem run3M_prf_none (S : Node) (sec : Address → Node) (sib : Address → Vector UInt8 64)
    {x : PrfInput} (hx : sibCall S x = none) (c3 : prfSpec.QueryCache) (hc : c3 x = none) :
    (impl3M S sec sib (.inr x)).run c3 =
      (fun u => (u, c3.cacheQuery x u)) <$>
        (liftM ($ᵗ Vector UInt8 64 : ProbComp _) : OracleComp xSpec _) := by
  simp [impl3M, k20With, hx, lazyPrf, hc]

/-- A sampled value in front of a program, in the run with the log. -/
theorem runO_liftM_bind {α β : Type} (p : ProbComp β) (K : β → OracleComp xSpec α)
    (s : OCache) : runO (liftM p >>= K) s = p >>= fun u => runO (K u) s := by
  rw [runO_bind, runO_liftM, bind_map_left]

theorem runO_map_bind {α β γ : Type} (f : β → γ) (x : OracleComp xSpec β)
    (K : γ → OracleComp xSpec α) (s : OCache) :
    runO (f <$> x >>= K) s = runO x s >>= fun z => runO (K (f z.1)) z.2 := by
  rw [bind_map_left, runO_bind]

/-- **Lazy sampling is sampling up front, with a lazily sampled compression function.** The
statement of `lazy_eager` of `BonsaiProof/StandardModel/PresampledGame.lean` for a program with
the oracles of the proof, on the output and the state of the compression function with its
log. -/
theorem lazy_eagerO (S : Node) {α : Type} (oa : OracleComp x3Spec α) (c1 : secSpec.QueryCache)
    (c2 c3 : prfSpec.QueryCache) (h : ∀ x, sibCall S x = none → c3 x = c2 x) (s : OCache) :
    runO (((simulateQ (impl2M S) oa).run' c1).run' c2) s =ᵈ
      (do
        let sec ← $ᵗ (Address → Node)
        let sib ← $ᵗ (Address → Vector UInt8 64)
        runO ((simulateQ (impl3M S (fill1 S c1 sec) (fill2 S c2 sib)) oa).run' c3) s) := by
  induction oa using OracleComp.inductionOn generalizing c1 c2 c3 s with
  | pure a =>
    simp only [simulateQ_pure, StateT.run'_eq, StateT.run_pure, map_pure]
    exact ((EvalDistEq.bind_right _ fun _ => OracleComp.EvalDistEq.bind_const _ _).trans
      (OracleComp.EvalDistEq.bind_const _ _)).symm
  | query_bind t k ih =>
    rw [run2M_bind]
    simp only [run3M_bind]
    rcases t with (t | A) | x
    · rw [run2M_x, runO_map_bind]
      simp only [run3M_x, runO_map_bind]
      have step : ∀ z : xSpec.Range t × OCache,
          runO (((simulateQ (impl2M S) (k z.1)).run' c1).run' c2) z.2 =ᵈ (do
            let sec ← $ᵗ (Address → Node)
            let sib ← $ᵗ (Address → Vector UInt8 64)
            runO ((simulateQ (impl3M S (fill1 S c1 sec) (fill2 S c2 sib)) (k z.1)).run' c3)
              z.2) := fun z => ih z.1 c1 c2 c3 h z.2
      refine (EvalDistEq.bind_right (runO (liftM (xSpec.query t)) s) step).trans ?_
      refine (OracleComp.EvalDistEq.bind_bind_swap _ _ _).trans
        (EvalDistEq.bind_right _ fun _ => OracleComp.EvalDistEq.bind_bind_swap _ _ _)
    · simp only [run3M_sec, pure_bind]
      cases hc : c1 (S, A) with
      | some u =>
        rw [run2M_sec_some _ _ _ _ hc, pure_bind]
        have hf : ∀ sec, fill1 S c1 sec A = u := fun sec => by simp [fill1, hc]
        simp only [hf]
        exact ih u c1 c2 c3 h s
      | none =>
        rw [run2M_sec_none _ _ _ _ hc, bind_map_left, runO_liftM_bind]
        refine (EvalDistEq.bind_right _ fun u => ih u _ c2 c3 h s).trans ?_
        simp only [fill1_cacheQuery S hc]
        have hf : ∀ u sec, fill1 S c1 (Function.update sec A u) A = u := fun u sec => by
          simp [fill1, hc]
        refine EvalDistEq.trans ?_ (update_evalDistEq A fun sec => do
          let sib ← $ᵗ (Address → Vector UInt8 64)
          runO ((simulateQ (impl3M S (fill1 S c1 sec) (fill2 S c2 sib))
            (k (fill1 S c1 sec A))).run' c3) s)
        simp only [hf]
        exact EvalDistEq.rfl
    · rcases Option.eq_none_or_eq_some (sibCall S x) with hx | ⟨A, hx⟩
      · have h3 := h x hx
        rcases Option.eq_none_or_eq_some (c2 x) with hc | ⟨u, hc⟩
        · rw [run2M_prf_none _ _ _ _ hc, bind_map_left, runO_liftM_bind]
          simp only [run3M_prf_none _ _ _ hx _ (h3.trans hc), bind_map_left, runO_liftM_bind]
          have h' : ∀ u, ∀ y, sibCall S y = none →
              (c3.cacheQuery x u) y = (c2.cacheQuery x u) y := by
            intro u y hy
            by_cases hne : y = x
            · subst hne
              simp only [QueryCache.cacheQuery_self]
            · rw [QueryCache.cacheQuery_of_ne _ _ hne, QueryCache.cacheQuery_of_ne _ _ hne]
              exact h y hy
          refine (EvalDistEq.bind_right _ fun u => ih u c1 _ _ (h' u) s).trans ?_
          simp only [fill2_cacheQuery_of_none S c2 hx]
          refine (OracleComp.EvalDistEq.bind_bind_swap _ _ _).trans
            (EvalDistEq.bind_right _ fun _ => OracleComp.EvalDistEq.bind_bind_swap _ _ _)
        · rw [run2M_prf_some _ _ _ _ hc, pure_bind]
          simp only [run3M_prf_some _ _ _ hx _ (h3.trans hc), pure_bind]
          exact ih u c1 c2 c3 h s
      · have hxA := eq_of_sibCall hx
        simp only [run3M_prf_sib _ _ _ hx, pure_bind]
        rcases Option.eq_none_or_eq_some (c2 x) with hc | ⟨u, hc⟩
        · rw [run2M_prf_none _ _ _ _ hc, bind_map_left, runO_liftM_bind]
          have h' : ∀ u, ∀ y, sibCall S y = none → c3 y = (c2.cacheQuery x u) y := by
            intro u y hy
            have hne : y ≠ x := fun e => by rw [e, hx] at hy; cases hy
            rw [QueryCache.cacheQuery_of_ne _ _ hne]
            exact h y hy
          refine (EvalDistEq.bind_right _ fun u => ih u c1 _ c3 (h' u) s).trans ?_
          have hc' : c2 (sibInput S A) = none := hxA ▸ hc
          have hu : ∀ (u : Vector UInt8 64) sib,
              fill2 S (c2.cacheQuery x u) sib = fill2 S c2 (Function.update sib A u) := by
            intro u sib
            have e := fill2_cacheQuery S hc' u sib
            rwa [← hxA] at e
          have hf : ∀ (u : Vector UInt8 64) sib, fill2 S c2 (Function.update sib A u) A = u :=
            fun u sib => by simp [fill2, hc']
          simp only [hu]
          refine (OracleComp.EvalDistEq.bind_bind_swap _ _ _).trans
            (EvalDistEq.bind_right _ fun sec => ?_)
          refine EvalDistEq.trans ?_ (update_evalDistEq A fun sib =>
            runO ((simulateQ (impl3M S (fill1 S c1 sec) (fill2 S c2 sib))
              (k (fill2 S c2 sib A))).run' c3) s)
          simp only [hf]
          exact EvalDistEq.rfl
        · rw [run2M_prf_some _ _ _ _ hc, pure_bind]
          have hf : ∀ sib, fill2 S c2 sib A = u := fun sib => by
            rw [fill2, ← hxA, hc]
            rfl
          simp only [hf]
          exact ih u c1 c2 c3 h s

/-! ## G2 against `game3` -/

section Link

variable (mode : Mode) (A : Security.Compression.Adversary)

/-- **`game3` with a compression oracle**, after an honest hash under the public seed. -/
noncomputable def g3P : OracleComp xSpec Bool := do
  let S ← liftM ($ᵗ Node : ProbComp Node)
  let _ ← probe S
  let sec ← liftM ($ᵗ (Address → Node) : ProbComp (Address → Node))
  let sib ← liftM ($ᵗ (Address → Vector UInt8 64) : ProbComp (Address → Vector UInt8 64))
  Run.win <$> (body3 mode A S sec sib).run' ∅

/-- **With a lazily sampled compression function, the run of G2 with the log is the run of
`game3` with the log.** -/
theorem runO_game2P_evalDistEq :
    runO (game2P mode A) OwnedCache.empty =ᵈ runO (g3P mode A) OwnedCache.empty := by
  unfold game2P g3P
  simp only [idealPX_prfBody, runO_bind, runO_liftM, bind_map_left]
  refine EvalDistEq.bind_right _ fun S => EvalDistEq.bind_right _ fun z => ?_
  have e := lazy_eagerO S (Run.win <$> body3F mode A S) ∅ ∅ ∅ (fun _ _ => rfl) z.2
  have h1 : ∀ sec, fill1 S ∅ sec = sec := fun sec => by funext A; simp [fill1]
  have h2 : ∀ sib, fill2 S ∅ sib = sib := fun sib => by funext A; simp [fill2]
  simp only [h1, h2, simulateQ_map, simulateQ_impl2M_body3F, simulateQ_impl3M_body3F] at e
  refine e.trans (EvalDistEq.bind_right _ fun sec => EvalDistEq.bind_right _ fun sib => ?_)
  rw [StateT.run'_eq, StateT.run'_eq, StateT.run_map, Functor.map_map, Functor.map_map]

/-- A class count of G2 is the class count of `game3`. -/
theorem classCount_game2P_eq (cls : Security.Compression.Query → Bool) :
    classCount cls (game2P mode A) = classCount cls (g3P mode A) :=
  tsum_congr fun z => congrArg (· * _)
    ((runO_game2P_evalDistEq mode A).prEvent_eq fun u => u = z)

/-- Two routed hash families in a monad whose primitives of 20-byte keys agree at the inputs of
the derived siblings under `S` simulate each other on the trees of a key with public seed
`S`. -/
theorem treeSim_routedM {m : Type → Type} [Monad m] (Hm : Hashes m) (S : Node)
    (sec : Address → m Node) (f g : Node → PrfInput → m (Vector UInt8 64))
    (hfg : ∀ key A, g key (sibInput S A) = f key (sibInput S A)) (k : Seeds) (hS : k.S = S) :
    TreeSim (routedM Hm S sec f) (routedM Hm S sec g) k k where
  roleG _ _ _ := rfl
  roleH _ _ _ := rfl
  roleT _ _ := rfl
  roleI _ _ _ := rfl
  roleD _ _ := rfl
  mode := rfl
  S := rfl
  chainStep _ _ _ _ := rfl
  otsSecret _ _ := rfl
  sibling A := by
    subst hS
    exact congrArg (first20 <$> ·) (hfg k.skPrf A)

/-- The root of the top tree in `game3` with a compression oracle is the root of the top tree
of the deterministic signer. -/
theorem xmssRoot_hashes3X (S : Node) (sec : Address → Node) (sib : Address → Vector UInt8 64) :
    xmssRoot (hashes3X S sec sib) (seeds0 mode S) 2 0 =
      (liftM (root3X mode S sec sib) : StateT prfSpec.QueryCache (OracleComp xSpec) Node) := by
  have hm : (hkX S sec sib).map (MonadHom.ofLift (OracleComp xSpec)
      (StateT prfSpec.QueryCache (OracleComp xSpec))) =
      routedM (hashesX.map (MonadHom.ofLift (OracleComp xSpec)
        (StateT prfSpec.QueryCache (OracleComp xSpec)))) S (fun A => pure (sec A))
        fun key => k20With S sib fun input => liftM (key20M hashesX key input) := by
    rw [hkX, routedM_map]
    refine congrArg₂ (routedM _ S) (funext fun A => by simp)
      (funext fun key => funext fun input => ?_)
    unfold k20With
    cases sibCall S input <;> simp
  have h := treeSim_routedM (hashesX.map (MonadHom.ofLift (OracleComp xSpec)
      (StateT prfSpec.QueryCache (OracleComp xSpec)))) S (fun A => pure (sec A))
    (fun key => k20With S sib fun input => liftM (key20M hashesX key input))
    (fun _ => k20With S sib fun t => lazyPrf t)
    (fun _ A => by simp [k20With, sibCall_sibInput]) (seeds0 mode S) rfl
  rw [hashes3X, h.xmssRoot_eq, ← hm, ← map_xmssRoot]
  rfl

/-- The win bit of the data of a second stage. -/
def winOf (y : Stage2Out) : Bool := y.2.2.1 && !y.2.1.1.2.wasQueried y.2.1.1.1.1

/-- **The win bit of `game3` from the tables is the win bit of its second stage.** -/
theorem body3_eq_g3Stage (S : Node) (sec : Address → Node) (sib : Address → Vector UInt8 64) :
    Run.win <$> (body3 mode A S sec sib).run' ∅ = winOf <$> g3Stage mode A sec sib S := by
  unfold body3 seedsRunC g3Stage stage2
  rw [xmssRoot_hashes3X]
  simp only [StateT.run'_eq, StateT.run_bind, StateT.run_liftM, map_bind,
    bind_pure_comp, Functor.map_map]
  rw [bind_map_left]
  refine bind_congr fun root => bind_congr fun z => ?_
  have hv : verifyMsg (hashesC.map (MonadHom.ofLift (OracleComp xSpec)
      (StateT prfSpec.QueryCache (OracleComp xSpec))))
      (keyOf (seeds0 mode S) root).publicKey.encode z.1.1.1 z.1.1.2 =
      (liftM (verifyMsg hashesC (keyOf (seeds0 mode S) root).publicKey.encode z.1.1.1 z.1.1.2) :
        StateT prfSpec.QueryCache (OracleComp xSpec) Bool) :=
    (map_verifyMsg _ hashesC _ _ _).symm
  have hl := Natural.fst_run_logging
    (g := fun _ _ H => verifyMsg H (keyOf (seeds0 mode S) root).publicKey.encode z.1.1.1 z.1.1.2)
    ⟨fun F H => map_verifyMsg F H _ _ _⟩ hashesC #[]
  rw [hv, ← hl]
  simp only [StateT.run_map, StateT.run_liftM, Functor.map_map, bind_pure_comp]
  rfl

/-- `game3` with a compression oracle is the win bit of `game3` with its recorded second
stage. -/
theorem g3P_eq_map : g3P mode A = (fun o : Stage2Out × RecL => winOf o.1) <$> g3O mode A := by
  unfold g3P g3O
  simp only [map_bind]
  refine bind_congr fun S => bind_congr fun _ => bind_congr fun sec => bind_congr fun sib => ?_
  rw [body3_eq_g3Stage]
  conv_lhs => rw [← fst_recd (g3Stage mode A sec sib S)]
  rw [Functor.map_map]

/-- The logged compression queries of the program in a run of `game3` with its recorded second
stage are at most the recorded ones. -/
theorem clsCount_g3O_le (cls : Security.Compression.Query → Bool) {z : (Stage2Out × RecL) × OCache}
    (hz : z ∈ support (runO (g3O mode A) OwnedCache.empty)) :
    clsCount cls z.2 ≤ z.1.2.countP cls := by
  unfold g3O at hz
  simp only [runO_bind, runO_liftM, bind_map_left, mem_support_bind_iff] at hz
  obtain ⟨S, -, y₁, hy₁, sec, -, sib, -, hz⟩ := hz
  have h1 : clsCount cls y₁.2 = 0 :=
    Nat.le_zero.1 (clsCount_le_of_noDir cls (noDir_honQ _) hy₁)
  have h2 := count_le_of_mem_support_runO_rec cls _ [] y₁.2 hz
  simpa [h1] using h2

/-- **The class counts of G2 are at most the recorded counts of `game3`.** -/
theorem classCount_game2P_le (cls : Security.Compression.Query → Bool) :
    classCount cls (game2P mode A) ≤
      g3CountW mode A (fun x => if cls x = true then 1 else 0) := by
  rw [classCount_game2P_eq, g3CountW, out3, run'_implR_eq, tsum_prEvent_map_mul, classCount,
    g3P_eq_map]
  have e := tsum_prEvent_mul_congr_of_evalDistEq
    (mx := runO ((fun o : Stage2Out × RecL => winOf o.1) <$> g3O mode A) OwnedCache.empty)
    (my := runO (g3O mode A) OwnedCache.empty) (f := Prod.snd) (g := Prod.snd)
    (by rw [runO_map, Functor.map_map])
    (fun s : OCache => (freshClassCount hon cls OwnedCache.empty s : ℝ≥0∞))
  rw [e]
  refine tsum_prEvent_mul_le_tsum_of_support _ fun z hz => ?_
  rw [freshClassCount_pF, wtSum_ind]
  exact Nat.cast_le.2 (clsCount_g3O_le mode A cls hz)

end Link

end BonsaiProof.Compression
