import BonsaiProof.Compression.TwinGames

/-!
# G1 and G2 with a compression oracle

The games G1 and G2 of T6-B at the hash family of a table as programs with a compression oracle,
and the hops for SK.seed and SK.prf as statements about two such programs with a lazily sampled
compression function.

- `routedM`, `key20M`: `routed` and `key20` of `BonsaiProof/StandardModel/KeyHops.lean` for a
  hash family in the monad.
- `evalS g`: the handler `evalAt g` under a state.
- `game1X`, `simulateQ_evalAt_game1X`, `avg_game1`: G1.
- `game2X`, `simulateQ_evalAt_game2X`, `avg_game2`: G2.
- `hop_seed_of_lazy`, `hop_prf_of_lazy`: the hops `Hops.seed` and `Hops.prf` follow from
  inequalities between `game0X`, `game1X` and `game2X` with a lazily sampled compression
  function.
-/

open OracleSpec OracleComp ENNReal

namespace BonsaiProof.Compression

open BonsaiSpec BonsaiSpec.Scheme BonsaiSpec.Security BonsaiSpec.Security.Notions
  BonsaiProof.Scheme BonsaiProof.StandardModel

/-! ## The routed hash family in a monad -/

section Routed

variable {m n : Type → Type} [Monad m] [Monad n]

/-- `routed` for a hash family in the monad: F under `S` at an address of type 5 or 6 is
answered by `sec`, the primitive of 20-byte keys under the personalization of a role of SK.prf
by `k20`, and every other point by `Hm`. -/
def routedM (Hm : Hashes m) (S : Node) (sec : Address → m Node)
    (k20 : Node → PrfInput → m (Vector UInt8 64)) : Hashes m where
  query
    | .blake2s person input =>
      match secretCall S (.blake2s person input) with
      | some (A, _) => sec A
      | none => Hm.query (.blake2s person input)
    | .blake2b person input => Hm.query (.blake2b person input)
    | .blake2bKey40 key person input => Hm.query (.blake2bKey40 key person input)
    | .blake2bKey20 key person input =>
      match roleOf person with
      | some role => k20 key (role, input)
      | none => Hm.query (.blake2bKey20 key person input)

/-- `key20` for a hash family in the monad. -/
def key20M (Hm : Hashes m) (key : Node) (input : PrfInput) : m (Vector UInt8 64) :=
  Hm.query (.blake2bKey20 key input.1.personalization input.2)

theorem routedM_lifted [LawfulMonad m] (H : Hashes Id) (S : Node) (sec : Address → m Node)
    (k20 : Node → PrfInput → m (Vector UInt8 64)) :
    routedM (lifted H : Hashes m) S sec k20 = routed H S sec k20 := by
  simp only [routedM, routed]
  refine congrArg Hashes.mk (funext fun point => ?_)
  cases point with
  | blake2s person input =>
    dsimp only
    cases secretCall S (Point.blake2s person input) <;> rfl
  | blake2bKey20 key person input =>
    dsimp only
    cases roleOf person <;> rfl
  | _ => rfl

theorem key20M_lifted [LawfulMonad m] (H : Hashes Id) :
    key20M (lifted H : Hashes m) = key20 H := rfl

/-- A monad morphism acts on `routedM` through the hash family and the answers. -/
theorem routedM_map (F : m →ᵐ n) (Hm : Hashes m) (S : Node) (sec : Address → m Node)
    (k20 : Node → PrfInput → m (Vector UInt8 64)) :
    (routedM Hm S sec k20).map F =
      routedM (Hm.map F) S (fun A => F (sec A)) fun key input => F (k20 key input) := by
  simp only [Hashes.map, routedM]
  refine congrArg Hashes.mk (funext fun point => ?_)
  cases point with
  | blake2s person input => dsimp only; split <;> rfl
  | blake2bKey20 key person input => dsimp only; split <;> rfl
  | _ => rfl

theorem key20M_map (F : m →ᵐ n) (Hm : Hashes m) (key : Node) (input : PrfInput) :
    F (key20M Hm key input) = key20M (Hm.map F) key input := rfl

end Routed

/-! ## The handler of a table under a state -/

/-- The handler `evalAt g` under a state. -/
def evalS (g : Table) (σ : Type) : StateT σ (OracleComp xSpec) →ᵐ StateT σ ProbComp :=
  StateT.mapHom (simulateQ' (evalAt g))

section EvalS

variable (g : Table) {σ : Type}

theorem evalS_liftM {α : Type} (x : OracleComp xSpec α) :
    evalS g σ (liftM x) = (liftM (simulateQ (evalAt g) x) : StateT σ ProbComp α) := by
  apply StateT.ext
  intro s
  change simulateQ (evalAt g) (x >>= fun a => pure (a, s)) =
    simulateQ (evalAt g) x >>= fun a => pure (a, s)
  simp

theorem evalS_unif :
    (⟨fun t => evalS g σ (liftM (unifX t))⟩ : QueryImpl unifSpec (StateT σ ProbComp)) =
      unifS := by
  ext t : 1
  have h : simulateQ (evalAt g) (unifX t) = (QueryImpl.id' unifSpec) t :=
    congrArg (fun q : QueryImpl unifSpec ProbComp => q t) (evalAt_unifX g)
  change evalS g σ (liftM (unifX t)) = unifS t
  rw [evalS_liftM, h]
  rfl

theorem evalS_comp :
    (⟨fun x => evalS g σ (liftM (compX x))⟩ :
      QueryImpl Security.Compression.compSpec (StateT σ ProbComp)) = ⟨fun x => pure (g x)⟩ := by
  ext x : 1
  have h : simulateQ (evalAt g) (compX x) = pure (g x) :=
    congrArg (fun q : QueryImpl Security.Compression.compSpec ProbComp => q x) (evalAt_compX g)
  change evalS g σ (liftM (compX x)) = pure (g x)
  rw [evalS_liftM, h]
  rfl

/-- A hash family of the program that is the hash family of `g` under the table is so under a
state. -/
theorem evalS_hashes {Hx : Hashes (OracleComp xSpec)}
    (h : Hx.map (simulateQ' (evalAt g)) = lifted (hashesAt g)) :
    (Hx.map (MonadHom.ofLift (OracleComp xSpec) (StateT σ (OracleComp xSpec)))).map (evalS g σ) =
      lifted (hashesAt g) := by
  rw [← lifted_map (MonadHom.ofLift ProbComp (StateT σ ProbComp)) (hashesAt g), ← h]
  simp only [Hashes.map]
  refine congrArg Hashes.mk (funext fun p => ?_)
  exact evalS_liftM g _

end EvalS

/-! ## G1 -/

/-- The monad of `game1X`: the cache of the secrets over the oracles of the proof. -/
abbrev M1 : Type → Type := StateT secSpec.QueryCache (OracleComp xSpec)

/-- The lazily sampled random function of the secrets over the oracles of the proof. -/
def lazy1 : QueryImpl secSpec M1 :=
  ((uniformSampleImpl (spec := secSpec)).liftTarget (OracleComp xSpec)).withCaching

theorem evalS_lazy1 (g : Table) (t : Node × Address) :
    evalS g _ (lazy1 t) = secSpec.randomOracle t := by
  apply StateT.ext
  intro s
  cases h : s t <;> simp [evalS, lazy1, h, simulateQ_evalAt_liftM]

/-- **G1 as a program with a compression oracle.** The signer hashes by honest hash queries, with
the one-time and FORS secrets lazily sampled; the adversary and the final verification query
compressions. -/
def game1X (mode : Mode) (A : Security.Compression.Adversary) : OracleComp xSpec Bool :=
  (do
    let S ← (liftM (liftM ($ᵗ Node : ProbComp Node) : OracleComp xSpec Node) : M1 Node)
    let skPrf ← (liftM (liftM ($ᵗ Node : ProbComp Node) : OracleComp xSpec Node) : M1 Node)
    Run.win <$> seedsRunC ⟨fun t => liftM (unifX t)⟩ ⟨fun x => liftM (compX x)⟩
      (hashesC.map (MonadHom.ofLift _ _))
      (routedM (hashesX.map (MonadHom.ofLift _ _)) S (fun A => lazy1 (S, A))
        (key20M (hashesX.map (MonadHom.ofLift _ _)))) A
      { mode, S, skSeed := zeroNode, skPrf } : M1 Bool).run' ∅

/-- Under the table `g`, `game1X` is G1 of T6-B at the hash family of `g`. -/
theorem simulateQ_evalAt_game1X (g : Table) (mode : Mode) (A : Security.Compression.Adversary) :
    simulateQ (evalAt g) (game1X mode A) = game1 (hashesAt g) mode (stdAdv g A) := by
  have h1 : ∀ x : M1 Bool, simulateQ (evalAt g) (x.run' ∅) = (evalS g _ x).run' ∅ :=
    fun x => simulateQ_map _ _ _
  rw [game1X, h1, game1]
  refine congrArg (fun x : StateT secSpec.QueryCache ProbComp Bool => x.run' ∅) ?_
  rw [MonadHom.mmap_bind, evalS_liftM, simulateQ_evalAt_liftM]
  refine bind_congr fun S => ?_
  rw [MonadHom.mmap_bind, evalS_liftM, simulateQ_evalAt_liftM]
  refine bind_congr fun skPrf => ?_
  rw [MonadHom.mmap_map, map_seedsRunC, routedM_map, evalS_hashes g (map_hashesC g),
    evalS_hashes g (map_hashesX g), routedM_lifted, seedsGame_eq_map, seedsRun_stdAdv]
  simp only [key20M_map, evalS_hashes g (map_hashesX g), key20M_lifted, evalS_lazy1]
  exact congrArg₂ (fun u c => Run.win <$> seedsRunC u c _ _ A _) (evalS_unif g) (evalS_comp g)

/-- **The average of G1 over the tables.** -/
theorem avg_game1 (mode : Mode) (A : Security.Compression.Adversary) :
    avg (fun g => prTrue (game1 (hashesAt g) mode (stdAdv g A))) =
      prTrue ((simulateQ implR (game1X mode A)).run' ∅) := by
  rw [prTrue, ← avg_evalAt]
  exact avg_congr fun g => by rw [prTrue, simulateQ_evalAt_game1X]

/-- **The hop for SK.seed as a statement about two programs with a compression oracle.** -/
theorem hop_seed_of_lazy {mode : Mode} {A : Security.Compression.Adversary} {ε : ℝ≥0∞}
    (h : prTrue ((simulateQ implR (game0X mode A)).run' ∅) ≤
      prTrue ((simulateQ implR (game1X mode A)).run' ∅) + ε) :
    avg (fun g => prTrue ((prfSeed (hashesAt g)).prfRealExperiment
        (redSeed (hashesAt g) mode (stdAdv g A)))) ≤
      avg (fun g => prTrue (PRFScheme.prfIdealExperiment
        (redSeed (hashesAt g) mode (stdAdv g A)))) + ε := by
  have e1 : avg (fun g => prTrue ((prfSeed (hashesAt g)).prfRealExperiment
      (redSeed (hashesAt g) mode (stdAdv g A)))) =
      prTrue ((simulateQ implR (game0X mode A)).run' ∅) := by
    rw [← avg_game0]
    exact avg_congr fun g => by
      rw [prTrue, prTrue, (prfRealExperiment_redSeed _ mode _).prEvent_eq (· = true)]
  have e2 : avg (fun g => prTrue (PRFScheme.prfIdealExperiment
      (redSeed (hashesAt g) mode (stdAdv g A)))) =
      prTrue ((simulateQ implR (game1X mode A)).run' ∅) := by
    rw [← avg_game1]
    exact avg_congr fun g => by rw [prfIdealExperiment_redSeed]
  rw [e1, e2]
  exact h

/-! ## G2 -/

section MapHom

variable {m n : Type → Type} [Monad m] [Monad n] [LawfulMonad m] [LawfulMonad n] {σ : Type}

/-- A morphism under a state acts on a lifted computation through the morphism. -/
theorem mapHom_liftM (φ : m →ᵐ n) {α : Type} (y : m α) :
    StateT.mapHom φ (liftM y : StateT σ m α) = (liftM (φ y) : StateT σ n α) := by
  apply StateT.ext
  intro s
  change φ (y >>= fun a => pure (a, s)) = φ y >>= fun a => pure (a, s)
  simp

end MapHom

/-- The monad of `game2X`: the cache of the secrets over the cache of the values keyed by SK.prf,
over the oracles of the proof. -/
abbrev M2 : Type → Type :=
  StateT secSpec.QueryCache (StateT prfSpec.QueryCache (OracleComp xSpec))

/-- The lazily sampled random function of the secrets in `game2X`. -/
def lazy2 : QueryImpl secSpec M2 :=
  ((uniformSampleImpl (spec := secSpec)).liftTarget
    (StateT prfSpec.QueryCache (OracleComp xSpec))).withCaching

/-- The lazily sampled random function of the values keyed by SK.prf in `game2X`. -/
def lazyPrf : QueryImpl prfSpec (StateT prfSpec.QueryCache (OracleComp xSpec)) :=
  ((uniformSampleImpl (spec := prfSpec)).liftTarget (OracleComp xSpec)).withCaching

/-- The handler `evalAt g` under the two states of `game2X`. -/
def evalS2 (g : Table) : M2 →ᵐ Game2M := StateT.mapHom (evalS g prfSpec.QueryCache)

/-- A computation over the oracles of the proof in the monad of `game2X`. -/
def lift2 {α : Type} (x : OracleComp xSpec α) : M2 α :=
  liftM (liftM x : StateT prfSpec.QueryCache (OracleComp xSpec) α)

theorem evalS2_lift2 (g : Table) {α : Type} (x : OracleComp xSpec α) :
    evalS2 g (lift2 x) = (liftM (liftM (simulateQ (evalAt g) x) :
      StateT prfSpec.QueryCache ProbComp α) : Game2M α) := by
  rw [evalS2, lift2, mapHom_liftM, evalS_liftM]

theorem evalS2_liftM (g : Table) {α : Type}
    (y : StateT prfSpec.QueryCache (OracleComp xSpec) α) :
    evalS2 g (liftM y) = (liftM (evalS g _ y) : Game2M α) := mapHom_liftM _ _

theorem evalS_lazyPrf (g : Table) (t : PrfInput) :
    evalS g _ (lazyPrf t) = prfSpec.randomOracle t := by
  apply StateT.ext
  intro s
  cases h : s t <;> simp [evalS, lazyPrf, h, simulateQ_evalAt_liftM]

theorem evalS_liftM_prob (g : Table) {σ α : Type} (oa : ProbComp α) :
    evalS g σ (liftM (liftM oa : OracleComp xSpec α)) = (liftM oa : StateT σ ProbComp α) := by
  rw [evalS_liftM, simulateQ_evalAt_liftM]

theorem evalS2_lazy2 (g : Table) (t : Node × Address) : evalS2 g (lazy2 t) = lazySec2 t := by
  apply StateT.ext
  intro s
  cases h : s t with
  | some u => simp [evalS2, lazy2, lazySec2, h]
  | none =>
    simp [evalS2, lazy2, lazySec2, h]
    apply StateT.ext
    intro c
    refine (simulateQ_evalAt_liftM g
      (($ᵗ secSpec.Range t : ProbComp _) >>= fun a => pure (a, c))).trans ?_
    simp

theorem evalS2_unif (g : Table) :
    (⟨fun t => evalS2 g (lift2 (unifX t))⟩ : QueryImpl unifSpec Game2M) = unif2 := by
  ext t : 1
  have h : simulateQ (evalAt g) (unifX t) = (QueryImpl.id' unifSpec) t :=
    congrArg (fun q : QueryImpl unifSpec ProbComp => q t) (evalAt_unifX g)
  change evalS2 g (lift2 (unifX t)) = unif2 t
  rw [evalS2_lift2, h]
  rfl

theorem evalS2_comp (g : Table) :
    (⟨fun x => evalS2 g (lift2 (compX x))⟩ : QueryImpl Security.Compression.compSpec Game2M) =
      ⟨fun x => pure (g x)⟩ := by
  ext x : 1
  have h : simulateQ (evalAt g) (compX x) = pure (g x) :=
    congrArg (fun q : QueryImpl Security.Compression.compSpec ProbComp => q x) (evalAt_compX g)
  change evalS2 g (lift2 (compX x)) = pure (g x)
  rw [evalS2_lift2, h]
  rfl

/-- A hash family of the program in the monad of `game2X`. -/
def hashes2X (Hx : Hashes (OracleComp xSpec)) : Hashes M2 := ⟨fun p => lift2 (Hx.query p)⟩

theorem evalS2_hashes (g : Table) {Hx : Hashes (OracleComp xSpec)}
    (h : Hx.map (simulateQ' (evalAt g)) = lifted (hashesAt g)) :
    (hashes2X Hx).map (evalS2 g) = lifted (hashesAt g) := by
  simp only [Hashes.map, hashes2X, lifted]
  refine congrArg Hashes.mk (funext fun p => ?_)
  have hp : simulateQ (evalAt g) (Hx.query p) = pure ((hashesAt g).query p).run :=
    congrArg (fun H : Hashes ProbComp => H.query p) h
  change evalS2 g (lift2 (Hx.query p)) = pure ((hashesAt g).query p).run
  rw [evalS2_lift2, hp]
  rfl

/-- **G2 as a program with a compression oracle.** As `game1X`, with the values keyed by SK.prf
lazily sampled. -/
def game2X (mode : Mode) (A : Security.Compression.Adversary) : OracleComp xSpec Bool :=
  ((do
    let S ← lift2 (liftM ($ᵗ Node : ProbComp Node))
    Run.win <$> seedsRunC ⟨fun t => lift2 (unifX t)⟩ ⟨fun x => lift2 (compX x)⟩
      (hashes2X hashesC)
      (routedM (hashes2X hashesX) S (fun A => lazy2 (S, A)) fun _ input =>
        liftM (lazyPrf input)) A
      { mode, S, skSeed := zeroNode, skPrf := zeroNode } : M2 Bool).run' ∅).run' ∅

/-- Under the table `g`, `game2X` is G2 of T6-B at the hash family of `g`. -/
theorem simulateQ_evalAt_game2X (g : Table) (mode : Mode) (A : Security.Compression.Adversary) :
    simulateQ (evalAt g) (game2X mode A) = game2 (hashesAt g) mode (stdAdv g A) := by
  have h1 : ∀ x : M2 Bool,
      simulateQ (evalAt g) ((x.run' ∅).run' ∅) = ((evalS2 g x).run' ∅).run' ∅ := fun x => by
    have ha : ∀ y : StateT prfSpec.QueryCache (OracleComp xSpec) Bool,
        simulateQ (evalAt g) (y.run' ∅) = (evalS g _ y).run' ∅ := fun y => simulateQ_map _ _ _
    have hb : evalS g _ (x.run' ∅) = (evalS2 g x).run' ∅ := by
      rw [StateT.run'_eq, MonadHom.mmap_map]
      rfl
    rw [ha, hb]
  rw [game2X, h1, game2]
  refine congrArg (fun x : Game2M Bool => (x.run' ∅).run' ∅) ?_
  rw [MonadHom.mmap_bind, evalS2_lift2, simulateQ_evalAt_liftM]
  refine bind_congr fun S => ?_
  rw [MonadHom.mmap_map, map_seedsRunC, routedM_map, evalS2_hashes g (map_hashesC g),
    evalS2_hashes g (map_hashesX g), routedM_lifted, seedsGame_eq_map, seedsRun_stdAdv, hashes2]
  simp only [evalS2_lazy2, evalS2_liftM, evalS_lazyPrf]
  rw [show (⟨fun t => (evalS2 g).toFun _ (lift2 (unifX t))⟩ : QueryImpl unifSpec Game2M) = unif2
      from evalS2_unif g,
    show (⟨fun x => (evalS2 g).toFun _ (lift2 (compX x))⟩ :
      QueryImpl Security.Compression.compSpec Game2M) = ⟨fun x => pure (g x)⟩
      from evalS2_comp g]

/-- **The average of G2 over the tables.** -/
theorem avg_game2 (mode : Mode) (A : Security.Compression.Adversary) :
    avg (fun g => prTrue (game2 (hashesAt g) mode (stdAdv g A))) =
      prTrue ((simulateQ implR (game2X mode A)).run' ∅) := by
  rw [prTrue, ← avg_evalAt]
  exact avg_congr fun g => by rw [prTrue, simulateQ_evalAt_game2X]

/-- **The hop for SK.prf as a statement about two programs with a compression oracle.** -/
theorem hop_prf_of_lazy {mode : Mode} {A : Security.Compression.Adversary} {ε : ℝ≥0∞}
    (h : prTrue ((simulateQ implR (game1X mode A)).run' ∅) ≤
      prTrue ((simulateQ implR (game2X mode A)).run' ∅) + ε) :
    avg (fun g => prTrue ((prfPrf (hashesAt g)).prfRealExperiment
        (redPrf (hashesAt g) mode (stdAdv g A)))) ≤
      avg (fun g => prTrue (PRFScheme.prfIdealExperiment
        (redPrf (hashesAt g) mode (stdAdv g A)))) + ε := by
  have e1 : avg (fun g => prTrue ((prfPrf (hashesAt g)).prfRealExperiment
      (redPrf (hashesAt g) mode (stdAdv g A)))) =
      prTrue ((simulateQ implR (game1X mode A)).run' ∅) := by
    rw [← avg_game1]
    exact avg_congr fun g => by
      rw [prTrue, prTrue, (prfRealExperiment_redPrf _ mode _).prEvent_eq (· = true)]
  have e2 : avg (fun g => prTrue (PRFScheme.prfIdealExperiment
      (redPrf (hashesAt g) mode (stdAdv g A)))) =
      prTrue ((simulateQ implR (game2X mode A)).run' ∅) := by
    rw [← avg_game2]
    exact avg_congr fun g => by rw [prfIdealExperiment_redPrf]
  rw [e1, e2]
  exact h

end BonsaiProof.Compression
