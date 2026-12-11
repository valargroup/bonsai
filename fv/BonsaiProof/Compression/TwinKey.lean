import BonsaiProof.Compression.KeyedHop

/-!
# The two ends of the hop for `K` as runs of one program

The hop for `K` compares the compression experiment and G0 of T6-B. Here the two games are two
runs of one program over the oracles of the proof and one more oracle, the values keyed by `K`
by their input (`kSpec Bytes`): the two seed derivations.

- `keyProg mode A S`: the experiment from the public seed, with the seed derivations as queries.
- `keyCalls`: the values keyed by `K` as keyed values of a hop.
- `gameKR`: the real end, the experiment after the honest hash under the public seed.
  `simulateQ_evalAt_gameKR`, `avg_gameKR`.
- `gameKI`: the ideal end, with the values keyed by `K` lazily sampled.
  `simulateQ_evalAt_gameKI`, `avg_gameKI`.
- `hop_key_of_ends`: `Hops.key` follows from an inequality between `gameKR` and `gameKI` with a
  lazily sampled compression function.
-/

open OracleSpec OracleComp ENNReal

namespace BonsaiProof.Compression

open BonsaiSpec BonsaiSpec.Scheme BonsaiSpec.Concrete.Blake2 BonsaiSpec.Security
  BonsaiSpec.Security.Compression BonsaiSpec.Security.Notions BonsaiProof.Scheme
  BonsaiProof.StandardModel BonsaiProof.ROM

/-! ## The program -/

/-- A computation over the oracles of the proof, among the values keyed by `K`. -/
def liftQ : OracleComp xSpec →ᵐ OracleComp (xkSpec Bytes) := MonadHom.ofLift _ _

/-- The value keyed by `K` at an input, as a query. -/
def kQ (input : Bytes) : OracleComp (xkSpec Bytes) (Vector UInt8 64) :=
  liftM ((xkSpec Bytes).query (.inr input))

/-- The game from the seeds, with the oracles of the proof. -/
def seedsX (mode : Mode) (A : Security.Compression.Adversary) (S skSeed skPrf : Node) :
    OracleComp xSpec Bool :=
  Run.win <$> seedsRunC unifX compX hashesC hashesX A { mode, S, skSeed, skPrf }

/-- **The experiment from the public seed, with the seed derivations as queries.** -/
def keyProg (mode : Mode) (A : Security.Compression.Adversary) (S : Node) :
    OracleComp (xkSpec Bytes) Bool := do
  let s ← deriveSeeds (withKey40 (hashesX.map liftQ) kQ) ⟨Vector.replicate 40 0⟩ mode
  liftQ (seedsX mode A S s.1 s.2)

/-- The initial chaining value of BLAKE2b keyed by 40 bytes without a personalization. -/
def ivK : CvB := initState 40 64 (noPersonalization : Vector UInt8 16).toArray

/-- The key block of a 40-byte key. -/
def kbK (K : Vector UInt8 40) : Vector UInt64 16 := block K.toArray 0

/-- **The values keyed by `K`**: one root, and the honest hash is BLAKE2b keyed by `K` without
a personalization. -/
def keyCalls : KeyedCalls Bytes Unit (Vector UInt8 40) where
  iv _ := ivK
  kb := kbK
  rt _ := ()
  msg i := i
  key K := K.toArray
  person _ := (noPersonalization : Vector UInt8 16).toArray
  real K input := honQ (.blake2bKey40 K noPersonalization input)
  key_ne K := by rw [Vector.size_toArray]; decide
  iv_eq K _ := by rw [ivK, Vector.size_toArray]
  kb_eq _ := rfl
  real_eq _ _ := simulateQ_spec_query _ _
  inj _ _ _ h := h

/-- **The real end of the hop for `K`**: the experiment, after an honest hash under the public
seed. `K` is sampled after that hash. -/
def gameKR (mode : Mode) (A : Security.Compression.Adversary) : OracleComp xSpec Bool := do
  let S ← liftM ($ᵗ Node : ProbComp Node)
  let _ ← probe S
  let K ← liftM ($ᵗ Vector UInt8 40 : ProbComp _)
  simulateQ (kReal keyCalls K) (keyProg mode A S)

/-- **The ideal end of the hop for `K`**: the game with the values keyed by `K` lazily sampled,
after an honest hash under the public seed. -/
def gameKI (mode : Mode) (A : Security.Compression.Adversary) : OracleComp xSpec Bool := do
  let S ← liftM ($ᵗ Node : ProbComp Node)
  let _ ← probe S
  (simulateQ (kLazy Bytes) (keyProg mode A S)).run' ∅

/-! ## Under a table -/

section Table

variable (g : Table)

/-- Under the table `g`, the game from the seeds is the game of T6-B at the hash family of
`g`. -/
theorem simulateQ_evalAt_seedsX (mode : Mode) (A : Security.Compression.Adversary)
    (S skSeed skPrf : Node) :
    simulateQ (evalAt g) (seedsX mode A S skSeed skPrf) =
      seedsGame (QueryImpl.id' unifSpec) (hashesAt g) (lifted (hashesAt g)) (stdAdv g A)
        { mode, S, skSeed, skPrf } := by
  rw [seedsX, simulateQ_map, ← simulateQ'_apply, map_seedsRunC, map_hashesX, map_hashesC,
    evalAt_unifX, evalAt_compX, ← seedsRun_stdAdv, seedsGame_eq_map]

theorem simulateQ_evalAt_honQ (p : Point) :
    simulateQ (evalAt g) (honQ p) = pure ((hashesAt g).query p).run :=
  congrArg (fun H : Hashes ProbComp => H.query p) (map_hashesX g)

/-- The handler of a table after the real values keyed by `K`. -/
def realHomK (K : Vector UInt8 40) : OracleComp (xkSpec Bytes) →ᵐ ProbComp :=
  simulateQ' (evalAt g ∘ₛ kReal keyCalls K)

theorem realHomK_liftQ (K : Vector UInt8 40) {α : Type} (x : OracleComp xSpec α) :
    realHomK g K (liftQ x) = simulateQ (evalAt g) x := by
  change simulateQ (evalAt g ∘ₛ kReal keyCalls K) (liftM x) = _
  rw [QueryImpl.simulateQ_compose, kReal, QueryImpl.simulateQ_add_liftM_left, simulateQ_id']

theorem realHomK_hashes (K : Vector UInt8 40) :
    (hashesX.map liftQ).map (realHomK g K) = lifted (hashesAt g) := by
  rw [← map_hashesX g]
  simp only [Hashes.map]
  exact congrArg Hashes.mk (funext fun p => realHomK_liftQ g K _)

theorem realHomK_kQ (K : Vector UInt8 40) (input : Bytes) :
    realHomK g K (kQ input) = pure ((prfK (hashesAt g)).eval K input) := by
  change simulateQ (evalAt g ∘ₛ kReal keyCalls K) (liftM ((xkSpec Bytes).query (.inr input))) = _
  rw [simulateQ_spec_query, QueryImpl.apply_compose]
  exact simulateQ_evalAt_honQ g _

/-- Under the table `g`, the program with the values keyed by `K` as honest hashes is the
experiment of T6-B from `K` and the public seed. -/
theorem simulateQ_evalAt_keyReal (mode : Mode) (A : Security.Compression.Adversary) (S : Node)
    (K : Vector UInt8 40) :
    simulateQ (evalAt g) (simulateQ (kReal keyCalls K) (keyProg mode A S)) =
      attack (QueryImpl.id' unifSpec) (hashesAt g) (lifted (hashesAt g)) (stdAdv g A)
        (keyGen (hashesAt g) ⟨K⟩ S mode).run := by
  rw [← QueryImpl.simulateQ_compose]
  change realHomK g K (keyProg mode A S) = _
  have hd : deriveSeeds (withKey40 (lifted (hashesAt g) : Hashes ProbComp) fun input =>
      pure ((prfK (hashesAt g)).eval K input)) ⟨Vector.replicate 40 0⟩ mode =
      deriveSeeds (lifted (hashesAt g)) ⟨K⟩ mode := rfl
  have hk : (pure (keyGen (hashesAt g) ⟨K⟩ S mode).run : ProbComp SecretKey) =
      keyGen (lifted (hashesAt g)) ⟨K⟩ S mode := by
    rw [lifted, ← map_keyGen]
    rfl
  have hb := keyGen_bind_attack (QueryImpl.id' unifSpec) (hashesAt g)
    (lifted (hashesAt g) : Hashes ProbComp) (stdAdv g A) ⟨K⟩ S mode
  rw [← hk, pure_bind] at hb
  rw [hb, keyProg, MonadHom.mmap_bind, map_deriveSeeds, withKey40_map, realHomK_hashes]
  simp only [realHomK_kQ, realHomK_liftQ, simulateQ_evalAt_seedsX, hd]

/-- Under the table `g`, `gameKR` is the experiment of T6-B at the hash family of `g`, with `K`
and the public seed sampled in the other order. -/
theorem simulateQ_evalAt_gameKR (mode : Mode) (A : Security.Compression.Adversary) :
    simulateQ (evalAt g) (gameKR mode A) =ᵈ
      StandardModel.experiment (hashesAt g) mode (stdAdv g A) := by
  rw [experiment_eq]
  simp only [gameKR, simulateQ_bind, simulateQ_evalAt_liftM, simulateQ_evalAt_probe, pure_bind,
    simulateQ_evalAt_keyReal]
  exact OracleComp.EvalDistEq.bind_bind_swap _ _ _

/-- The handler of a table under the state of the lazily sampled values keyed by `K`, after
these values. -/
def lazyHomK : OracleComp (xkSpec Bytes) →ᵐ StateT (kSpec Bytes).QueryCache ProbComp :=
  (evalS g (kSpec Bytes).QueryCache).comp (simulateQ' (kLazy Bytes))

theorem simulateQ_kLazy_liftQ {α : Type} (x : OracleComp xSpec α) :
    simulateQ (kLazy Bytes) (liftQ x) =
      (liftM x : StateT (kSpec Bytes).QueryCache (OracleComp xSpec) α) := by
  change simulateQ (kLazy Bytes) (liftM x) = _
  rw [kLazy, QueryImpl.simulateQ_add_liftM_left, simulateQ_liftTarget, simulateQ_id']

theorem lazyHomK_liftQ {α : Type} (x : OracleComp xSpec α) :
    lazyHomK g (liftQ x) = (liftM (simulateQ (evalAt g) x) :
      StateT (kSpec Bytes).QueryCache ProbComp α) := by
  change evalS g (kSpec Bytes).QueryCache (simulateQ (kLazy Bytes) (liftQ x)) = _
  rw [simulateQ_kLazy_liftQ, evalS_liftM]

theorem lazyHomK_hashes : (hashesX.map liftQ).map (lazyHomK g) = lifted (hashesAt g) := by
  rw [← lifted_map (MonadHom.ofLift ProbComp (StateT (kSpec Bytes).QueryCache ProbComp))
    (hashesAt g), ← map_hashesX g]
  simp only [Hashes.map]
  exact congrArg Hashes.mk (funext fun p => lazyHomK_liftQ g _)

theorem lazyHomK_kQ (input : Bytes) :
    lazyHomK g (kQ input) = (kSpec Bytes).randomOracle input := by
  change evalS g (kSpec Bytes).QueryCache
    (simulateQ (kLazy Bytes) (liftM ((xkSpec Bytes).query (.inr input)))) = _
  rw [simulateQ_spec_query]
  change evalS g (kSpec Bytes).QueryCache (kLazyQ Bytes input) = _
  apply StateT.ext
  intro s
  cases h : s input <;> simp [evalS, kLazyQ, h, simulateQ_evalAt_liftM]

/-- Under the table `g`, `gameKI` is G0 of T6-B at the hash family of `g`, as the hop for `K`
produces it. -/
theorem simulateQ_evalAt_gameKI (mode : Mode) (A : Security.Compression.Adversary) :
    simulateQ (evalAt g) (gameKI mode A) = game0F (hashesAt g) mode (stdAdv g A) := by
  have h1 : ∀ x : StateT (kSpec Bytes).QueryCache (OracleComp xSpec) Bool,
      simulateQ (evalAt g) (x.run' ∅) = (evalS g _ x).run' ∅ := fun x => simulateQ_map _ _ _
  simp only [gameKI, game0F, simulateQ_bind, simulateQ_evalAt_liftM, simulateQ_evalAt_probe,
    pure_bind, h1]
  refine bind_congr fun S => ?_
  change (lazyHomK g (keyProg mode A S)).run' ∅ = _
  rw [keyProg, MonadHom.mmap_bind, map_deriveSeeds, withKey40_map, lazyHomK_hashes]
  simp only [lazyHomK_kQ, lazyHomK_liftQ, simulateQ_evalAt_seedsX]
  rw [deriveSeeds_withKey40]
  simp only [bind_assoc, pure_bind]
  exact run'_randomOracle_pair (seedInput_ne (hashesAt g) mode) _

end Table

/-! ## The averages and the hop -/

/-- **The average of the experiment over the tables** is the probability that `gameKR` returns
`true` with a lazily sampled compression function. -/
theorem avg_gameKR (mode : Mode) (A : Security.Compression.Adversary) :
    avg (fun g => prTrue (StandardModel.experiment (hashesAt g) mode (stdAdv g A))) =
      prTrue ((simulateQ implR (gameKR mode A)).run' ∅) := by
  rw [prTrue, ← avg_evalAt]
  exact avg_congr fun g => ((simulateQ_evalAt_gameKR g mode A).prEvent_eq (· = true)).symm

/-- **The average of G0 over the tables** is the probability that `gameKI` returns `true` with a
lazily sampled compression function. -/
theorem avg_gameKI (mode : Mode) (A : Security.Compression.Adversary) :
    avg (fun g => prTrue (game0F (hashesAt g) mode (stdAdv g A))) =
      prTrue ((simulateQ implR (gameKI mode A)).run' ∅) := by
  rw [prTrue, ← avg_evalAt]
  exact avg_congr fun g => by rw [prTrue, simulateQ_evalAt_gameKI]

/-- **The hop for `K` as a statement about its two ends with a compression oracle.** -/
theorem hop_key_of_ends {mode : Mode} {A : Security.Compression.Adversary} {ε : ℝ≥0∞}
    (h : prTrue ((simulateQ implR (gameKR mode A)).run' ∅) ≤
      prTrue ((simulateQ implR (gameKI mode A)).run' ∅) + ε) :
    avg (fun g => prTrue ((prfK (hashesAt g)).prfRealExperiment
        (redK (hashesAt g) mode (stdAdv g A)))) ≤
      avg (fun g => prTrue (PRFScheme.prfIdealExperiment
        (redK (hashesAt g) mode (stdAdv g A)))) + ε := by
  have e1 : avg (fun g => prTrue ((prfK (hashesAt g)).prfRealExperiment
      (redK (hashesAt g) mode (stdAdv g A)))) =
      prTrue ((simulateQ implR (gameKR mode A)).run' ∅) := by
    rw [← avg_gameKR]
    exact avg_congr fun g => by rw [prfRealExperiment_redK]
  have e2 : avg (fun g => prTrue (PRFScheme.prfIdealExperiment
      (redK (hashesAt g) mode (stdAdv g A)))) =
      prTrue ((simulateQ implR (gameKI mode A)).run' ∅) := by
    rw [← avg_gameKI]
    exact avg_congr fun g => by rw [prfIdealExperiment_redK]
  rw [e1, e2]
  exact h

/- The program hashes the parameters, a concrete byte string, first. Elaboration must not unfold
it when it reduces a statement about its queries. -/
attribute [irreducible] keyProg

end BonsaiProof.Compression
