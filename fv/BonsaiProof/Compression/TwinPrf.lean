import BonsaiProof.Compression.TwinSeed

/-!
# The two ends of the hop for SK.prf as runs of one program

The hop for SK.prf compares G1 and G2 of T6-B. Here the two games are two runs of one program
over the oracles of the proof and one more oracle, the values keyed by SK.prf by their role and
input (`prfSpec`).

- `seedsRunC_eq_of_sim`, `sim_routedM_prf`: hash families of the signer that simulate each other
  give the same game from the seeds; the routed hash family with the primitive of 20-byte keys
  keyed by the true SK.prf, whatever the key.
- `prfBody mode A S`: the game from the public seed, with the secrets of the key lazily sampled
  and the values keyed by SK.prf as queries.
- `prfReal skPrf`, `realPX`: the values keyed by SK.prf as honest hash queries.
  `realPX_prfBody`: with them, the game is the game of `game1S`.
- `prfLazy`, `idealPX`: the values keyed by SK.prf as a lazily sampled function.
  `idealPX_prfBody`: with them, the game is the game of `game2X`.
- `game2P`: G2 after the honest hash under the public seed that `game1S` makes first.
  `simulateQ_evalAt_game2P`, `avg_game2P`.
- `hop_prf_of_ends`: `Hops.prf` follows from an inequality between `game1S` and `game2P` with a
  lazily sampled compression function.
-/

open OracleSpec OracleComp ENNReal

namespace BonsaiProof.Compression

open BonsaiSpec BonsaiSpec.Scheme BonsaiSpec.Security BonsaiSpec.Security.Notions
  BonsaiProof.Scheme BonsaiProof.StandardModel

/-! ## Hash families that simulate each other -/

section Sim

variable {m : Type → Type} [Monad m]

/-- Hash families of the signer that simulate each other give the same game from the seeds. -/
theorem seedsRunC_eq_of_sim {Hs Hs' : Hashes m} {k k' : Seeds} (h : Sim Hs Hs' k k')
    (unif : QueryImpl unifSpec m) (cq : QueryImpl Security.Compression.compSpec m)
    (Hv : Hashes m) (A : Security.Compression.Adversary) :
    seedsRunC unif cq Hv Hs' A k' = seedsRunC unif cq Hv Hs A k := by
  have hs : ∀ root, (fun M => (·.map Signature.encode) <$> signMsg Hs' (keyOf k' root) M) =
      fun M => (·.map Signature.encode) <$> signMsg Hs (keyOf k root) M :=
    fun root => funext fun M => congrArg _ (h.signMsg_eq root M)
  have hp : ∀ root, (keyOf k' root).publicKey = (keyOf k root).publicKey := fun root => by
    simp only [keyOf, SecretKey.publicKey, h.S]
  simp only [seedsRunC, h.xmssRoot_eq, hs, hp]

/-- The routed hash family with any SK.prf in the key and the primitive of 20-byte keys keyed by
the true SK.prf, whatever the key, simulates the routed hash family with the true SK.prf. -/
theorem sim_routedM_prf (Hm : Hashes m) (sec : Address → m Node) (k : Seeds) (p' : Node) :
    Sim (routedM Hm k.S sec (key20M Hm))
      (routedM Hm k.S sec fun _ => key20M Hm k.skPrf) k { k with skPrf := p' } where
  mode := rfl
  S := rfl
  chainStep _ _ _ _ := rfl
  forsLeaf _ _ _ := rfl
  roleG _ _ _ := rfl
  roleH _ _ _ := rfl
  roleT _ _ := rfl
  roleI _ _ _ := rfl
  roleD _ _ := rfl
  otsSecret _ _ := rfl
  forsSecret _ _ := rfl
  sibling _ := rfl
  randomizer _ _ := rfl

end Sim

/-! ## The program -/

/-- The oracles of the proof and the values keyed by SK.prf. -/
abbrev xpSpec := xSpec + prfSpec

/-- The monad of the program of the hop: the cache of the secrets over these oracles. -/
abbrev MP : Type → Type := StateT secSpec.QueryCache (OracleComp xpSpec)

/-- A computation over the oracles of the proof in the monad of the program. -/
def liftMP {α : Type} (x : OracleComp xSpec α) : MP α :=
  liftM (liftM x : OracleComp xpSpec α)

/-- A hash family of the proof in the monad of the program. -/
def hashesP (Hx : Hashes (OracleComp xSpec)) : Hashes MP := ⟨fun p => liftMP (Hx.query p)⟩

/-- The lazily sampled random function of the secrets in the program. -/
def lazyP : QueryImpl secSpec MP :=
  ((uniformSampleImpl (spec := secSpec)).liftTarget (OracleComp xpSpec)).withCaching

/-- The value keyed by SK.prf at a role and an input, as a query. -/
def prfQ (input : PrfInput) : OracleComp xpSpec (Vector UInt8 64) :=
  liftM (xpSpec.query (.inr input))

/-- **The game from the public seed, with the values keyed by SK.prf as queries.** The signer
hashes by honest hash queries, with the one-time and FORS secrets lazily sampled; the adversary
and the final verification query compressions. -/
def prfBody (mode : Mode) (A : Security.Compression.Adversary) (S : Node) : MP Bool :=
  Run.win <$> seedsRunC ⟨fun t => liftMP (unifX t)⟩ ⟨fun x => liftMP (compX x)⟩
    (hashesP hashesC)
    (routedM (hashesP hashesX) S (fun A => lazyP (S, A)) fun _ input => liftM (prfQ input)) A
    { mode, S, skSeed := zeroNode, skPrf := zeroNode }

/-- The values keyed by SK.prf as honest hash queries with the key `skPrf`. -/
def prfReal (skPrf : Node) : QueryImpl xpSpec (OracleComp xSpec) :=
  QueryImpl.id' xSpec +
    (⟨fun input => key20M hashesX skPrf input⟩ : QueryImpl prfSpec (OracleComp xSpec))

/-- The values keyed by SK.prf as a lazily sampled function of the role and the input. -/
def prfLazy : QueryImpl xpSpec (StateT prfSpec.QueryCache (OracleComp xSpec)) :=
  (QueryImpl.id' xSpec).liftTarget (StateT prfSpec.QueryCache (OracleComp xSpec)) + lazyPrf

/-- The real values keyed by SK.prf, under the cache of the secrets. -/
def realPX (skPrf : Node) : MP →ᵐ M1 := StateT.mapHom (simulateQ' (prfReal skPrf))

/-- The lazily sampled values keyed by SK.prf, under the cache of the secrets. -/
def idealPX : MP →ᵐ M2 := StateT.mapHom (simulateQ' prfLazy)

/-! ## The real end -/

theorem simulateQ_prfReal_liftM (skPrf : Node) {α : Type} (x : OracleComp xSpec α) :
    simulateQ (prfReal skPrf) (liftM x : OracleComp xpSpec α) = x := by
  rw [prfReal, QueryImpl.simulateQ_add_liftM_left, simulateQ_id']

theorem simulateQ_prfReal_prob (skPrf : Node) {α : Type} (p : ProbComp α) :
    simulateQ (prfReal skPrf) (liftM p : OracleComp xpSpec α) = (liftM p : OracleComp xSpec α) :=
  simulateQ_prfReal_liftM skPrf (liftM p)

theorem realPX_liftMP (skPrf : Node) {α : Type} (x : OracleComp xSpec α) :
    realPX skPrf (liftMP x) = (liftM x : M1 α) := by
  rw [realPX, liftMP, mapHom_liftM]
  exact congrArg _ (simulateQ_prfReal_liftM skPrf x)

theorem realPX_lazyP (skPrf : Node) (t : Node × Address) : realPX skPrf (lazyP t) = lazy1 t := by
  apply StateT.ext
  intro s
  cases h : s t <;> simp [realPX, lazyP, lazy1, h, simulateQ_prfReal_prob]

theorem realPX_prfQ (skPrf : Node) (input : PrfInput) :
    realPX skPrf (liftM (prfQ input)) =
      key20M (hashesX.map (MonadHom.ofLift (OracleComp xSpec) M1)) skPrf input := by
  rw [realPX, mapHom_liftM]
  refine congrArg _ ?_
  change simulateQ (prfReal skPrf) (liftM (xpSpec.query (.inr input))) = _
  rw [simulateQ_spec_query]
  rfl

theorem realPX_hashes (skPrf : Node) (Hx : Hashes (OracleComp xSpec)) :
    (hashesP Hx).map (realPX skPrf) = Hx.map (MonadHom.ofLift (OracleComp xSpec) M1) := by
  simp only [Hashes.map, hashesP]
  exact congrArg Hashes.mk (funext fun p => realPX_liftMP skPrf _)

/-- **With the values keyed by SK.prf as honest hash queries, the program is the game of
`game1S`.** -/
theorem realPX_prfBody (mode : Mode) (A : Security.Compression.Adversary) (S skPrf : Node) :
    realPX skPrf (prfBody mode A S) = simulateQ (secLazy S) (seedBody mode A S skPrf) := by
  rw [simulateQ_secLazy_seedBody, prfBody, MonadHom.mmap_map, map_seedsRunC, routedM_map,
    realPX_hashes, realPX_hashes]
  simp only [realPX_liftMP, realPX_lazyP, realPX_prfQ]
  exact congrArg (Run.win <$> ·) (seedsRunC_eq_of_sim
    (sim_routedM_prf (hashesX.map (MonadHom.ofLift (OracleComp xSpec) M1))
      (fun A => lazy1 (S, A)) { mode, S, skSeed := zeroNode, skPrf } zeroNode) _ _ _ A)

/-! ## The ideal end -/

theorem simulateQ_prfLazy_liftM {α : Type} (x : OracleComp xSpec α) :
    simulateQ prfLazy (liftM x : OracleComp xpSpec α) =
      (liftM x : StateT prfSpec.QueryCache (OracleComp xSpec) α) := by
  rw [prfLazy, QueryImpl.simulateQ_add_liftM_left, simulateQ_liftTarget, simulateQ_id']

theorem simulateQ_prfLazy_prob {α : Type} (p : ProbComp α) :
    simulateQ prfLazy (liftM p : OracleComp xpSpec α) =
      (liftM (liftM p : OracleComp xSpec α) : StateT prfSpec.QueryCache (OracleComp xSpec) α) :=
  simulateQ_prfLazy_liftM (liftM p)

theorem idealPX_liftMP {α : Type} (x : OracleComp xSpec α) :
    idealPX (liftMP x) = lift2 x := by
  rw [idealPX, liftMP, mapHom_liftM]
  exact congrArg _ (simulateQ_prfLazy_liftM x)

theorem idealPX_lazyP (t : Node × Address) : idealPX (lazyP t) = lazy2 t := by
  apply StateT.ext
  intro s
  cases h : s t with
  | some u => simp [idealPX, lazyP, lazy2, h]
  | none =>
    simp [idealPX, lazyP, lazy2, h, simulateQ_prfLazy_prob]
    apply StateT.ext
    intro c
    rw [run_liftM_prob]
    simp

theorem idealPX_prfQ (input : PrfInput) :
    idealPX (liftM (prfQ input)) = (liftM (lazyPrf input) : M2 _) := by
  rw [idealPX, mapHom_liftM]
  refine congrArg _ ?_
  change simulateQ prfLazy (liftM (xpSpec.query (.inr input))) = _
  rw [simulateQ_spec_query, prfLazy, QueryImpl.add_apply_inr]

theorem idealPX_hashes (Hx : Hashes (OracleComp xSpec)) :
    (hashesP Hx).map idealPX = hashes2X Hx := by
  simp only [Hashes.map, hashesP, hashes2X]
  exact congrArg Hashes.mk (funext fun p => idealPX_liftMP _)

/-- The game of `game2X` from the public seed. -/
def body2 (mode : Mode) (A : Security.Compression.Adversary) (S : Node) : M2 Bool :=
  Run.win <$> seedsRunC ⟨fun t => lift2 (unifX t)⟩ ⟨fun x => lift2 (compX x)⟩
    (hashes2X hashesC)
    (routedM (hashes2X hashesX) S (fun A => lazy2 (S, A)) fun _ input =>
      liftM (lazyPrf input)) A
    { mode, S, skSeed := zeroNode, skPrf := zeroNode }

/-- **With the values keyed by SK.prf lazily sampled, the program is the game of `game2X`.** -/
theorem idealPX_prfBody (mode : Mode) (A : Security.Compression.Adversary) (S : Node) :
    idealPX (prfBody mode A S) = body2 mode A S := by
  rw [prfBody, body2, MonadHom.mmap_map, map_seedsRunC, routedM_map, idealPX_hashes,
    idealPX_hashes]
  simp only [idealPX_liftMP, idealPX_lazyP, idealPX_prfQ]

/-- **The ideal end of the hop for SK.prf**: G2, after an honest hash under the public seed. -/
def game2P (mode : Mode) (A : Security.Compression.Adversary) : OracleComp xSpec Bool := do
  let S ← liftM ($ᵗ Node : ProbComp Node)
  let _ ← probe S
  ((idealPX (prfBody mode A S)).run' ∅).run' ∅

/-- `game2X` samples the public seed first. -/
theorem game2X_eq (mode : Mode) (A : Security.Compression.Adversary) :
    game2X mode A = (liftM ($ᵗ Node : ProbComp Node) : OracleComp xSpec Node) >>= fun S =>
      ((body2 mode A S).run' ∅).run' ∅ := by
  simp only [game2X, body2, lift2, StateT.run'_liftM_bind]

/-- Under the table `g`, `game2P` is G2 of T6-B at the hash family of `g`. -/
theorem simulateQ_evalAt_game2P (g : Table) (mode : Mode) (A : Security.Compression.Adversary) :
    simulateQ (evalAt g) (game2P mode A) = game2 (hashesAt g) mode (stdAdv g A) := by
  rw [← simulateQ_evalAt_game2X, game2X_eq, game2P]
  simp only [simulateQ_bind, simulateQ_evalAt_probe, pure_bind, idealPX_prfBody]

/-- **The average of G2 over the tables** is the probability that `game2P` returns `true` with a
lazily sampled compression function. -/
theorem avg_game2P (mode : Mode) (A : Security.Compression.Adversary) :
    avg (fun g => prTrue (game2 (hashesAt g) mode (stdAdv g A))) =
      prTrue ((simulateQ implR (game2P mode A)).run' ∅) := by
  rw [prTrue, ← avg_evalAt]
  exact avg_congr fun g => by rw [prTrue, simulateQ_evalAt_game2P]

/-- **The hop for SK.prf as a statement about its two ends with a compression oracle.** -/
theorem hop_prf_of_ends {mode : Mode} {A : Security.Compression.Adversary} {ε : ℝ≥0∞}
    (h : prTrue ((simulateQ implR (game1S mode A)).run' ∅) ≤
      prTrue ((simulateQ implR (game2P mode A)).run' ∅) + ε) :
    avg (fun g => prTrue ((prfPrf (hashesAt g)).prfRealExperiment
        (redPrf (hashesAt g) mode (stdAdv g A)))) ≤
      avg (fun g => prTrue (PRFScheme.prfIdealExperiment
        (redPrf (hashesAt g) mode (stdAdv g A)))) + ε := by
  have e1 : avg (fun g => prTrue ((prfPrf (hashesAt g)).prfRealExperiment
      (redPrf (hashesAt g) mode (stdAdv g A)))) =
      prTrue ((simulateQ implR (game1S mode A)).run' ∅) := by
    rw [← avg_game1S]
    exact avg_congr fun g => by
      rw [prTrue, prTrue, (prfRealExperiment_redPrf _ mode _).prEvent_eq (· = true)]
  have e2 : avg (fun g => prTrue (PRFScheme.prfIdealExperiment
      (redPrf (hashesAt g) mode (stdAdv g A)))) =
      prTrue ((simulateQ implR (game2P mode A)).run' ∅) := by
    rw [← avg_game2P]
    exact avg_congr fun g => by rw [prfIdealExperiment_redPrf]
  rw [e1, e2]
  exact h

end BonsaiProof.Compression
