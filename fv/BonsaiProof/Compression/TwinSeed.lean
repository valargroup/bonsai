import BonsaiProof.Compression.TwinBudget

/-!
# The two ends of the hop for SK.seed with a compression oracle

The real and the ideal game of the hop for SK.seed as two runs of one program with a compression
oracle. The program `seedBody` makes the one-time and FORS secrets of the key queries by their
address (`secN`). The real end answers them by F of SK.seed with honest hash queries
(`secReal`), the ideal end by a lazily sampled function of the address (`secLazy`). Both ends
first make one honest hash under the public seed (`probe`), so that the chaining value after
the seed block is in the table before the game. Under a table this hash is a discarded value,
and the two ends are G0 and G1 of T6-B.

- `seedBody`, `secReal`, `secLazy`, `probe`, `game0S`, `game1S`: the program and its two ends.
- `simulateQ_evalAt_game0S`, `simulateQ_evalAt_game1S`, `avg_game0S`, `avg_game1S`: under the
  table `g` the ends are G0 and G1 at the hash family of `g`, and so are their averages.
- `hop_seed_of_ends`: the hop `Hops.seed` follows from an inequality between `game0S` and
  `game1S` with a lazily sampled compression function.
- `simulateQ_secLazy_seedBody`, `isQueryBoundP_game1S`: the ideal end makes at most as many
  compression queries outside honest hashes as the adversary costs.
-/

open OracleSpec OracleComp ENNReal

namespace BonsaiProof.Compression

open BonsaiSpec BonsaiSpec.Scheme BonsaiSpec.Security BonsaiSpec.Security.Notions
  BonsaiProof.Scheme BonsaiProof.StandardModel

/-- The addresses of the one-time and FORS secrets. -/
abbrev SecAddr : Type := {A : Address // IsSecretAddr A}

/-- The one-time and FORS secrets of a key, by their address. -/
abbrev secN : OracleSpec SecAddr := SecAddr →ₒ Node

/-- The oracles of the proof and the secrets of a key. -/
abbrev xhSpec := xSpec + secN

/-- A computation over the oracles of the proof, among the secrets of a key. -/
def liftH : OracleComp xSpec →ᵐ OracleComp xhSpec := MonadHom.ofLift _ _

/-- The secret at an address, as a query. At an address of another type, which the signer does
not ask for, it is the zero node. -/
def secQ (A : Address) : OracleComp xhSpec Node :=
  if h : IsSecretAddr A then liftM (xhSpec.query (.inr ⟨A, h⟩)) else pure zeroNode

theorem secQ_of_secret (A : Address) (hA : IsSecretAddr A) :
    secQ A = liftM (xhSpec.query (.inr ⟨A, hA⟩)) := by
  unfold secQ
  split
  · rfl
  · contradiction

section Congr

variable {m : Type → Type} [Monad m]

omit [Monad m] in
/-- The routed hash family reads the secrets at addresses of type 5 and 6 only. -/
theorem routedM_congr (Hm : Hashes m) (S : Node) {sec sec' : Address → m Node}
    (h : ∀ A, IsSecretAddr A → sec A = sec' A) (k20 : Node → PrfInput → m (Vector UInt8 64)) :
    routedM Hm S sec k20 = routedM Hm S sec' k20 := by
  simp only [routedM]
  refine congrArg Hashes.mk (funext fun point => ?_)
  cases point with
  | blake2s person input =>
    dsimp only
    cases hs : secretCall S (Point.blake2s person input) with
    | none => rfl
    | some AX => exact h AX.1 (eq_of_secretCall (X := AX.2) hs).2
  | _ => rfl

end Congr

/-- **The game from the public seed and SK.prf, with the secrets of the key as queries.** The
signer hashes by honest hash queries, with F at an address of type 5 or 6 answered by the secret
at the address; the adversary and the final verification query compressions. -/
def seedBody (mode : Mode) (A : Security.Compression.Adversary) (S skPrf : Node) :
    OracleComp xhSpec Bool :=
  Run.win <$> seedsRunC ⟨fun t => liftH (unifX t)⟩ ⟨fun x => liftH (compX x)⟩
    (hashesC.map liftH) (routedM (hashesX.map liftH) S secQ (key20M (hashesX.map liftH))) A
    { mode, S, skSeed := zeroNode, skPrf }

/-- The secrets of the key as F of SK.seed `k`, by honest hash queries. -/
def secReal (S k : Node) : QueryImpl xhSpec (OracleComp xSpec) :=
  QueryImpl.id' xSpec + (⟨fun A => hashesX.F S A.1 k⟩ : QueryImpl secN (OracleComp xSpec))

/-- The secrets of the key as a lazily sampled function of the address. -/
def secLazy (S : Node) : QueryImpl xhSpec M1 :=
  (QueryImpl.id' xSpec).liftTarget M1 + (⟨fun A => lazy1 (S, A.1)⟩ : QueryImpl secN M1)

/-- The address of the honest hash that the two ends make first. -/
def probeAddr : Address := ⟨0, 0, .tree, 0, 0, 0⟩

/-- An honest hash under the public seed: H at `probeAddr`. It puts the chaining value after the
seed block of `S` in the table. -/
def probe (S : Node) : OracleComp xSpec Node := hashesX.H S probeAddr zeroNode zeroNode

/-- **The real end of the hop for SK.seed**: G0 with the secrets of the key as F of SK.seed,
after an honest hash under the public seed. SK.seed is sampled after that hash. -/
def game0S (mode : Mode) (A : Security.Compression.Adversary) : OracleComp xSpec Bool := do
  let S ← liftM ($ᵗ Node : ProbComp Node)
  let skPrf ← liftM ($ᵗ Node : ProbComp Node)
  let _ ← probe S
  let k ← liftM ($ᵗ Node : ProbComp Node)
  simulateQ (secReal S k) (seedBody mode A S skPrf)

/-- **The ideal end of the hop for SK.seed**: G1, after an honest hash under the public seed. -/
def game1S (mode : Mode) (A : Security.Compression.Adversary) : OracleComp xSpec Bool := do
  let S ← liftM ($ᵗ Node : ProbComp Node)
  let skPrf ← liftM ($ᵗ Node : ProbComp Node)
  let _ ← probe S
  (simulateQ (secLazy S) (seedBody mode A S skPrf)).run' ∅

/-! ## Under a table -/

section Table

variable (g : Table)

theorem simulateQ_evalAt_probe (S : Node) :
    simulateQ (evalAt g) (probe S) = pure ((hashesAt g).H S probeAddr zeroNode zeroNode).run := by
  have h := map_H (simulateQ' (evalAt g)) hashesX S probeAddr zeroNode zeroNode
  rw [map_hashesX] at h
  exact h

/-- The handler of a table after the real secrets. -/
def realHom (S k : Node) : OracleComp xhSpec →ᵐ ProbComp := simulateQ' (evalAt g ∘ₛ secReal S k)

theorem realHom_liftH (S k : Node) {α : Type} (x : OracleComp xSpec α) :
    realHom g S k (liftH x) = simulateQ (evalAt g) x := by
  change simulateQ (evalAt g ∘ₛ secReal S k) (liftM x) = _
  rw [QueryImpl.simulateQ_compose, secReal, QueryImpl.simulateQ_add_liftM_left, simulateQ_id']

theorem realHom_hashes (S k : Node) {Hx : Hashes (OracleComp xSpec)}
    (h : Hx.map (simulateQ' (evalAt g)) = lifted (hashesAt g)) :
    (Hx.map liftH).map (realHom g S k) = lifted (hashesAt g) := by
  rw [← h]
  simp only [Hashes.map]
  exact congrArg Hashes.mk (funext fun p => realHom_liftH g S k _)

theorem realHom_secQ (S k : Node) (A : Address) (hA : IsSecretAddr A) :
    realHom g S k (secQ A) = pure ((hashesAt g).F S A k).run := by
  rw [secQ_of_secret A hA]
  change simulateQ (evalAt g ∘ₛ secReal S k) (liftM (xhSpec.query (.inr ⟨A, hA⟩))) = _
  rw [simulateQ_spec_query, QueryImpl.apply_compose]
  have h := map_F (simulateQ' (evalAt g)) hashesX S A k
  rw [map_hashesX] at h
  exact h

/-- Under the table `g`, the game with the secrets as F of SK.seed is the game of G0. -/
theorem simulateQ_evalAt_secReal (mode : Mode) (A : Security.Compression.Adversary)
    (S k skPrf : Node) :
    simulateQ (evalAt g) (simulateQ (secReal S k) (seedBody mode A S skPrf)) =
      seedsGame (QueryImpl.id' unifSpec) (hashesAt g) (lifted (hashesAt g)) (stdAdv g A)
        { mode, S, skSeed := k, skPrf } := by
  rw [← QueryImpl.simulateQ_compose]
  change realHom g S k (seedBody mode A S skPrf) = _
  rw [seedBody, MonadHom.mmap_map, map_seedsRunC, routedM_map,
    realHom_hashes g S k (map_hashesC g), realHom_hashes g S k (map_hashesX g),
    routedM_congr _ S (sec' := fun A => pure ((hashesAt g).F S A k).run)
      (fun A hA => realHom_secQ g S k A hA)]
  simp only [realHom_liftH, key20M_map, realHom_hashes g S k (map_hashesX g)]
  rw [show (⟨fun t => simulateQ (evalAt g) (unifX t)⟩ : QueryImpl unifSpec ProbComp) =
      QueryImpl.id' unifSpec from evalAt_unifX g,
    show (⟨fun x => simulateQ (evalAt g) (compX x)⟩ :
      QueryImpl Security.Compression.compSpec ProbComp) = ⟨fun x => pure (g x)⟩
      from evalAt_compX g, key20M_lifted, routedM_lifted, ← seedsRun_stdAdv, ← seedsGame_eq_map]
  exact (sim_routed_seed (hashesAt g) { mode, S, skSeed := k, skPrf } zeroNode).seedsGame_eq _ _ _

/-- Under the table `g`, `game0S` is G0 of T6-B at the hash family of `g`, with SK.seed and
SK.prf sampled in the other order. -/
theorem simulateQ_evalAt_game0S (mode : Mode) (A : Security.Compression.Adversary) :
    simulateQ (evalAt g) (game0S mode A) =ᵈ game0 (hashesAt g) mode (stdAdv g A) := by
  simp only [game0S, game0, simulateQ_bind, simulateQ_evalAt_liftM, simulateQ_evalAt_probe,
    pure_bind, simulateQ_evalAt_secReal]
  exact EvalDistEq.bind_right _ fun S => OracleComp.EvalDistEq.bind_bind_swap _ _ _

/-- The handler of a table under the state of the lazily sampled secrets, after these
secrets. -/
def lazyHom (S : Node) : OracleComp xhSpec →ᵐ StateT secSpec.QueryCache ProbComp :=
  (evalS g secSpec.QueryCache).comp (simulateQ' (secLazy S))

theorem simulateQ_secLazy_liftH (S : Node) {α : Type} (x : OracleComp xSpec α) :
    simulateQ (secLazy S) (liftH x) = (liftM x : M1 α) := by
  change simulateQ (secLazy S) (liftM x) = _
  rw [secLazy, QueryImpl.simulateQ_add_liftM_left, simulateQ_liftTarget, simulateQ_id']

theorem lazyHom_liftH (S : Node) {α : Type} (x : OracleComp xSpec α) :
    lazyHom g S (liftH x) = evalS g secSpec.QueryCache (liftM x) := by
  change evalS g secSpec.QueryCache (simulateQ (secLazy S) (liftH x)) = _
  rw [simulateQ_secLazy_liftH]

theorem lazyHom_hashes (S : Node) {Hx : Hashes (OracleComp xSpec)}
    (h : Hx.map (simulateQ' (evalAt g)) = lifted (hashesAt g)) :
    (Hx.map liftH).map (lazyHom g S) = lifted (hashesAt g) := by
  rw [← evalS_hashes g h]
  simp only [Hashes.map]
  exact congrArg Hashes.mk (funext fun p => lazyHom_liftH g S _)

theorem lazyHom_secQ (S : Node) (A : Address) (hA : IsSecretAddr A) :
    lazyHom g S (secQ A) = secSpec.randomOracle (S, A) := by
  rw [secQ_of_secret A hA]
  change evalS g secSpec.QueryCache
    (simulateQ (secLazy S) (liftM (xhSpec.query (.inr ⟨A, hA⟩)))) = _
  rw [simulateQ_spec_query]
  exact evalS_lazy1 g (S, A)

/-- Under the table `g`, `game1S` is G1 of T6-B at the hash family of `g`. -/
theorem simulateQ_evalAt_game1S (mode : Mode) (A : Security.Compression.Adversary) :
    simulateQ (evalAt g) (game1S mode A) = game1 (hashesAt g) mode (stdAdv g A) := by
  have h1 : ∀ x : M1 Bool, simulateQ (evalAt g) (x.run' ∅) = (evalS g _ x).run' ∅ :=
    fun x => simulateQ_map _ _ _
  simp only [game1S, game1, simulateQ_bind, simulateQ_evalAt_liftM, simulateQ_evalAt_probe,
    pure_bind, StateT.run'_liftM_bind, h1]
  refine bind_congr fun S => bind_congr fun skPrf => ?_
  refine congrArg (fun x : StateT secSpec.QueryCache ProbComp Bool => x.run' ∅) ?_
  change lazyHom g S (seedBody mode A S skPrf) = _
  rw [seedBody, MonadHom.mmap_map, map_seedsRunC, routedM_map,
    lazyHom_hashes g S (map_hashesC g), lazyHom_hashes g S (map_hashesX g),
    routedM_congr _ S (sec' := fun A => secSpec.randomOracle (S, A))
      (fun A hA => lazyHom_secQ g S A hA)]
  simp only [lazyHom_liftH, key20M_map, lazyHom_hashes g S (map_hashesX g)]
  rw [key20M_lifted, routedM_lifted, seedsGame_eq_map, seedsRun_stdAdv]
  exact congrArg₂ (fun u c => Run.win <$> seedsRunC u c _ _ A _) (evalS_unif g) (evalS_comp g)

end Table

/-! ## The averages and the hop -/

/-- **The average of G0 over the tables** is the probability that `game0S` returns `true` with a
lazily sampled compression function. -/
theorem avg_game0S (mode : Mode) (A : Security.Compression.Adversary) :
    avg (fun g => prTrue (game0 (hashesAt g) mode (stdAdv g A))) =
      prTrue ((simulateQ implR (game0S mode A)).run' ∅) := by
  rw [prTrue, ← avg_evalAt]
  exact avg_congr fun g => ((simulateQ_evalAt_game0S g mode A).prEvent_eq (· = true)).symm

/-- **The average of G1 over the tables** is the probability that `game1S` returns `true` with a
lazily sampled compression function. -/
theorem avg_game1S (mode : Mode) (A : Security.Compression.Adversary) :
    avg (fun g => prTrue (game1 (hashesAt g) mode (stdAdv g A))) =
      prTrue ((simulateQ implR (game1S mode A)).run' ∅) := by
  rw [prTrue, ← avg_evalAt]
  exact avg_congr fun g => by rw [prTrue, simulateQ_evalAt_game1S]

/-- **The hop for SK.seed as a statement about its two ends with a compression oracle.** -/
theorem hop_seed_of_ends {mode : Mode} {A : Security.Compression.Adversary} {ε : ℝ≥0∞}
    (h : prTrue ((simulateQ implR (game0S mode A)).run' ∅) ≤
      prTrue ((simulateQ implR (game1S mode A)).run' ∅) + ε) :
    avg (fun g => prTrue ((prfSeed (hashesAt g)).prfRealExperiment
        (redSeed (hashesAt g) mode (stdAdv g A)))) ≤
      avg (fun g => prTrue (PRFScheme.prfIdealExperiment
        (redSeed (hashesAt g) mode (stdAdv g A)))) + ε := by
  have e1 : avg (fun g => prTrue ((prfSeed (hashesAt g)).prfRealExperiment
      (redSeed (hashesAt g) mode (stdAdv g A)))) =
      prTrue ((simulateQ implR (game0S mode A)).run' ∅) := by
    rw [← avg_game0S]
    exact avg_congr fun g => by
      rw [prTrue, prTrue, (prfRealExperiment_redSeed _ mode _).prEvent_eq (· = true)]
  have e2 : avg (fun g => prTrue (PRFScheme.prfIdealExperiment
      (redSeed (hashesAt g) mode (stdAdv g A)))) =
      prTrue ((simulateQ implR (game1S mode A)).run' ∅) := by
    rw [← avg_game1S]
    exact avg_congr fun g => by rw [prfIdealExperiment_redSeed]
  rw [e1, e2]
  exact h

/-! ## The compression queries of the ideal end -/

/-- With the lazily sampled secrets, the game with the secrets as queries is the game of
`game1X`. -/
theorem simulateQ_secLazy_seedBody (mode : Mode) (A : Security.Compression.Adversary)
    (S skPrf : Node) :
    simulateQ (secLazy S) (seedBody mode A S skPrf) =
      Run.win <$> seedsRunC ⟨fun t => liftM (unifX t)⟩ ⟨fun x => liftM (compX x)⟩
        (hashesC.map (MonadHom.ofLift (OracleComp xSpec) M1))
        (routedM (hashesX.map (MonadHom.ofLift (OracleComp xSpec) M1)) S
          (fun A => lazy1 (S, A)) (key20M (hashesX.map (MonadHom.ofLift (OracleComp xSpec) M1))))
        A { mode, S, skSeed := zeroNode, skPrf } := by
  have hH : ∀ Hx : Hashes (OracleComp xSpec), (Hx.map liftH).map (simulateQ' (secLazy S)) =
      Hx.map (MonadHom.ofLift (OracleComp xSpec) M1) := fun Hx => by
    simp only [Hashes.map]
    exact congrArg Hashes.mk (funext fun p => simulateQ_secLazy_liftH S _)
  have hs : ∀ A, IsSecretAddr A → simulateQ (secLazy S) (secQ A) = lazy1 (S, A) :=
    fun A hA => by
      rw [secQ_of_secret A hA]
      exact simulateQ_spec_query _ _
  have hk : (fun key input => simulateQ (secLazy S) (key20M (hashesX.map liftH) key input)) =
      key20M (hashesX.map (MonadHom.ofLift (OracleComp xSpec) M1)) :=
    funext fun key => funext fun input => simulateQ_secLazy_liftH S _
  rw [← simulateQ'_apply, seedBody, MonadHom.mmap_map, map_seedsRunC, routedM_map, hH, hH,
    routedM_congr _ S (sec' := fun A => lazy1 (S, A)) hs]
  simp only [simulateQ_secLazy_liftH]
  rw [hk]

/-- **The compression queries of `game1S`** are at most the cost of the adversary. -/
theorem isQueryBoundP_game1S {A : Security.Compression.Adversary} {q qs : ℕ}
    (hA : A.QueryBound q qs) (mode : Mode) :
    IsQueryBoundP (game1S mode A) (isDirect · = true) q := by
  rw [← direct_iff]
  unfold game1S
  refine direct.zero_bind (direct_liftM _) fun S => ?_
  refine direct.zero_bind (direct_liftM _) fun skPrf => ?_
  refine direct.zero_bind (direct_hashesX _) fun _ => ?_
  rw [simulateQ_secLazy_seedBody]
  exact direct.map _ ((direct.stateT _).map _ (budget_body1 hA mode S skPrf) ∅)

end BonsaiProof.Compression
