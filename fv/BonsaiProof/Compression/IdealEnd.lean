import BonsaiProof.Compression.ProofGames

/-!
# The experiment of the simulated adversary as a run of `sem progI`

- `run_sem_embH`: an honest computation runs under `sem progI` as under the lazily sampled hash
  oracle.
- `map_run_innerImpl_eq`, `map_run_adversary_eq`: a step of the simulator and the adversary
  against the simulator, with the simulator's table inside the adversary, are their runs against
  one lazily sampled table of `tapeSpec`.
- `advantage_eq_progI`: the advantage of the simulated adversary in the idealized experiment is
  the probability that `xExp` wins under `sem progI`, from the core at the start and the empty
  table.
-/

open OracleSpec OracleComp ENNReal

namespace BonsaiProof.Compression

open BonsaiSpec BonsaiSpec.Scheme BonsaiSpec.Concrete.Blake2 BonsaiSpec.Security
  BonsaiSpec.Security.Compression BonsaiProof.ROM
open BonsaiSpec.Concrete.Blake2.Word (w ofNat toUInt8 wordLE)

section Generic

variable {ι : Type} {spec : OracleSpec ι} {σ τ ρ ω : Type} [EmptyCollection ω] [Append ω]
  [LawfulAppend ω]

/-- **Two handlers that agree at every query agree on every program.** The first runs in
`StateT σ (WriterT ω (StateT τ ProbComp))`, the second in `WriterT ω (StateT ρ ProbComp)`. If one
query of the first from the states `s` and `c`, with its final states mapped by `φ`, is the query
of the second from `φ s c`, then so is the run of every program. -/
theorem run_simulateQ_writer_relate
    (impl₁ : QueryImpl spec (StateT σ (WriterT ω (StateT τ ProbComp))))
    (impl₂ : QueryImpl spec (WriterT ω (StateT ρ ProbComp))) (φ : σ → τ → ρ)
    (h : ∀ t s c, (fun z => ((z.1.1.1, z.1.2), φ z.1.1.2 z.2)) <$>
      (((impl₁ t).run s).run).run c = ((impl₂ t).run).run (φ s c))
    {α : Type} (oa : OracleComp spec α) (s : σ) (c : τ) :
    (fun z => ((z.1.1.1, z.1.2), φ z.1.1.2 z.2)) <$>
      (((simulateQ impl₁ oa).run s).run).run c = ((simulateQ impl₂ oa).run).run (φ s c) := by
  induction oa using OracleComp.inductionOn generalizing s c with
  | pure x => simp
  | query_bind t k ih =>
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query,
      OracleQuery.cont_query, id_map, StateT.run_bind, WriterT.run_bind', map_bind]
    rw [← h t s c, bind_map_left]
    refine bind_congr fun a => ?_
    rw [StateT.run_map, StateT.run_map]
    change _ = _ <$> (simulateQ impl₂ (k a.1.1.1)).run.run (φ a.1.1.2 a.2)
    rw [← ih a.1.1.1 a.1.1.2 a.2, Functor.map_map, Functor.map_map]
    rfl

/-- `run_simulateQ_writer_relate` for a second handler in `StateT ρ ProbComp`: if every query of
the first handler logs nothing and is the query of the second up to `φ`, then so is the run of
every program. -/
theorem run_simulateQ_writer_relate_nil
    (impl₁ : QueryImpl spec (StateT σ (WriterT ω (StateT τ ProbComp))))
    (impl₂ : QueryImpl spec (StateT ρ ProbComp)) (φ : σ → τ → ρ)
    (h : ∀ t s c, (fun z => ((z.1.1.1, z.1.2), φ z.1.1.2 z.2)) <$>
      (((impl₁ t).run s).run).run c = (fun z => ((z.1, ∅), z.2)) <$> (impl₂ t).run (φ s c))
    {α : Type} (oa : OracleComp spec α) (s : σ) (c : τ) :
    (fun z => ((z.1.1.1, z.1.2), φ z.1.1.2 z.2)) <$>
      (((simulateQ impl₁ oa).run s).run).run c =
        (fun z => ((z.1, ∅), z.2)) <$> (simulateQ impl₂ oa).run (φ s c) := by
  induction oa using OracleComp.inductionOn generalizing s c with
  | pure x => simp
  | query_bind t k ih =>
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query,
      OracleQuery.cont_query, id_map, StateT.run_bind, WriterT.run_bind', map_bind]
    calc _ = ((fun z => ((z.1.1.1, z.1.2), φ z.1.1.2 z.2)) <$> (((impl₁ t).run s).run).run c)
          >>= fun b => Prod.map (Prod.map id (b.1.2 ++ ·)) id <$>
            ((fun z => ((z.1, ∅), z.2)) <$> (simulateQ impl₂ (k b.1.1)).run b.2) := by
          rw [bind_map_left]
          refine bind_congr fun a => ?_
          rw [← ih a.1.1.1 a.1.1.2 a.2, StateT.run_map, Functor.map_map, Functor.map_map]
          rfl
      _ = _ := by
          rw [h, bind_map_left]
          refine bind_congr fun a => ?_
          simp [Functor.map_map]

end Generic

/-- The table of `tapeSpec` from a table of the hash oracles and a table of the simulator. -/
abbrev joinTape (hc : Oracle.hashSpec.QueryCache) (ic : innerSpec.QueryCache) :
    tapeSpec.QueryCache :=
  QueryCache.addEquiv Oracle.hashSpec innerSpec (hc, ic)

/-- One query of an honest computation: the lazily sampled hash oracle from the table `hc` is
`sem progI` after `embH` from the core `st` and the table of `tapeSpec` with hash part `hc`. -/
theorem honest_query_map_eq (st : SimCore) (ic : innerSpec.QueryCache) (t : Games.gameSpec.Domain)
    (hc : Oracle.hashSpec.QueryCache) :
    Prod.map id (fun hc => (st, joinTape hc ic)) <$> (Oracle.hashSpec.romImpl t).run hc =
      ((sem progI ∘ₛ embH) t).run (st, joinTape hc ic) := by
  rcases t with n | p
  · rw [roSim.run_apply_inl]
    simp [embH, sem]
  · rw [romImpl_apply_inr]
    simp only [QueryImpl.compose, embH, honQ, sem, progI, tFin,
      simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map, StateT.run_mk]
    rcases hp : hc p with _ | u
    · simp [hp, QueryCache.addEquiv_cacheQuery_inl]
    · simp [hp]

/-- An honest computation runs under `sem progI` as under the lazily sampled hash oracle: the core
does not change, and the simulator's part of the table does not change. -/
theorem run_sem_embH {β : Type} (oc : OracleComp Games.gameSpec β) (st : SimCore)
    (hc : Oracle.hashSpec.QueryCache) (ic : innerSpec.QueryCache) :
    (simulateQ (sem progI) (simulateQ embH oc)).run (st, joinTape hc ic) =
      (fun z => (z.1, (st, joinTape z.2 ic))) <$>
        (simulateQ Oracle.hashSpec.romImpl oc).run hc := by
  rw [← QueryImpl.simulateQ_compose]
  exact (map_run_simulateQ_eq_of_query_map_eq _ _ (fun hc => (st, joinTape hc ic))
    (honest_query_map_eq st ic) oc hc).symm

/-- The log of the signing oracle. -/
abbrev SignLog := QueryLog Games.signSpec

/-- The oracles of the simulated adversary in the experiment of the idealized model, with its
hash queries and uniform sampling answered by the lazily sampled hash oracle, and the signing
oracle of `sk` logged. -/
noncomputable def loggedRom (sk : SecretKey) :
    QueryImpl advSpecH (WriterT SignLog (StateT Oracle.hashSpec.QueryCache ProbComp)) :=
  Oracle.hashSpec.romImpl.writerTMapBase
    (Games.gameSpec.passthrough + (Games.signingOracle sk).withLogging)

/-- `innerImpl` followed by `loggedRom`, as one handler of `tapeSpec`. -/
noncomputable def innerLogged (sk : SecretKey) : QueryImpl tapeSpec
    (StateT innerSpec.QueryCache (WriterT SignLog (StateT Oracle.hashSpec.QueryCache ProbComp))) :=
  ⟨fun t => StateT.mk fun ic => simulateQ (loggedRom sk) ((innerImpl t).run ic)⟩

/-- A lifted sampling of the simulated adversary samples, logs nothing and leaves the hash table
unchanged. -/
theorem run_loggedRom_liftM (sk : SecretKey) {β : Type} (X : ProbComp β)
    (hc : Oracle.hashSpec.QueryCache) :
    ((simulateQ (loggedRom sk) (liftM X : OracleComp advSpecH β)).run).run hc =
      (fun b => ((b, (∅ : SignLog)), hc)) <$> X := by
  induction X using OracleComp.inductionOn generalizing hc with
  | pure x => simp
  | query_bind n k ih =>
    have hq : (liftM (liftM (unifSpec.query n) : ProbComp _) : OracleComp advSpecH _) =
        liftM (advSpecH.query (.inl (.inl n))) := rfl
    simp only [liftM_bind, simulateQ_bind, hq, simulateQ_query]
    have hu : ((unifFwdImpl Oracle.hashSpec) n).run hc =
        (fun u => (u, hc)) <$> (unifSpec.query n : ProbComp _) :=
      roSim.run_apply_inl (ro := Oracle.hashSpec.randomOracle) n hc
    simp only [loggedRom] at ih
    simp [loggedRom, hu]
    exact bind_congr fun a => ih a hc

/-- One query of a step of the simulator: a hash query goes to the hash part of the table, an
entry of the simulator's own randomness to its part, and nothing is logged. -/
theorem inner_query_map_eq (sk : SecretKey) (t : tapeSpec.Domain) (ic : innerSpec.QueryCache)
    (hc : Oracle.hashSpec.QueryCache) :
    (fun z => ((z.1.1.1, z.1.2), joinTape z.2 z.1.1.2)) <$>
      (((innerLogged sk t).run ic).run).run hc =
        (fun z => ((z.1, (∅ : SignLog)), z.2)) <$>
          (tapeSpec.randomOracle t).run (joinTape hc ic) := by
  rcases t with p | t
  · simp [innerLogged, innerImpl, loggedRom, hashQ]
    rcases hc p with _ | u
    · simp [QueryCache.addEquiv_cacheQuery_inl]
    · simp
  · simp only [innerLogged, innerImpl]
    rcases hp : ic t with _ | u
    · simp [hp, QueryCache.addEquiv_cacheQuery_inr, StateT.run_bind, run_loggedRom_liftM]
    · simp [hp]

/-- **A step of the simulator.** A program over `tapeSpec`, run against `innerImpl` from the
simulator's table `ic` and then against the hash oracle from `hc` with the logged signing oracle,
is its run against the lazily sampled table of `tapeSpec` from the join of `hc` and `ic`, and it
logs nothing. -/
theorem map_run_innerImpl_eq (sk : SecretKey) {β : Type} (P : OracleComp tapeSpec β)
    (ic : innerSpec.QueryCache) (hc : Oracle.hashSpec.QueryCache) :
    (fun z => ((z.1.1.1, z.1.2), joinTape z.2 z.1.1.2)) <$>
      ((simulateQ (loggedRom sk) ((simulateQ innerImpl P).run ic)).run).run hc =
        (fun z => ((z.1, (∅ : SignLog)), z.2)) <$>
          (simulateQ tapeSpec.randomOracle P).run (joinTape hc ic) := by
  rw [simulateQ_StateT_compose innerImpl (loggedRom sk) (innerLogged sk) (fun _ _ => rfl)]
  exact run_simulateQ_writer_relate_nil (innerLogged sk) _ (fun ic hc => joinTape hc ic)
    (inner_query_map_eq sk)
    P ic hc

/-- The simulated adversary's oracles in the experiment of the idealized model, as one handler:
`simImpl` followed by `loggedRom`. -/
noncomputable def advLogged (sk : SecretKey) : QueryImpl advSpecC
    (StateT SimState (WriterT SignLog (StateT Oracle.hashSpec.QueryCache ProbComp))) :=
  ⟨fun t => StateT.mk fun s => simulateQ (loggedRom sk) ((simImpl t).run s)⟩

/-- The adversary's oracles in `xBody` under `sem progI`, as one handler. -/
noncomputable def advTape (sk : SecretKey) : QueryImpl advSpecC
    (WriterT SignLog (StateT (SimCore × tapeSpec.QueryCache) ProbComp)) :=
  (sem progI).writerTMapBase ((xSpec.passthrough + (signX sk).withLogging) ∘ₛ advX)

/-- One query of the compression adversary: under `advLogged` from the simulator's state `s` and
the hash table `hc`, and under `advTape` from the core of `s` and the join of the tables, with
the same log. -/
theorem adversary_query_map_eq (sk : SecretKey) (t : advSpecC.Domain) (s : SimState)
    (hc : Oracle.hashSpec.QueryCache) :
    (fun z => ((z.1.1.1, z.1.2), (z.1.1.2.1, joinTape z.2 z.1.1.2.2))) <$>
      (((advLogged sk t).run s).run).run hc = ((advTape sk t).run).run (s.1, joinTape hc s.2) := by
  rcases t with (n | x) | M
  · have hu : ((unifFwdImpl Oracle.hashSpec) n).run hc =
        (fun u => (u, hc)) <$> (unifSpec.query n : ProbComp _) :=
      roSim.run_apply_inl (ro := Oracle.hashSpec.randomOracle) n hc
    simp [advLogged, advTape, simImpl, loggedRom, advX, sem, hu]
  · have key := congrArg (fun y => (fun z : ((x.Out × SimCore) × SignLog) ×
        tapeSpec.QueryCache => ((z.1.1.1, z.1.2), z.1.1.2, z.2)) <$> y)
      (map_run_innerImpl_eq sk ((simStep x).run s.1) s.2 hc)
    simp only [Functor.map_map] at key
    simp [advLogged, advTape, simImpl, advX, sem, progI]
    exact key
  · simp [advLogged, advTape, simImpl, loggedRom, advX, signX, run_sem_embH, Functor.map_map]

/-- **The adversary.** The compression adversary against `simImpl` from the state `s`, with the
logged signing oracle and the lazily sampled hash oracle from `hc`, is the adversary of `xBody`
under `sem progI` from the core of `s` and the join of the tables: same output, same log, and
the final states correspond. -/
theorem map_run_adversary_eq (sk : SecretKey) {α : Type} (oa : OracleComp advSpecC α) (s : SimState)
    (hc : Oracle.hashSpec.QueryCache) :
    (fun z => ((z.1.1.1, z.1.2), (z.1.1.2.1, joinTape z.2 z.1.1.2.2))) <$>
      (simulateQ Oracle.hashSpec.romImpl
        (runWithLoggedOracle (Games.signingOracle sk) ((simulateQ simImpl oa).run s))).run hc =
      (simulateQ (sem progI) (runWithLoggedOracle (signX sk) (simulateQ advX oa))).run
        (s.1, joinTape hc s.2) := by
  rw [runWithLoggedOracle_def, runWithLoggedOracle_def, ← QueryImpl.simulateQ_compose,
    QueryImpl.simulateQ_writerTMapBase_run, QueryImpl.simulateQ_writerTMapBase_run]
  change _ <$> ((simulateQ (loggedRom sk) ((simulateQ simImpl oa).run s)).run).run hc =
    ((simulateQ (advTape sk) oa).run).run (s.1, joinTape hc s.2)
  rw [simulateQ_StateT_compose simImpl (loggedRom sk) (advLogged sk) (fun _ _ => rfl)]
  exact run_simulateQ_writer_relate (advLogged sk) (advTape sk) (fun s hc => (s.1, joinTape hc s.2))
    (adversary_query_map_eq sk) oa s hc

/-- The adversary of the idealized experiment followed by an honest continuation, from the
simulator's state `(st, ic)` and the hash table `hc`, has the output of the adversary of `xBody`
followed by the continuation under `sem progI`, from `st` and the join of the tables. -/
theorem run'_adversary_eq (sk : SecretKey) {α β : Type} (oa : OracleComp advSpecC α)
    (cont : α × SignLog → OracleComp Games.gameSpec β) (st : SimCore)
    (ic : innerSpec.QueryCache) (hc : Oracle.hashSpec.QueryCache) :
    (simulateQ Oracle.hashSpec.romImpl
      (runWithLoggedOracle (Games.signingOracle sk) ((simulateQ simImpl oa).run' (st, ic)) >>=
        cont)).run' hc =
      (simulateQ (sem progI) (runWithLoggedOracle (signX sk) (simulateQ advX oa) >>=
        fun z => simulateQ embH (cont z))).run' (st, joinTape hc ic) := by
  have h := map_run_adversary_eq sk oa (st, ic) hc
  have hm : runWithLoggedOracle (Games.signingOracle sk)
      ((fun x => x.1) <$> (simulateQ simImpl oa).run (st, ic)) =
      Prod.map (fun x => x.1) id <$> runWithLoggedOracle (Games.signingOracle sk)
        ((simulateQ simImpl oa).run (st, ic)) := by
    rw [runWithLoggedOracle_def, runWithLoggedOracle_def, simulateQ_map, WriterT.run_map']
  simp only [simulateQ_bind, StateT.run'_eq, StateT.run_bind, map_bind, hm, simulateQ_map,
    StateT.run_map]
  rw [← h, bind_map_left, bind_map_left]
  refine bind_congr fun z => ?_
  simp [run_sem_embH, Functor.map_map]
  rfl

/-- A run with the logged signing oracle that starts with a lifted sampling, in the lazily
sampled hash oracle, starts with the sampling. -/
theorem run_runWithLoggedOracle_liftM_bind (sk : SecretKey) {β γ : Type} (X : ProbComp β)
    (f : β → OracleComp advSpecH γ) (hc : Oracle.hashSpec.QueryCache) :
    (simulateQ Oracle.hashSpec.romImpl
      (runWithLoggedOracle (Games.signingOracle sk) (liftM X >>= f))).run hc =
      X >>= fun x => (simulateQ Oracle.hashSpec.romImpl
        (runWithLoggedOracle (Games.signingOracle sk) (f x))).run hc := by
  simp only [runWithLoggedOracle_def, QueryImpl.simulateQ_writerTMapBase_run]
  change ((simulateQ (loggedRom sk) (liftM X >>= f)).run).run hc =
    X >>= fun x => ((simulateQ (loggedRom sk) (f x)).run).run hc
  rw [simulateQ_bind, WriterT.run_bind', StateT.run_bind, run_loggedRom_liftM, bind_map_left]
  refine bind_congr fun x => ?_
  change ((Prod.map id fun y => (∅ : SignLog) ++ y) <$>
    (simulateQ (loggedRom sk) (f x)).run).run hc = _
  simp only [LawfulAppend.empty_append]
  exact congrArg (StateT.run · hc) (id_map _)

/-- Key generation returns a key whose public seed is the seed it is given. -/
theorem map_withSeed_keyGen {m : Type → Type} [Monad m] [LawfulMonad m] (H : Hashes m)
    (K : Vector UInt8 40) (S : Node) (mode : Mode) :
    (fun sk => ({ sk with S := S } : SecretKey)) <$> keyGen H ⟨K⟩ S mode = keyGen H ⟨K⟩ S mode := by
  simp [keyGen]

/-- A run in the lazily sampled hash oracle that starts with a lifted sampling starts with the
sampling and leaves the table unchanged. -/
theorem run'_hashRom_liftM_bind {α β : Type} (p : ProbComp β)
    (f : β → OracleComp Games.gameSpec α) (c : Oracle.hashSpec.QueryCache) :
    (simulateQ Oracle.hashSpec.romImpl (liftM p >>= f)).run' c =
      p >>= fun x => (simulateQ Oracle.hashSpec.romImpl (f x)).run' c := by
  simp [simulateQ_bind, StateT.run'_eq, StateT.run_bind, OracleSpec.simulateQ_romImpl_liftM_run]

/-- The verification of the adversary's output under `pk`, and the freshness check against the
log of the signing oracle. -/
def verifyFresh (pk : Bytes) (z : (Bytes × Bytes × Bytes) × SignLog) :
    OracleComp Games.gameSpec Bool := do
  let valid ← verify Hashes.oracle pk z.1.1 z.1.2.1 z.1.2.2
  return valid && !z.2.wasQueried (z.1.1, z.1.2.1)

/-- `xBody` as the adversary of the proof followed by `verifyFresh` with its hash queries
embedded. -/
theorem xBody_eq_bind (A : Security.Compression.Adversary) (sk : SecretKey) :
    xBody A sk = runWithLoggedOracle (signX sk) (simulateQ advX (A.main sk.publicKey.encode)) >>=
      fun z => simulateQ embH (verifyFresh sk.publicKey.encode z) := by
  simp [xBody, verifyFresh]

/-- The rest of the idealized experiment for the simulated adversary, after key generation with
key `sk` and hash table `hc`: `xBody` under `sem progI` from the core at the start and the table
with hash part `hc`. -/
theorem run'_simAdversary_eq (A : Security.Compression.Adversary) (sk : SecretKey)
    (hc : Oracle.hashSpec.QueryCache) :
    (simulateQ Oracle.hashSpec.romImpl
      (runWithLoggedOracle (Games.signingOracle sk) ((simAdversary A).main sk.publicKey.encode)
        >>= verifyFresh sk.publicKey.encode)).run' hc =
      (simulateQ (sem progI) (xBody A sk)).run' (core₀, joinTape hc ∅) := by
  simp only [simAdversary]
  rw [run'_adversary_eq, xBody_eq_bind]

/-- **The experiment of the simulated adversary as a run of `sem progI`.** The advantage of the
simulated adversary in the idealized experiment is the probability that `xExp` wins under
`sem progI`, from the core of the simulator at the start and the empty table. -/
theorem advantage_eq_progI (mode : Mode) (A : Security.Compression.Adversary) :
    Games.advantage mode (simAdversary A) = Pr{let win ← (do
      let K ← $ᵗ Vector UInt8 40
      let S ← $ᵗ Node
      (simulateQ (sem progI) (xExp mode A K S)).run' (core₀, ∅) :
        ProbComp Bool)}[win = true] := by
  unfold Games.advantage Games.experiment
  refine EvalDistEq.prEvent_eq ?_ _
  rw [run'_hashRom_liftM_bind]
  refine EvalDistEq.bind_right _ fun K => ?_
  rw [run'_hashRom_liftM_bind]
  refine EvalDistEq.bind_right _ fun S => ?_
  show (simulateQ Oracle.hashSpec.romImpl (keyGen Hashes.oracle ⟨K⟩ S mode >>= fun sk =>
      runWithLoggedOracle (Games.signingOracle sk) ((simAdversary A).main sk.publicKey.encode)
        >>= verifyFresh sk.publicKey.encode)).run' ∅ =ᵈ _
  rw [← map_withSeed_keyGen Hashes.oracle K S mode, bind_map_left, run'_simulateQ_bind]
  simp only [run'_simAdversary_eq]
  rw [xExp, show (∅ : tapeSpec.QueryCache) = joinTape ∅ ∅ from QueryCache.addEquiv_empty.symm,
    run'_simulateQ_bind, run_sem_embH, bind_map_left]

end BonsaiProof.Compression
