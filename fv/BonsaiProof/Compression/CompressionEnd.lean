import BonsaiProof.Compression.DominationBlake2s

/-!
# The compression experiment as a run of `implR`

- `experiment_eq_rhoR`: the compression experiment samples `K` and `S` and runs `xExp` with the
  honest hashes composed from compressions.
- `viewR_empty`: the empty table stands for the empty compression table.
- `advantage_eq_implR`: the advantage in the compression experiment is the probability that
  `xExp` wins under `implR`, from the empty table.
-/

open OracleSpec OracleComp ENNReal

namespace BonsaiProof.Compression

open BonsaiSpec BonsaiSpec.Scheme BonsaiSpec.Concrete.Blake2 BonsaiSpec.Security
  BonsaiSpec.Security.Compression BonsaiProof.ROM
open BonsaiSpec.Concrete.Blake2.Word (w ofNat toUInt8 wordLE)
open BonsaiProof.Scheme BonsaiProof.StandardModel

/-- The hash functions of the handler `rhoR ∘ₛ embH` are the primitives composed from
compressions. -/
theorem ofImpl_hashPart_rhoR_embH :
    Hashes.ofImpl (hashPart (rhoR ∘ₛ embH)) =
      (Hashes.compression : Hashes (OracleComp Security.Compression.gameSpec)) := by
  simp only [Hashes.ofImpl, hashPart, QueryImpl.apply_compose, embH, honQ, simulateQ_spec_query]
  rfl

/-- Key generation from the public seed `S` returns a key whose public seed is `S`. -/
theorem keyGen_with_S {m : Type → Type} [Monad m] [LawfulMonad m] (H : Hashes m)
    (K : Vector UInt8 40) (S : Node) (mode : Mode) :
    keyGen H ⟨K⟩ S mode = (fun sk => { sk with S := S }) <$> keyGen H ⟨K⟩ S mode := by
  simp [keyGen]

/-- A specification function with its hash evaluations as queries to the hash oracles of
`xSpec`, composed from compressions by `rhoR`, is the function with the composed primitives. -/
theorem simulateQ_rhoR_embH {α : Type} {g : (m : Type → Type) → [Monad m] → Hashes m → m α}
    (hg : Natural g) :
    simulateQ rhoR (simulateQ embH (g (OracleComp Games.gameSpec) Hashes.oracle)) =
      g (OracleComp Security.Compression.gameSpec) Hashes.compression := by
  rw [← QueryImpl.simulateQ_compose, hg.simulateQ_oracle, ofImpl_hashPart_rhoR_embH]

/-- The adversary run with the signing oracle `signX` and the oracles `advX`, composed from
compressions by `rhoR`, is the adversary run with the signing oracle of the compression
experiment. -/
theorem simulateQ_rhoR_adversary (sk : SecretKey) {α : Type}
    (oa : OracleComp advSpecC α) :
    simulateQ rhoR (runWithLoggedOracle (signX sk) (simulateQ advX oa)) =
      runWithLoggedOracle (Security.Compression.signingOracle sk) oa := by
  rw [runWithLoggedOracle_def, runWithLoggedOracle_def, ← QueryImpl.simulateQ_compose,
    QueryImpl.simulateQ_writerTMapBase_run]
  congr 2
  ext t : 1
  apply WriterT.ext
  rcases t with (n | x) | M
  · simp [advX, rhoR]
  · simp [advX, rhoR]
  · have h := simulateQ_rhoR_embH (natural_sign sk M.1 M.2)
    simp [advX, signX, Games.signingOracle, Security.Compression.signingOracle, h]

/-- **The experiment.** The compression experiment samples `K` and `S` and runs `xExp` with the
honest hashes composed from compressions. -/
theorem experiment_eq_rhoR (mode : Mode) (A : Security.Compression.Adversary) :
    Security.Compression.experiment mode A = (do
      let K ← $ᵗ Vector UInt8 40
      let S ← $ᵗ Node
      simulateQ rhoR (xExp mode A K S)) := by
  unfold Security.Compression.experiment xExp xBody
  refine bind_congr fun K => bind_congr fun S => ?_
  have hk := simulateQ_rhoR_embH (natural_keyGen ⟨K⟩ S mode)
  simp only [simulateQ_bind, hk]
  conv_lhs => rw [keyGen_with_S]
  simp only [bind_map_left]
  refine bind_congr fun sk => ?_
  simp only [simulateQ_rhoR_adversary, simulateQ_pure]
  refine bind_congr fun z => ?_
  rw [simulateQ_rhoR_embH (natural_verify _ _ _ _)]

/-- The empty table stands for the empty compression table. -/
theorem viewR_empty : viewR ∅ = ∅ := by
  ext x : 1
  rcases x with y | y
  · exact DomS.viewR_s_none fun ch h => by simp [IsCVs] at h
  · by_cases hex : ∃ ch, IsCV ∅ ch y.h
    · obtain ⟨ch, hch⟩ := hex
      have hu : ∀ ch', IsCV ∅ ch' y.h → ch' = ch := by
        intro ch' h'
        rcases hch with ⟨h0, hk, he⟩ | h
        · rcases h' with ⟨h0', hk', he'⟩ | h'
          · exact Prod.ext (initB_injOn hk' hk (he'.symm.trans he)) (h0'.trans h0.symm)
          · simp at h'
        · simp at h
      rw [DomH.viewR_b_of hch hu]
      unfold DomH.readB
      split_ifs
      · split <;> rfl
      · rfl
      · rfl
    · exact DomH.viewR_b_none fun ch h => hex ⟨ch, h⟩

/-- The compositions of `rhoR`, answered by the lazily sampled compression function, are the
handler `implR`. -/
theorem simulateQ_romImpl_rhoR {α : Type} (oa : OracleComp xSpec α) :
    simulateQ compSpec.romImpl (simulateQ rhoR oa) = simulateQ implR oa :=
  (QueryImpl.simulateQ_compose _ _ _).symm

/-- A run that starts by sampling samples first and leaves the table unchanged. -/
theorem run'_liftM_bind {α β : Type} (p : ProbComp β)
    (f : β → OracleComp Security.Compression.gameSpec α)
    (c : compSpec.QueryCache) :
    (simulateQ compSpec.romImpl (liftM p >>= f)).run' c =
      p >>= fun x => (simulateQ compSpec.romImpl (f x)).run' c := by
  simp [simulateQ_bind, StateT.run'_eq, StateT.run_bind, OracleSpec.simulateQ_romImpl_liftM_run]

/-- **The compression experiment as a run of `implR`.** The advantage in the compression
experiment is the probability that `xExp` wins under `implR`, from the empty table. -/
theorem advantage_eq_implR (mode : Mode) (A : Security.Compression.Adversary) :
    Security.Compression.advantage mode A = Pr{let win ← (do
      let K ← $ᵗ Vector UInt8 40
      let S ← $ᵗ Node
      (simulateQ implR (xExp mode A K S)).run' ∅ : ProbComp Bool)}[win = true] := by
  unfold Security.Compression.advantage
  rw [experiment_eq_rhoR]
  refine EvalDistEq.prEvent_eq ?_ _
  rw [run'_liftM_bind]
  refine EvalDistEq.bind_right _ fun K => ?_
  rw [run'_liftM_bind]
  refine EvalDistEq.bind_right _ fun S => ?_
  rw [simulateQ_romImpl_rhoR]

end BonsaiProof.Compression
