import BonsaiProof.Compression.CompressionEnd

/-!
# An adversary of cost zero

An adversary whose cost is zero, counted with the compressions of the verification of its output,
has advantage zero in the compression experiment: the verification that makes no compression
query rejects. The released bounds of `BonsaiProof/Compression/Release.lean` use this at `q = 0`.

- `verifyFresh`, `xBody_eq_bind`: the body of the experiment of the proof as the adversary
  followed by the verification and the freshness check.
- `run_simulateQ_advX_query_bind`: the adversary's run with the logged signing oracle at a query.
- `verify_eq_false_of_noComp`: a verification that makes no compression query rejects.
- `isQueryBoundP_of_mem_support_run`: after a run of the adversary, the continuation keeps its
  budget.
- `advantage_eq_zero`: **an adversary of cost zero has advantage zero**.
-/

open OracleSpec OracleComp ENNReal

namespace BonsaiProof.Compression

open BonsaiSpec BonsaiSpec.Scheme BonsaiSpec.Concrete.Blake2 BonsaiSpec.Security
  BonsaiSpec.Security.Compression BonsaiProof.ROM BonsaiProof.Scheme BonsaiProof.StandardModel

/-- The verification of the adversary's output under `pk`, and the freshness check against the
log of the signing oracle. -/
def verifyFresh (pk : Bytes) (z : (Bytes × Bytes × Bytes) × QueryLog Games.signSpec) :
    OracleComp Games.gameSpec Bool := do
  let valid ← verify Hashes.oracle pk z.1.1 z.1.2.1 z.1.2.2
  return valid && !z.2.wasQueried (z.1.1, z.1.2.1)

/-- `xBody` as the adversary of the proof followed by `verifyFresh` with its hash queries
embedded. -/
theorem xBody_eq_bind (A : Security.Compression.Adversary) (sk : SecretKey) :
    xBody A sk = runWithLoggedOracle (signX sk) (simulateQ advX (A.main sk.publicKey.encode)) >>=
      fun z => simulateQ embH (verifyFresh sk.publicKey.encode z) := by
  simp [xBody, verifyFresh]

/-- The adversary's run with the logged signing oracle, at a query followed by a continuation: the
run of the query, then the run of the continuation with the two logs joined. -/
theorem run_simulateQ_advX_query_bind (sk : SecretKey) (t : advSpecC.Domain) {α : Type}
    (k : advSpecC.Range t → OracleComp advSpecC α) :
    runWithLoggedOracle (signX sk) (simulateQ advX (liftM (advSpecC.query t) >>= k)) =
      runWithLoggedOracle (signX sk) (advX t) >>= fun ul =>
        (fun xl => (xl.1, ul.2 ++ xl.2)) <$>
          runWithLoggedOracle (signX sk) (simulateQ advX (k ul.1)) := by
  rw [simulateQ_bind, simulateQ_spec_query, runWithLoggedOracle_def, simulateQ_bind,
    WriterT.run_bind']
  rfl

/-- Verification with the composed primitives that makes no compression query rejects: the
verification against the hash oracles is `false`. -/
theorem verify_eq_false_of_noComp {pk ctx M sig : Bytes}
    (h : IsQueryBoundP (verify Hashes.compression pk ctx M sig : OracleComp advSpecC Bool)
      IsCompQ 0) :
    (verify Hashes.oracle pk ctx M sig : OracleComp Games.gameSpec Bool) = pure false := by
  unfold verify at h ⊢
  split
  · rename_i pk' M' sig' h1 h2 h3
    rw [h1, h2, h3] at h
    have h' : IsQueryBoundP ((Hashes.compression : Hashes (OracleComp advSpecC)).query
        (Call.I sig'.R pk' M').point >>= fun digestI =>
          (Hashes.compression.D sig'.R pk'.S digestI >>= fun D => do
            let p0 := position 0 (positionJ D)
            let V0 ← forsPublicKeyFromSig Hashes.compression pk'.S p0 (forsIndices D) sig'.fors
            let some V1 ← xmssRootFromSig Hashes.compression pk'.S p0 V0 sig'.layer0
              | return false
            let p1 := position 1 p0.tree
            let some V2 ← xmssRootFromSig Hashes.compression pk'.S p1 V1 sig'.layer1
              | return false
            let p2 := position 2 p1.tree
            let some V3 ← xmssRootFromSig Hashes.compression pk'.S p2 V2 sig'.layer2
              | return false
            return V3 == pk'.root)) IsCompQ 0 := by
      have e : (verifySignature Hashes.compression pk' M' sig' : OracleComp advSpecC Bool) = _ :=
        bind_assoc (m := OracleComp advSpecC) _ _ _
      have h0 : IsQueryBoundP
          (verifySignature Hashes.compression pk' M' sig' : OracleComp advSpecC Bool)
          IsCompQ 0 := h
      rw [e] at h0
      exact h0
    exact absurd (hash_bound _ _ 0 h').1 (lt_irrefl 0)
  · rfl

/-- The outputs of the adversary's run in the experiment of the proof are outputs after which
the continuation `g` keeps its budget. -/
theorem isQueryBoundP_of_mem_support_run (sk : SecretKey) {α β : Type}
    {g : α → OracleComp advSpecC β} {p : advSpecC.Domain → Prop} [DecidablePred p] :
    ∀ (oa : OracleComp advSpecC α) {n : ℕ}, IsQueryBoundP (oa >>= g) p n →
      ∀ (c : compSpec.QueryCache) (z : (α × QueryLog Games.signSpec) × compSpec.QueryCache),
        z ∈ support ((simulateQ implR
          (runWithLoggedOracle (signX sk) (simulateQ advX oa))).run c) →
        IsQueryBoundP (g z.1.1) p n := by
  intro oa
  induction oa using OracleComp.inductionOn with
  | pure x =>
    intro n h c z hz
    have hp : runWithLoggedOracle (signX sk) (simulateQ advX (pure x : OracleComp advSpecC α)) =
        pure (x, []) := rfl
    rw [pure_bind] at h
    rw [hp] at hz
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    rw [hz]
    exact h
  | query_bind t k ih =>
    intro n h c z hz
    rw [bind_assoc, isQueryBoundP_query_bind_iff] at h
    rw [run_simulateQ_advX_query_bind, simulateQ_bind, StateT.run_bind] at hz
    simp only [support_bind, Set.mem_iUnion, exists_prop] at hz
    obtain ⟨ul, -, hz⟩ := hz
    rw [simulateQ_map, StateT.run_map] at hz
    simp only [support_map, Set.mem_image] at hz
    obtain ⟨w, hw, rfl⟩ := hz
    exact (ih ul.1.1 (h.2 ul.1.1) ul.2 w hw).mono (by split_ifs <;> omega)

/-- **An adversary of cost zero has advantage zero**: the verification of its output makes no
compression query, so it rejects. -/
theorem advantage_eq_zero (mode : Mode) (A : Security.Compression.Adversary) {qs : ℕ}
    (hA : A.QueryBound 0 qs) : Security.Compression.advantage mode A = 0 := by
  rw [advantage_eq_implR]
  refine prEvent_eq_zero_of_forall_mem_support _ _ fun win hwin => ?_
  simp only [support_bind, Set.mem_iUnion, exists_prop] at hwin
  obtain ⟨K, -, S, -, hwin⟩ := hwin
  rw [StateT.run'_eq, support_map] at hwin
  obtain ⟨z, hz, rfl⟩ := hwin
  rw [xExp, simulateQ_bind, StateT.run_bind] at hz
  simp only [support_bind, Set.mem_iUnion, exists_prop] at hz
  obtain ⟨skc, -, hz⟩ := hz
  rw [xBody_eq_bind, simulateQ_bind, StateT.run_bind] at hz
  simp only [support_bind, Set.mem_iUnion, exists_prop] at hz
  obtain ⟨w, hw, hz⟩ := hz
  have hq := isQueryBoundP_of_mem_support_run _ (A.main _) (hA.comp _) _ w hw
  have hv := verify_eq_false_of_noComp hq
  simp only [verifyFresh, hv, pure_bind, simulateQ_pure, StateT.run_pure, support_pure,
    Set.mem_singleton_iff, Bool.false_and] at hz
  rw [hz]
  simp

end BonsaiProof.Compression
