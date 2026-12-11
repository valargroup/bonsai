import BonsaiProof.Compression.BadEventBlake2s
import BonsaiProof.Compression.DominationAdversaryB
import BonsaiProof.Compression.CompressionEnd
import BonsaiProof.Compression.IdealEnd
import BonsaiProof.Compression.ExperimentCharge

/-!
# The simulation bound

The compression advantage of an adversary is at most the advantage of the simulated adversary in
the idealized model plus the probability of the bad event of the eager game.

- `domE`: the domination of the compression experiment by the eager game until the bad event,
  from its cases.
- `prEvent_run_implR_le`: the compression experiment of the proof wins at most as often as the
  experiment of the simulated adversary, plus the probability of the bad event in the eager
  game.
- `blake2bBudget`, `blake2sBudget`, `lossC`: the chaining values of BLAKE2b and of BLAKE2s of a
  run, and the loss `C(N_s, 2) / 2^256 + (N_b² + 5 N_b) / 2^512`.
- `chargeBound`: the budgets of the experiment of the proof.
- `simulates`: **the simulation bound**, for both key modes.
- `advantage_eq_zero`: an adversary of cost zero has advantage zero.
-/

open OracleSpec OracleComp ENNReal

namespace BonsaiProof.Compression

open BonsaiSpec BonsaiSpec.Scheme BonsaiSpec.Concrete.Blake2 BonsaiSpec.Security
  BonsaiSpec.Security.Compression BonsaiProof.ROM BonsaiProof.Scheme BonsaiProof.StandardModel

/-! ## Events after a first stage -/

/-- An event after a first stage is at most `C` plus the event after the first stage and
another continuation, if the two continuations differ by at most `C` everywhere. -/
theorem prEvent_bind_le_const_add' {α β : Type} (mx : ProbComp α) (f g : α → ProbComp β)
    (q : β → Prop) (C : ℝ≥0∞) (h : ∀ a, Pr{let y ← f a}[q y] ≤ C + Pr{let y ← g a}[q y]) :
    Pr{let y ← mx >>= f}[q y] ≤ C + Pr{let y ← mx >>= g}[q y] := by
  classical
  rw [prEvent_bind_eq_tsum, prEvent_bind_eq_tsum]
  have hT : ∑' a, Pr{let z ← mx}[z = a] * C ≤ C := by
    rw [ENNReal.tsum_mul_right]
    exact (mul_le_mul_left (tsum_prEvent_le_one mx) C).trans (one_mul C).le
  refine le_trans ?_ (add_le_add hT le_rfl)
  rw [← tsum_add]
  refine tsum_le_tsum fun a => ?_
  rw [← mul_add]
  exact mul_le_mul_right (h a) _

/-! ## The domination -/

/-- **The domination** of the compression experiment by the eager game until the bad event. -/
theorem domE : DomE := by
  intro t s hs hb Q
  rcases t with n | (p | x)
  · exact domE_unif n s hs hb Q
  · by_cases hg : GoodPt p
    · cases p with
      | blake2s person msg => exact domE_honS person msg hg s hs hb Q
      | blake2b person msg => exact domE_honB _ (fun _ _ h => by cases h) hg s hs hb Q
      | blake2bKey40 key person msg =>
        exact domE_honB _ (fun _ _ h => by cases h) hg s hs hb Q
      | blake2bKey20 key person msg =>
        exact domE_honB _ (fun _ _ h => by cases h) hg s hs hb Q
    · exact domE_hon_notGood p hg s Q
  · cases x with
    | blake2s x => exact domE_advS x s hs hb Q
    | blake2b x => exact domE_advB x s hs hb Q

/-- The experiment of the proof, run as the compression experiment from the empty table, wins at
most as often as in the experiment of the simulated adversary, plus the probability of the bad
event in the eager game. -/
theorem prEvent_run_implR_le {α : Type} (oa : OracleComp xSpec α) (P : α → Prop) :
    Pr{let z ← (simulateQ implR oa).run ∅}[P z.1] ≤
      Pr{let z ← (simulateQ (sem progI) oa).run (core₀, ∅)}[P z.1] +
        Pr{let z ← (simulateQ (sem progE) oa).run ((core₀, []), ∅)}[Bad z.2.2] := by
  have h := domE.prEvent_simulateQ_run_le_map_or_bad preservesInv_invE (preservesInv_bad progE)
    oa ((core₀, []), ∅) invE_init (fun z => P z.1)
  rw [show viewE ((core₀, []), ∅) = ∅ from viewR_empty] at h
  exact h.trans (prEvent_progE_or_le oa _ ∅ P Bad)

/-! ## The budgets and the loss -/

/-- The chaining values of BLAKE2b of a run of the compression experiment: at most `q` of the
adversary and the verification of its output, `2^96` per signing query and `2^64` in key
generation. -/
def blake2bBudget (q qs : ℕ) : ℕ := q + qs * 2 ^ 96 + 2 ^ 64

/-- The chaining values of BLAKE2s of a run of the compression experiment: at most `q` of the
adversary and the verification of its output, `2^35` per signing query and `3 + 2^16 · 427` in
key generation. -/
def blake2sBudget (q qs : ℕ) : ℕ := q + qs * 2 ^ 35 + (3 + 2 ^ 16 * 427)

/-- The loss of the simulator: two chains of BLAKE2s with one chaining value, or two chains of
BLAKE2b with one chaining value. -/
noncomputable def lossC (q qs : ℕ) : ℝ≥0∞ :=
  ((blake2sBudget q qs).choose 2 : ℕ) / 2 ^ 256 +
    (blake2bBudget q qs ^ 2 + 5 * blake2bBudget q qs : ℕ) / 2 ^ 512

/-- **The budgets of the experiment of the proof.** For an adversary of cost `q` with `qs`
signing queries, the experiment has weighted budget `blake2bBudget q qs` in chaining values of
BLAKE2b and `blake2sBudget q qs` in chaining values of BLAKE2s, and its honest points are
good. -/
theorem chargeBound (mode : Mode) {A : Security.Compression.Adversary} {q qs : ℕ}
    (hA : A.QueryBound q qs) (K : Vector UInt8 40) (S : Node) :
    PFunctor.FreeM.IsChargeBound (xExp mode A K S) wtX (blake2bBudget q qs) ∧
      PFunctor.FreeM.IsChargeBound (xExp mode A K S) wtSX (blake2sBudget q qs) ∧
        AllQueriesSatisfy (xExp mode A K S) GoodX :=
  ⟨xExp_charge isChargeBound_embH (fun _ => rfl) (fun x => by cases x <;> simp [wtX])
      (fun _ _ _ _ _ h => verify_charge h) keyGen_charge
      (fun sk ctx M hM => sign_charge sk ctx M hM) hA K S,
    xExp_charge isChargeBound_embH_S (fun _ => rfl) (fun x => by cases x <;> simp [wtSX])
      (fun _ _ _ _ _ h => verify_chargeS h) keyGen_chargeS
      (fun sk ctx M _ => sign_chargeS sk ctx M) hA K S,
    xExp_good keyGen_good sign_good verify_good K S⟩

/-! ## The simulation bound -/

/-- **The simulation bound.** For every compression adversary `A` of cost `q` with `qs` signing
queries, the compression advantage of `A` is at most the advantage of the simulated adversary in
the idealized model plus `lossC q qs`. -/
theorem simulates (mode : Mode) (A : Security.Compression.Adversary) (q qs : ℕ)
    (hA : A.QueryBound q qs) :
    Security.Compression.advantage mode A ≤
      Games.advantage mode (simAdversary A) + lossC q qs := by
  rw [advantage_eq_implR, advantage_eq_progI, add_comm]
  refine prEvent_bind_le_const_add' _ _ _ _ _ fun K => ?_
  refine prEvent_bind_le_const_add' _ _ _ _ _ fun S => ?_
  obtain ⟨hc, hs, hg⟩ := chargeBound mode hA K S
  simp only [StateT.run'_eq, prEvent_map]
  rw [add_comm]
  exact (prEvent_run_implR_le _ (· = true)).trans
    (add_le_add le_rfl ((bad_bound _ _ _ hc hs hg).trans (le_of_eq (add_comm _ _))))

/-! ## An adversary of cost zero -/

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
