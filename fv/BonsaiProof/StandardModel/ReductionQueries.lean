import BonsaiProof.StandardModel.KeyHops
import BonsaiProof.StandardModel.ItsrReduction
import BonsaiProof.Generic.TargetCounts
import BonsaiProof.Generic.WotsQueryBounds

/-!
# T6-B: the queries of the PRF adversary for `K`

The adversary `redK` of A-PRF-K makes at most `q_K = 2` queries to its function oracle on every
path (`isQueryBoundP_redK`): the two seed derivations of key generation. Compositional finish.

Source: Theorem T6 of `fv/sphincs-roadmap.typ` (the PRF hops and the hop G2 → G3).

`redK` runs key generation and the attack with the signer's hash family `hashesK H`, which is `H`
with the primitive of 40-byte keys answered by the function oracle. Key generation followed by the
attack is the two seed derivations followed by `seedsGame` (`StandardModel.keyGen_bind_attack`). The
seed derivations are two function queries (`StandardModel.deriveSeeds_withKey40`). After them the
honest computations do not use the primitive of 40-byte keys (`StandardModel.sim_withKey40`), so
`seedsGame` is the same with the hash family `lifted H`, which makes no function query: it is a
computation of uniform sampling, lifted.
-/

open OracleSpec OracleComp ENNReal

namespace BonsaiProof.StandardModel

open BonsaiSpec BonsaiSpec.Security BonsaiSpec.Scheme BonsaiSpec.Security.Notions PRFScheme
  BonsaiProof.Scheme

/-- A query to the function oracle of a PRF experiment, whose queries are uniform sampling on the
left and the function on the right. -/
def IsFun {D : Type} : ℕ ⊕ D → Prop
  | .inr _ => True
  | .inl _ => False

instance {D : Type} : DecidablePred (IsFun (D := D)) := fun t =>
  match t with
  | .inl _ => isFalse id
  | .inr _ => isTrue trivial

section Lift

variable {D R : Type}

/-- Uniform sampling, lifted, as a monad morphism. -/
noncomputable def liftU : ProbComp →ᵐ OracleComp (PRFOracleSpec D R) := simulateQ' unifO

/-- A computation of uniform sampling, lifted, makes no function query. -/
theorem isQueryBoundP_liftU {α : Type} (x : ProbComp α) :
    IsQueryBoundP (liftU (D := D) (R := R) x) IsFun 0 := by
  have h : IsQueryBoundP x (fun _ => False) 0 := by
    induction x using OracleComp.inductionOn with
    | pure a => exact isQueryBoundP_pure _ _ _
    | query_bind t k ih =>
      rw [isQueryBoundP_query_bind_iff]
      refine ⟨Or.inl id, fun u => ?_⟩
      rw [ite_eq_right_of_eq_false _ _ (eq_false id)]
      exact ih u
  have := IsQueryBoundP.simulateQ_of_step_le (cost := 0) (impl := (unifO : QueryImpl unifSpec
    (OracleComp (PRFOracleSpec D R)))) (q := IsFun) h (fun _ ht => absurd ht id) fun t _ => by
      show IsQueryBoundP (liftM ((PRFOracleSpec D R).query (.inl t))) IsFun 0
      rw [isQueryBoundP_query_iff]
      exact fun h => absurd h id
  exact this

theorem liftU_unif : (⟨fun t => liftU (D := D) (R := R) (QueryImpl.id' unifSpec t)⟩ :
    QueryImpl unifSpec (OracleComp (PRFOracleSpec D R))) = unifO := by
  ext t : 1
  simp [liftU, unifO]

end Lift

/-- **`seedsGame` with the lifted hash family makes no function query.** -/
theorem isQueryBoundP_seedsGame_lifted {D R : Type} (H : Hashes Id) (A : Adversary) (k : Seeds) :
    IsQueryBoundP (seedsGame unifO H (lifted H : Hashes (OracleComp (PRFOracleSpec D R))) A k)
      IsFun 0 := by
  have e := map_seedsGame (liftU (D := D) (R := R)) (QueryImpl.id' unifSpec) H (lifted H) A k
  rw [lifted_map, liftU_unif] at e
  rw [← e]
  exact isQueryBoundP_liftU _

/-- **The PRF adversary for `K` makes at most `q_K = 2` function queries** on every path: the
derivations of SK.seed and SK.prf. -/
theorem isQueryBoundP_redK (H : Hashes Id) (mode : Mode) (A : Adversary) :
    IsQueryBoundP (redK H mode A) IsFun BonsaiProof.Generic.TargetCounts.qK := by
  have hq : ∀ input : Bytes, IsQueryBoundP
      (functionQuery input : OracleComp (PRFOracleSpec Bytes (Vector UInt8 64)) _) IsFun 1 :=
    fun input => by
      unfold functionQuery
      rw [isQueryBoundP_query_iff]
      exact fun _ => Nat.one_pos
  unfold redK
  refine (isQueryBoundP_bind (n := 0) (m := 1 + (1 + 0))
    (isQueryBoundP_liftU ($ᵗ Node : ProbComp Node)) fun S _ => ?_).mono (le_of_eq rfl)
  rw [keyGen_bind_attack, hashesK, deriveSeeds_withKey40]
  simp only [bind_assoc, pure_bind]
  refine isQueryBoundP_bind (hq _) fun a _ => isQueryBoundP_bind (hq _) fun b _ => ?_
  rw [(sim_withKey40 (lifted H) functionQuery _).seedsGame_eq]
  exact isQueryBoundP_seedsGame_lifted H A _

/-! ## The ITSR adversary -/

/-- The signing oracle of the ITSR adversary asks its ITSR oracle at most once per signing query,
and the other queries of the adversary ask it never. -/
theorem isQueryBoundP_advImplR (H : Hashes Id) (mode : Mode) (S : Node) (sec : Address → Node)
    (sib : Address → Vector UInt8 64) (pk : PublicKey) (oa : OracleComp ((unifSpec + pointSpec) +
      signSpec) (Bytes × Bytes)) (qs : ℕ) (h : IsQueryBoundP oa IsSignQ qs)
    (s : Itsr.RCache × QueryLog signSpec) :
    IsQueryBoundP ((simulateQ (⟨fun t => WriterT.appendToState (advImpl Itsr.unifR H
      (Itsr.sgnR (fun M => liftM (Itsr.ItsrSpec.query (.inr (pk, M))))
        (Itsr.tailAns H mode S sec sib)) t)⟩ : QueryImpl _ (StateT _ _)) oa).run s) IsFun qs := by
  have := BonsaiProof.Generic.Wots.isQueryBoundP_run_of_step
    (⟨fun t => WriterT.appendToState (advImpl
    Itsr.unifR H (Itsr.sgnR (fun M => liftM (Itsr.ItsrSpec.query (.inr (pk, M))))
      (Itsr.tailAns H mode S sec sib)) t)⟩ : QueryImpl _ (StateT _ _)) 1 (q := IsFun)
    (fun t ht s => ?_) (fun t ht s => ?_) oa qs h s
  · rwa [Nat.mul_one] at this
  · rcases t with t | M
    · exact absurd ht id
    · simp only [WriterT.appendToState, advImpl]
      simp
      unfold Itsr.sgnR
      simp only [StateT.run_mk]
      split
      · exact (isQueryBoundP_pure _ _ _)
      · rw [isQueryBoundP_map_iff, isQueryBoundP_query_iff]
        exact fun _ => Nat.one_pos
  · rcases t with (n | point) | M
    · simp [WriterT.appendToState, advImpl, Itsr.unifR]
      exact id
    · simp [WriterT.appendToState, advImpl, hashImpl]
    · exact absurd trivial ht

/-- **The ITSR adversary asks at most `q_s` ITSR queries**, one per signing query of the adversary
at most: it asks the randomizer of a message once and keeps it. -/
theorem isQueryBoundP_redItsr (H : Hashes Id) (mode : Mode) (A : Adversary) (qs : ℕ)
    (hA : ∀ pk, IsQueryBoundP (A.main pk) IsSignQ qs) :
    IsQueryBoundP (redItsr H mode A) IsFun qs := by
  have hu : ∀ {T : Type} [SampleableType T],
      IsQueryBoundP (liftM ($ᵗ T : ProbComp T) : OracleComp Itsr.ItsrSpec T) IsFun 0 :=
    fun {T} _ => IsQueryBoundP.of_imp (fun t ht => by
      rcases t with t | t
      · exact absurd ht id
      · rfl) (isQueryBoundP_liftM_isRight _)
  unfold redItsr Itsr.redRun
  rw [isQueryBoundP_map_iff]
  refine (isQueryBoundP_bind (n := 0) hu fun S _ => (isQueryBoundP_bind (n := 0) hu
    fun sec _ => (isQueryBoundP_bind (n := 0) hu fun sib _ => ?_).mono
      (le_of_eq (Nat.zero_add _))).mono (le_of_eq (Nat.zero_add _))).mono
        (le_of_eq (Nat.zero_add _))
  refine (isQueryBoundP_bind ?_ fun _ _ => isQueryBoundP_pure _ _ 0).mono
    (le_of_eq (Nat.add_zero _))
  have e := simulateQ_natural (advImpl Itsr.unifR H
      (Itsr.sgnR (fun M => liftM (Itsr.ItsrSpec.query
        (.inr (⟨S, Itsr.rootOf H mode S sec sib⟩, M))))
        (Itsr.tailAns H mode S sec sib))) (WriterT.appendToStateHom (m := OracleComp Itsr.ItsrSpec)
    (σ := Itsr.RCache) (ω := QueryLog signSpec))
    (A.main (PublicKey.encode ⟨S, Itsr.rootOf H mode S sec sib⟩))
  have h := isQueryBoundP_advImplR H mode S sec sib ⟨S, Itsr.rootOf H mode S sec sib⟩
    (A.main (PublicKey.encode ⟨S, Itsr.rootOf H mode S sec sib⟩)) qs (hA _) ((fun _ => none), [])
  dsimp only [WriterT.appendToStateHom] at e
  rw [← e] at h
  simp only [WriterT.appendToState, StateT.run_mk, isQueryBoundP_map_iff] at h
  simp only [forgeRun, StateT.run'_eq, isQueryBoundP_map_iff]
  exact h

end BonsaiProof.StandardModel
