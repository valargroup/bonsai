import BonsaiSpec.Security.CompressionScheme
import BonsaiProof.ROM.HonestCollision

/-!
# The experiment of a byte-level scheme with the source of each fresh compression

For any `ByteScheme`: the experiment over one compression cache whose log says who caused the
first sample of each input. Key generation and signing own the honest samples. The adversary
owns its direct queries and the verification of its output.

- `program`, `run`: the experiment with tagged queries, and its run from the empty cache.
- `project`: erasing the log recovers the advantage.
- `budget`: an adversary of cost `q` causes at most `q` samples that it owns.
- `advantage_eq_zero_of_reject`: when a verification of cost below `k` rejects, an adversary
  of cost below `k` has advantage zero.
-/

open OracleSpec OracleComp ENNReal

namespace BonsaiProof.Compression.SchemeGame

open BonsaiSpec.Scheme BonsaiSpec.Security BonsaiSpec.Security.Compression BonsaiProof.ROM

abbrev Cache := OwnedCache Bool compSpec
abbrev Spec := unifSpec + ownedSpec Bool compSpec
abbrev Adv := gameSpec + Games.signSpec

variable (P : ByteScheme)

def record (sk : P.Key) :
    QueryImpl Adv (WriterT (QueryLog Games.signSpec) (OracleComp Spec)) :=
  (tagImpl compSpec false).liftTarget (WriterT (QueryLog Games.signSpec) (OracleComp Spec)) +
    (⟨fun q => tagged true (P.signer sk q)⟩ :
      QueryImpl Games.signSpec (OracleComp Spec)).withLogging

def program (mode : Mode) (A : Adversary) : OracleComp Spec Bool := do
  let sk ← tagged true (P.keyGen mode)
  return ByteScheme.win (← (simulateQ (record P sk) (P.checked A (P.publicKey sk))).run)

noncomputable def run (mode : Mode) (A : Adversary) : ProbComp (Bool × Cache) :=
  (simulateQ (ownedRomImpl Bool compSpec) (program P mode A)).run OwnedCache.empty

variable {P}

theorem erase_record (sk : P.Key) {α : Type} (oa : OracleComp Adv α) :
    erase (simulateQ (record P sk) oa).run = runWithLoggedOracle (P.signer sk) oa := by
  rw [erase, runWithLoggedOracle_def, QueryImpl.simulateQ_writerTMapBase_run]
  congr 2
  ext t : 1
  apply WriterT.ext
  rcases t with (n | x) | M
  · simp [record, tagImpl, eraseImpl]
  · simp [record, tagImpl, eraseImpl]
  · have h := erase_tagged true (P.signer sk M)
    unfold erase at h
    simp [record, h]

theorem project (mode : Mode) (A : Adversary) :
    P.advantage mode A = Pr{let z ← run P mode A}[z.1 = true] := by
  have e : erase (program P mode A) = P.experiment mode A := by
    simp only [program, erase_bind, erase_tagged, erase_record, erase_pure,
      ByteScheme.experiment]
  have h := run'_simulateQ_ownedRomImpl (program P mode A) OwnedCache.empty
  rw [e, StateT.run'_eq] at h
  unfold ByteScheme.advantage
  rw [show (∅ : compSpec.QueryCache) = (OwnedCache.empty : Cache).cache from rfl,
    ← h, prEvent_map]
  rfl

/-- Logging a byte program preserves its paid query budget. The oracle
labels every compression performed by the signer as honest. -/
theorem logged_budget {α : Type} (sk : P.Key) {oa : OracleComp Adv α} {q : ℕ}
    (h : IsQueryBoundP oa (isCompQuery · = true) q) :
    IsQueryBoundP (simulateQ (record P sk) oa).run (IsOtherQuery id) q := by
  refine h.simulateQ_run_writerT_of_step (fun t ht => ?_) (fun t ht => ?_)
  · rcases t with (n | x) | M
    · cases ht
    · simp [record, tagImpl, IsOtherQuery]
    · cases ht
  · rcases t with (n | x) | M
    · simp [record, tagImpl, IsOtherQuery]
    · exact (ht rfl).elim
    · rw [record, QueryImpl.add_apply_inr, QueryImpl.run_withLogging_apply]
      exact isQueryBoundP_bind_zero _ _ (isQueryBoundP_tagged_of_honest id rfl _)
        fun _ => isQueryBoundP_pure _ _ _

theorem budget {mode : Mode} {A : Adversary} {q qs : ℕ} (hA : P.QueryBound A q qs) :
    IsQueryBoundP (program P mode A) (IsOtherQuery id) q := by
  unfold program
  rw [← zero_add q]
  refine isQueryBoundP_bind (isQueryBoundP_tagged_of_honest id rfl _) fun sk _ => ?_
  change IsQueryBoundP ((simulateQ (record P sk) (P.checked A (P.publicKey sk))).run >>=
    pure ∘ ByteScheme.win) _ q
  rw [← map_eq_bind_pure_comp, isQueryBoundP_map_iff]
  exact logged_budget (P := P) sk (hA.comp _)

/-! ## An adversary below the cost of a verification -/

private theorem checked_eq {pk : Bytes} {k q : ℕ}
    (hv : ∀ {pk ctx M sig : Bytes} {q : ℕ}, q < k →
      IsQueryBoundP (P.verify pk ctx M sig : OracleComp Adv Bool) (isCompQuery · = true) q →
      (P.verify pk ctx M sig : OracleComp Adv Bool) = pure false)
    (hq : q < k) (oa : OracleComp Adv (Bytes × Bytes × Bytes))
    (h : IsQueryBoundP (oa >>= fun z => do
      let b ← P.verify pk z.1 z.2.1 z.2.2
      pure (b, z.1, z.2.1)) (isCompQuery · = true) q) :
    (oa >>= fun z => do
      let b ← P.verify pk z.1 z.2.1 z.2.2
      pure (b, z.1, z.2.1)) = (fun z => (false, z.1, z.2.1)) <$> oa := by
  induction oa using OracleComp.inductionOn generalizing q with
  | pure z =>
    rw [pure_bind, bind_pure_comp, isQueryBoundP_map_iff] at h
    rw [pure_bind, hv hq h, pure_bind, map_pure]
  | query_bind t f ih =>
    rw [bind_assoc, isQueryBoundP_query_bind_iff] at h
    rw [bind_assoc, map_bind]
    exact bind_congr fun u => ih u (by split <;> omega) (h.2 u)

/-- When every verification of cost below `k` rejects, an adversary of cost below `k` has
advantage zero: its cost includes the verification of its output. -/
theorem advantage_eq_zero_of_reject {k : ℕ}
    (hv : ∀ {pk ctx M sig : Bytes} {q : ℕ}, q < k →
      IsQueryBoundP (P.verify pk ctx M sig : OracleComp Adv Bool) (isCompQuery · = true) q →
      (P.verify pk ctx M sig : OracleComp Adv Bool) = pure false)
    (mode : Mode) {A : Adversary} {q qs : ℕ} (hA : P.QueryBound A q qs) (hq : q < k) :
    P.advantage mode A = 0 := by
  rw [project]
  have he (pk : Bytes) : P.checked A pk = (fun z => (false, z.1, z.2.1)) <$> A.main pk :=
    checked_eq (pk := pk) hv hq (A.main pk) (hA.comp pk)
  refine prEvent_eq_zero_of_forall_mem_support _ _ fun z hz => ?_
  simp only [run, program, he, simulateQ_bind, simulateQ_map, WriterT.run_map,
    StateT.run_bind, StateT.run_map, simulateQ_pure, StateT.run_pure, support_bind,
    Set.mem_iUnion, exists_prop, support_map, Set.mem_image, support_pure,
    Set.mem_singleton_iff] at hz
  obtain ⟨_, -, _, ⟨_, -, rfl⟩, rfl⟩ := hz
  simp [ByteScheme.win]

end BonsaiProof.Compression.SchemeGame
