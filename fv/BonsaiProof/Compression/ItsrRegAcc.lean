import BonsaiProof.Compression.ItsrHop

/-!
# The signed digests of `game3` are accepted

The signer of `game3` answers a signing query only with a randomizer whose digest the key
accepts (`attN`): in every outcome of `game3` with a hash family `H`, the digest of every answered
signature of the log is accepted (`SignAcc`, `signAcc_game3`). Under a table, the digests that
the twin `itsrTwin` recomputes are the digests of the signing log, so they are accepted in every
outcome; the average over the tables carries this to the lazily sampled compression function
(`acc_itsrTwin`): in every outcome of the twin, the recomputed digests are accepted.

- `SignAcc`, `sgn3_signAcc`, `signAcc_game3`: **the invariant of the signing log.**
- `prEvent_rej_evalAt`, `acc_itsrTwin`: **the recomputed digests of the twin are accepted.**
-/

open OracleSpec OracleComp ENNReal

namespace BonsaiProof.Compression

open BonsaiSpec BonsaiSpec.Scheme BonsaiSpec.Concrete.Blake2 BonsaiSpec.Security
  BonsaiSpec.Security.Compression BonsaiSpec.Security.Notions BonsaiProof.Scheme
  BonsaiProof.StandardModel BonsaiProof.StandardModel.Itsr BonsaiProof.ROM

/-! ## The table world -/

/-- **The signed digests are accepted**: the key accepts the position of the digest of every
answered signature of the log. -/
def SignAcc (H : Hashes Id) (mode : Mode) (pk : PublicKey) (entries : QueryLog signSpec) :
    Prop :=
  ∀ e ∈ entries, ∀ σ : Signature, (e.2.bind Signature.decode) = some σ →
    acceptsPosition mode (positionJ (Notions.digest H σ.R pk e.1)) = true

/-- **A signing query of `game3` keeps the invariant.** -/
theorem sgn3_signAcc (H : Hashes Id) (mode : Mode) (S : Node) (sec : Address → Node)
    (sib : Address → Vector UInt8 64) (M : Bytes) (entries : QueryLog signSpec)
    (c : prfSpec.QueryCache) (hc : SignAcc H mode ⟨S, rootOf H mode S sec sib⟩ entries)
    (z : Option Bytes × prfSpec.QueryCache)
    (hz : z ∈ support ((sgn3 H mode S sec sib M).run c)) :
    SignAcc H mode ⟨S, rootOf H mode S sec sib⟩ (entries ++ [⟨M, z.1⟩]) := by
  rw [sgn3_eq, StateT.run_map, support_map, Set.mem_image] at hz
  obtain ⟨w, hw, rfl⟩ := hz
  obtain ⟨-, -, hread⟩ := lazySearch_support _ _ _ _ c w hw
  intro e he σ hσ
  simp only [List.mem_append, List.mem_singleton] at he
  rcases he with he | rfl
  · exact hc e he σ hσ
  · dsimp only at hσ
    rcases hw1 : w.1 with _ | ⟨rc, R⟩
    · rw [hw1] at hσ
      cases hσ
    · rw [hw1] at hσ hread
      simp only [Option.map_some, Option.bind_some] at hσ
      rcases hb : tailAns H mode S sec sib M R with _ | b
      · rw [hb] at hσ
        cases hσ
      · rw [hb, Option.bind_some] at hσ
        obtain ⟨σ', rfl, hR⟩ := tailAns_some hb
        rw [SpecLemmas.Signature.decode_encode, Option.some.injEq] at hσ
        subst hσ
        obtain ⟨v, -, ha⟩ := readSearch_some_some _ _ _ _ _ _ hread
        unfold attN at ha
        split at ha
        · rename_i hacc
          obtain rfl := Option.some.inj ha
          rw [hR]
          exact hacc
        · cases ha

/-- **In every outcome of `game3` the signed digests are accepted.** -/
theorem signAcc_game3 (H : Hashes Id) (mode : Mode) (A : StandardModel.Adversary) (o : Outcome3)
    (ho : o ∈ support (game3 H mode A)) : SignAcc H mode o.pk o.run.signed := by
  rw [game3_eq_map, support_map] at ho
  obtain ⟨w, hw, rfl⟩ := ho
  simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hw
  obtain ⟨S, -, sec, -, sib, -, z, hz, rfl⟩ := hw
  let amb : QueryImpl (unifSpec + pointSpec) (StateT prfSpec.QueryCache ProbComp) :=
    unifS (σ := prfSpec.QueryCache) +
      (hashImpl H : QueryImpl pointSpec (StateT prfSpec.QueryCache ProbComp))
  let Inv : QueryLog signSpec → prfSpec.QueryCache → Prop := fun entries _ =>
    SignAcc H mode ⟨S, rootOf H mode S sec sib⟩ entries
  have hamb : ∀ input, True → ∀ entries before, Inv entries before →
      ∀ after ∈ support ((amb input).run before), Inv entries after.2 :=
    fun _ _ _ _ hinv _ _ => hinv
  have h0 : Inv [] ∅ := fun e he => by cases he
  have key := QueryImpl.holds_of_mem_support_run_add_stateful_withLogging amb
    ⟨sgn3 H mode S sec sib⟩ (fun _ => True) Inv hamb
    (fun M entries before hinv after hafter =>
      sgn3_signAcc H mode S sec sib M entries before hinv after hafter) _
    (allQueriesSatisfy_of_forall (by rintro (_ | _) <;> trivial) _) [] ∅ h0 z hz
  simpa [dataO, Outcome3.pk] using key

/-! ## The twin -/

section Table

variable (g : Table) (mode : Mode) (A : Security.Compression.Adversary)

/-- **Under a table, the recomputed digests of the twin are accepted.** -/
theorem prEvent_rej_evalAt :
    Pr{let w ← simulateQ (evalAt g) (itsrTwin mode A)}[∃ d ∈ w.2, accD mode d = false] = 0 := by
  have hT : simulateQ (evalAt g) (itsrTwin mode A) =
      (fun w : G3First × (Stage2Out × RecL) =>
        (w, signedDigests (hashesAt g) ⟨w.1.1, w.2.1.1⟩ (signedL w.2.1))) <$>
        simulateQ (evalAt g) (sibTwin mode A) := by
    rw [itsrTwin, simulateQ_bind, map_eq_bind_pure_comp]
    refine bind_congr fun w => ?_
    rw [simulateQ_map, simulateQ_evalAt_digsX, map_pure]
    rfl
  have hE : Pr{let w ← simulateQ (evalAt g) (itsrTwin mode A)}[∃ d ∈ w.2, accD mode d = false] =
      Pr{let v ← (fun w : G3First × (Stage2Out × RecL) => (w.1, w.2.1)) <$>
        simulateQ (evalAt g) (sibTwin mode A)}[∃ d ∈ signedDigests (hashesAt g)
          ⟨v.1.1, v.2.1⟩ (signedL v.2), accD mode d = false] := by
    rw [hT, prEvent_map, prEvent_map]
  rw [hE, sibTwin_evalAt_eq, prEvent_map]
  refine (prEvent_eq_zero_iff _ _).mpr fun x hx hrej => ?_
  obtain ⟨d, hd, hrej⟩ := hrej
  have ho : out3x g mode x ∈ support (game3 (hashesAt g) mode (stdAdv g A)) := by
    rw [game3_eq_x3, support_map]
    exact ⟨x, hx, rfl⟩
  have hsa := signAcc_game3 _ mode _ _ ho
  obtain ⟨e, he, hed⟩ := List.mem_filterMap.mp hd
  obtain ⟨e0, he0, rfl⟩ := List.mem_map.mp he
  obtain ⟨σ, hσ, rfl⟩ := Option.map_eq_some_iff.mp hed
  have hacc : accD mode (messageDigest (hashesAt g) σ.R
      ⟨x.1, root3 g mode x.1 x.2.1 x.2.2.1⟩ e0.1).run = true := hsa e0 he0 σ hσ
  exact Bool.false_ne_true (hrej.symm.trans hacc)

end Table

/-- **In every outcome of the twin the recomputed digests are accepted.** -/
theorem acc_itsrTwin (mode : Mode) (A : Security.Compression.Adversary)
    {z : ((G3First × (Stage2Out × RecL)) × List (Vector UInt8 64)) × OCache}
    (hz : z ∈ support (runO (itsrTwin mode A) OwnedCache.empty)) :
    ∀ d ∈ z.1.2, accD mode d = true := by
  have h0 : Pr{let z ← runO (itsrTwin mode A) OwnedCache.empty}[
      ∃ d ∈ z.1.2, accD mode d = false] = 0 := by
    have e := avg_evalAt (itsrTwin mode A) (fun w => ∃ d ∈ w.2, accD mode d = false)
    rw [run'_implR_eq, prEvent_map] at e
    rw [← e, avg_congr (prEvent_rej_evalAt · mode A)]
    simp [avg]
  intro d hd
  by_contra hne
  exact (prEvent_eq_zero_iff _ _).mp h0 z hz ⟨d, hd, by simpa using hne⟩

end BonsaiProof.Compression
