import BonsaiProof.StandardModel.ItsrReduction

/-!
# The signing log and the cache of the candidates of `game3`

In every outcome of `game3` with a hash family `H`, the cache of the randomizer candidates and
the signing log agree: every cached candidate is a candidate of a message that was a signing
query, and the randomizer of every answered signature is the first 20 bytes of a cached
candidate of its message (`SignInv`, `signInv_game3`). The proof is the invariant of the signing
oracle `sgn3`, which is the lazy randomizer search followed by the answer of the deterministic
signer (`sgn3_eq`).

- `readSearch_some_some`: the result of a search read off the cache is the attempt on a cached
  value.
- `SignInv`, `sgn3_signInv`, `signInv_game3`: **the invariant.**
-/

open OracleSpec OracleComp ENNReal

namespace BonsaiProof.Compression

open BonsaiSpec BonsaiSpec.Security BonsaiSpec.Scheme BonsaiSpec.Security.Notions
  BonsaiProof.Scheme BonsaiProof.StandardModel BonsaiProof.StandardModel.Itsr

/-- **The result of a search read off the cache** is the attempt on a cached value. -/
theorem readSearch_some_some {β : Type} (look : UInt32 → Option (Vector UInt8 64))
    (a : Vector UInt8 64 → Option β) :
    ∀ (n : ℕ) (i j : UInt32) (b : β), readSearch look a n i = some (some (j, b)) →
      ∃ v, look j = some v ∧ a v = some b
  | 0, i, j, b, h => by simp [readSearch] at h
  | n + 1, i, j, b, h => by
    simp only [readSearch] at h
    rcases hl : look i with _ | v
    · simp [hl] at h
    · simp only [hl] at h
      rcases ha : a v with _ | b'
      · simp only [ha] at h
        exact readSearch_some_some look a n (i + 1) j b h
      · simp only [ha, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨v, hl, ha⟩

/-- **The signing log and the cache of the candidates agree**: every cached candidate is a
candidate of a message of the log, and the randomizer of every answered signature is the first
20 bytes of a cached candidate of its message. -/
def SignInv (S : Node) (entries : QueryLog signSpec) (c : prfSpec.QueryCache) : Prop :=
  (∀ M k v, c (randInput S M k) = some v → M ∈ entries.map (·.1)) ∧
    ∀ e ∈ entries, ∀ σ : Signature, (e.2.bind Signature.decode) = some σ →
      ∃ k v, c (randInput S e.1 k) = some v ∧ σ.R = first20 v

/-- **A signing query of `game3` keeps the invariant.** -/
theorem sgn3_signInv (H : Hashes Id) (mode : Mode) (S : Node) (sec : Address → Node)
    (sib : Address → Vector UInt8 64) (M : Bytes) (entries : QueryLog signSpec)
    (c : prfSpec.QueryCache) (hc : SignInv S entries c) (z : Option Bytes × prfSpec.QueryCache)
    (hz : z ∈ support ((sgn3 H mode S sec sib M).run c)) :
    SignInv S (entries ++ [⟨M, z.1⟩]) z.2 := by
  rw [sgn3_eq, StateT.run_map, support_map, Set.mem_image] at hz
  obtain ⟨w, hw, rfl⟩ := hz
  obtain ⟨hle, hframe, hread⟩ := lazySearch_support _ _ _ _ c w hw
  obtain ⟨h1, h2⟩ := hc
  refine ⟨fun M' k v hv => ?_, fun e he σ hσ => ?_⟩
  · simp only [List.map_append, List.mem_append, List.map_cons, List.map_nil,
      List.mem_singleton]
    by_cases hM : M' = M
    · exact .inr hM
    · refine .inl (h1 M' k v ?_)
      rw [← hframe _ fun j e => hM (randInput_inj e).1]
      exact hv
  · simp only [List.mem_append, List.mem_singleton] at he
    rcases he with he | rfl
    · obtain ⟨k, v, hv, hR⟩ := h2 e he σ hσ
      exact ⟨k, v, hle hv, hR⟩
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
          obtain ⟨v, hv, ha⟩ := readSearch_some_some _ _ _ _ _ _ hread
          refine ⟨rc, v, hv, ?_⟩
          rw [hR]
          unfold attN at ha
          split at ha
          · exact (Option.some.inj ha).symm
          · cases ha

/-- **In every outcome of `game3` the signing log and the cache of the candidates agree.** -/
theorem signInv_game3 (H : Hashes Id) (mode : Mode) (A : Adversary) (o : Outcome3)
    (ho : o ∈ support (game3 H mode A)) : SignInv o.S o.run.signed o.cache := by
  rw [game3_eq_map, support_map] at ho
  obtain ⟨w, hw, rfl⟩ := ho
  simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hw
  obtain ⟨S, -, sec, -, sib, -, z, hz, rfl⟩ := hw
  let amb : QueryImpl (unifSpec + pointSpec) (StateT prfSpec.QueryCache ProbComp) :=
    unifS (σ := prfSpec.QueryCache) +
      (hashImpl H : QueryImpl pointSpec (StateT prfSpec.QueryCache ProbComp))
  have hamb : ∀ input, True → ∀ entries before, SignInv S entries before →
      ∀ after ∈ support ((amb input).run before), SignInv S entries after.2 := by
    intro input _ entries before hinv after hafter
    have e : after.2 = before := by
      rcases input with n | point
      · simp only [add_apply_inl, unifS, QueryImpl.add_apply_inl, QueryImpl.liftTarget_apply,
          QueryImpl.id'_apply, StateT.run_monadLift, monadLift_self, bind_pure_comp,
          MonadAttach.support_map, support_liftM, OracleQuery.input_query, OracleQuery.cont_query,
          Set.range_id, Set.image_univ, Set.mem_range, amb] at hafter
        obtain ⟨y, rfl⟩ := hafter
        rfl
      · simp only [amb, hashImpl, QueryImpl.add_apply_inr, StateT.run_pure, support_pure,
          Set.mem_singleton_iff] at hafter
        rw [hafter]
    rw [e]
    exact hinv
  have h0 : SignInv S [] ∅ := by
    refine ⟨?_, ?_⟩ <;> simp
  have key := QueryImpl.holds_of_mem_support_run_add_stateful_withLogging amb
    ⟨sgn3 H mode S sec sib⟩ (fun _ => True) (SignInv S) hamb
    (fun M entries before hinv after hafter =>
      sgn3_signInv H mode S sec sib M entries before hinv after hafter) _
    (allQueriesSatisfy_of_forall (by rintro (_ | _) <;> trivial) _) [] ∅ h0 z hz
  simpa [dataO] using key

end BonsaiProof.Compression
