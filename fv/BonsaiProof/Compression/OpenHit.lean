import BonsaiProof.Compression.HiddenOpenDefer
import BonsaiProof.Compression.HonestShape

/-!
# T-openPRE in the compression model: the logged points of a class in the ideal end

In the ideal end of the hop with openings (`idealO pt sec` of `HiddenOpen.lean`), a program
whose compressions with the honest owner are outside a class logs the points of the class at
its own compression queries (the owner `false`).

- `SafeOO cls`: a compression with the honest owner is outside the class.
- `logOutside_idealO`: in the ideal run of a program whose compressions with the honest owner
  are outside the class, the logged points of the class are compression queries of the program.
- `countP_of_logOutside`: under `LogOutside`, the logged points of the class are those of the
  program.
-/

open OracleSpec OracleComp ENNReal

namespace BonsaiProof.Compression

open BonsaiSpec BonsaiSpec.Scheme BonsaiSpec.Security BonsaiSpec.Security.Compression
  BonsaiProof.ROM

section Hit

variable {I Sct : Type} [DecidableEq I] {pt : I → Sct → Input UInt32} {sec : I → Sct}
  {hit : Vector UInt32 8 → Vector UInt32 8 → Prop}

variable {ε : ℝ≥0∞}

/-- A compression with the honest owner is outside the class. -/
def SafeOO (cls : Security.Compression.Query → Bool) : (ooSpec I Sct).Domain → Prop :=
  fun t => ∀ x, t = .inl (.inr (true, x)) → cls x = false

/-- In the ideal run of a program whose compressions with the honest owner are outside the
class, the logged points of the class are compression queries of the program. -/
theorem logOutside_idealO {cls : Security.Compression.Query → Bool} {α : Type}
    {oa : OracleComp (ooSpec I Sct) α} (h : AllQueriesSatisfy oa (SafeOO (Sct := Sct) cls))
    {st : OState I}
    (hs : LogOutside cls st.1.1) {z : α × OState I}
    (hz : z ∈ support ((simulateQ (idealO pt sec) oa).run st)) : LogOutside cls z.2.1.1 := by
  induction oa using OracleComp.inductionOn generalizing st with
  | pure a =>
    rw [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    rwa [hz]
  | query_bind t k ih =>
    rw [allQueriesSatisfy_query_bind_iff] at h
    rw [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at hz
    obtain ⟨y, hy, hz⟩ := hz
    refine ih y.1 (h.2 y.1) ?_ hz
    rcases t with t | i | i
    · rw [idealO_run_inl, support_map] at hy
      obtain ⟨w, hw, rfl⟩ := hy
      change LogOutside cls w.2
      rcases step_cases t st.1.1 hw with e | ⟨o, x, u, ht, -, e⟩
      · rw [e]
        exact hs
      · rw [e]
        intro e' he' hc
        rcases List.mem_cons.mp he' with rfl | he'
        · cases o with
          | false => rfl
          | true => exact absurd hc (by rw [h.1 x (by rw [ht])]; simp)
        · exact hs e' he' hc
    · rw [idealO_run_hid] at hy
      split_ifs at hy
      · rw [support_map] at hy
        obtain ⟨u, -, rfl⟩ := hy
        exact hs
      · rw [support_pure, Set.mem_singleton_iff] at hy
        rw [hy]
        exact hs
    · rw [idealO_run_open] at hy
      split_ifs at hy <;> rw [support_pure, Set.mem_singleton_iff] at hy <;> rw [hy]
      · unfold openStep
        split_ifs
        · exact hs
        · exact hs
      · exact hs
      · exact hs

omit [DecidableEq I] in
/-- Under `LogOutside`, the logged points of the class are those of the program. -/
theorem countP_of_logOutside {cls : Security.Compression.Query → Bool} {s : OCache}
    (h : LogOutside cls s) :
    (s.log.countP fun e => cls e.2) = s.log.countP fun e => !e.1 && cls e.2 := by
  refine List.countP_congr fun e he => ?_
  cases hc : cls e.2
  · simp
  · simp [h e he hc]

end Hit

end BonsaiProof.Compression
