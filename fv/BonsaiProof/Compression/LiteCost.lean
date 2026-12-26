import BonsaiSpec.Security.Lite
import BonsaiProof.Compression.SchemeGame
import BonsaiProof.Compression.Simulator

/-! # The minimum cost of a successful Lite verification

Even the mandatory inner and outer message hashes alone cost two compressions.
This handles the zero-query endpoint of an advantage bound with no additive error.
-/

open OracleSpec OracleComp ENNReal

namespace BonsaiProof.Compression.Lite

open BonsaiSpec.Scheme BonsaiSpec.Security.Compression BonsaiSpec.Security.Lite
  BonsaiSpec.Lite SchemeGame

private theorem pair_cost (x y msg : Bytes) (f : Digest512 → Bytes)
    (k : Digest512 → OracleComp Adv Bool) {q : ℕ}
    (h : IsQueryBoundP ((hashWith compressB 64 #[] x msg) >>= fun d =>
      hashWith compressB 64 #[] y (f d) >>= k) IsCompQ q) : 2 ≤ q := by
  obtain ⟨_, hk⟩ := hash_bound_b _ _ _ _ q h
  have h2 := (hash_bound_b _ _ _ k _ (hk (Vector.replicate 64 0))).1
  omega

theorem digest_cost (R S : profile.Value) (pk msg : Bytes)
    (k : Digest512 → OracleComp Adv Bool) {q : ℕ}
    (h : IsQueryBoundP (profile.digest hashes R S pk msg >>= k) IsCompQ q) :
    2 ≤ q := by
  simp only [Profile.digest, hashes, bind_assoc] at h
  exact pair_cost _ _ _ (fun d => R.toArray ++ S.toArray ++ d.toArray) k h

theorem reject_of_low_cost {pk ctx M sig : Bytes} {q : ℕ} (hq : q < 2)
    (h : IsQueryBoundP (profile.verify hashes pk ctx M sig : OracleComp Adv Bool)
      IsCompQ q) :
    (profile.verify hashes pk ctx M sig : OracleComp Adv Bool) = pure false := by
  unfold Profile.verify at h ⊢
  split
  · rfl
  · rename_i he
    rw [ite_eq_right he] at h
    cases hm : messageWithContext ctx M with
    | none => rfl
    | some msg =>
      rw [hm] at h
      exact absurd (digest_cost _ _ _ _ _ h) (Nat.not_le.mpr hq)

theorem advantage_eq_zero (mode : Mode) {A : Adversary} {q qs : ℕ}
    (hA : scheme.QueryBound A q qs) (hq : q < 2) : scheme.advantage mode A = 0 :=
  advantage_eq_zero_of_reject (P := scheme) (fun hq h => reject_of_low_cost hq h) mode hA hq

end BonsaiProof.Compression.Lite
