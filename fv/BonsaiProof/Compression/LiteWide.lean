import BonsaiProof.Numerics.IcmEvents
import BonsaiProof.Compression.ProfileB
import BonsaiProof.Compression.LiteOrigin
import BonsaiProof.Compression.ItsrBad

/-!
# Charging full-width coincidences on the real record

A paid call costs at most one BLAKE2b block. A valid signing request
costs at most the profile bound, and an invalid context costs nothing.
This is an upper bound on distinct recorded blocks even if every request
exhausts the counter. The standard pair and initial-value estimates
therefore apply directly to the real cache.
-/

open OracleSpec OracleComp ENNReal

namespace BonsaiProof.Compression

open BonsaiSpec.Scheme BonsaiSpec.Security.Compression BonsaiSpec.Security.Lite
  SchemeGame ROM

namespace ProfileB

def owned : Budget (OracleComp Spec) where
  B n x := IsQueryBoundP x (isCompB · = true) n
  pure' _ := isQueryBoundP_pure _ _ _
  bind' h hf := isQueryBoundP_bind h fun x _ => hf x
  mono h ha := ha.mono h

theorem tagged_count {α : Type} {a : OracleComp gameSpec α} {n : ℕ} (ha : B n a) :
    owned.B n (tagged true a) := by
  refine ha.simulateQ_of_step (impl := tagImpl compSpec true) (q := (isCompB · = true))
    ?_ ?_
  · rintro (i | x) _ <;> exact (isQueryBoundP_query_iff _ _ _).2 fun _ => Nat.one_pos
  rintro (i | x) ht
  · exact (isQueryBoundP_query_iff _ _ _).2 fun h => by simp [isCompB] at h
  · refine (isQueryBoundP_query_iff _ _ _).2 fun h => absurd ?_ ht
    cases x <;> simp [isCompB, isBq] at *

abbrev logs := owned.writerT (QueryLog BonsaiSpec.Security.Games.signSpec)

variable (p : Profile)

theorem direct (k : p.Key) (t : Adv.Domain) (ht : isCompQuery t = true) :
    logs.B 1 (record (ofProfile p) k t) := by
  rcases t with (n | x) | q <;> cases ht
  change IsQueryBoundP (record (ofProfile p) k (.inl (.inr x))).run (isCompB · = true) 1
  simp [record, tagImpl, isQueryBoundP_map_iff, isQueryBoundP_query_iff]

theorem request (k : p.Key) (t : Adv.Domain) (ht : isSignQuery t = true)
    (hl : ¬ isLongSignQuery t = true) :
    logs.B (signCost p) (record (ofProfile p) k t) := by
  rcases t with (i | x) | ⟨ctx, M⟩ <;> try cases ht
  have hm : ∀ m, messageWithContext ctx M = some m → m.size < 2 ^ 64 := by
    intro m e
    simp [isLongSignQuery, e, signLengthBound] at hl
    exact Nat.lt_of_not_ge (of_decide_eq_false hl)
  change owned.B _ (record (ofProfile p) k (.inr (ctx, M))).run
  erw [record, QueryImpl.add_apply_inr, QueryImpl.run_withLogging_apply, bind_pure_comp]
  exact owned.map _ (tagged_count (sign p k ctx M hm))

theorem other (k : p.Key) (t : Adv.Domain) (hc : ¬ isCompQuery t = true)
    (hs : ¬ isSignQuery t = true) :
    logs.B 0 (record (ofProfile p) k t) := by
  change IsQueryBoundP (record (ofProfile p) k t).run (isCompB · = true) 0
  rcases t with (i | x) | ⟨ctx, M⟩
  · change owned.B 0 ((fun a => (a, ([] : QueryLog BonsaiSpec.Security.Games.signSpec))) <$>
      (liftM (Spec.query (.inl i)) : OracleComp Spec _))
    apply owned.map
    change IsQueryBoundP (liftM (Spec.query (.inl i)) : OracleComp Spec _) (isCompB · = true) 0
    exact (isQueryBoundP_query_iff _ _ _).2 fun h => by simp [isCompB] at h
  · exact (hc rfl).elim
  · simp [isSignQuery] at hs
    have he : messageWithContext ctx M = none := by simp [messageWithContext, hs.not_ge]
    erw [record, QueryImpl.add_apply_inr, QueryImpl.run_withLogging_apply, bind_pure_comp, isQueryBoundP_map_iff]
    change IsQueryBoundP (tagged true (p.sign hashes k ctx M)) _ _
    simp [Profile.sign, he, tagged]

variable {q n : ℕ} {A : Adversary}

theorem checked (ha : (ofProfile p).QueryBound A q n) (k : p.Key) :
    logs.B (q + n * signCost p)
      (simulateQ (record (ofProfile p) k) ((ofProfile p).checked A k.public)) := by
  let a := (ofProfile p).checked A k.public
  have h1 := profile_checked_bound p A k.public _ (fun t ht => by
    rcases t with (i | x) | x <;> simp [isCompQuery, isSignQuery] at *) (ha.sign k.public)
  have h2 := profile_checked_bound p A k.public _ (fun t ht => by
    rcases t with (i | x) | x <;> simp [isCompQuery, isLongSignQuery] at *) (ha.signLength k.public)
  have h := logs.simulateQ_bind₂ (record (ofProfile p) k)
    (isCompQuery · = true) (isSignQuery · = true) (isLongSignQuery · = true) (signCost p)
    (direct p k) (request p k) (other p k)
    (fun t ht => by rcases t with (i | x) | x <;> simp [isCompQuery, isSignQuery] at *)
    a pure pure (fun x _ _ => logs.mono (Nat.zero_le _) (logs.pure' x))
    (N := q) (by rw [bind_pure]; exact ha.comp _) h1 h2
  rwa [bind_pure] at h

theorem length (mode : Mode) (ha : (ofProfile p).QueryBound A q n)
    {z : Bool × Cache} (hz : z ∈ support (run (ofProfile p) mode A)) :
    (bLog z.2.log).length ≤ setup p + (q + n * signCost p) := by
  have hb : owned.B (setup p + (q + n * signCost p)) (program (ofProfile p) mode A) := by
    unfold program
    refine owned.bind' (tagged_count (keyGen p mode)) fun k => ?_
    rw [bind_pure_comp]
    exact owned.map _ (checked p ha k)
  simpa [OwnedCache.empty, bLog] using length_bLog_le_of_mem_support_run hb _ hz

end ProfileB

namespace Lite

open BonsaiSpec.Lite ProfileB BonsaiProof.Numerics.IcmEvents

theorem wide_space {q n : ℕ} (hq : q + 2 ^ 116 ≤ 2 ^ 143) (hn : n ≤ 2 ^ 21) :
    setup profile + (q + n * signCost profile) ≤ 2 ^ 144 := by
  have h : setup profile + 2 ^ 21 * signCost profile ≤ 2 ^ 130 := by decide +kernel
  have := Nat.mul_le_mul_right (signCost profile) hn
  omega

set_option exponentiation.threshold 512 in
/-- Full-width exceptions in the original Lite experiment. The limit on
signing requests covers both proposed frontiers. The compression budget
premise is the range where the advantage bound is below the trivial ceiling. -/
theorem wide_bound (mode : Mode) {A : Adversary} {q n : ℕ}
    (ha : scheme.QueryBound A q n) (hq : q + 2 ^ 116 ≤ 2 ^ 143) (hn : n ≤ 2 ^ 21) :
    Pr{let z ← run scheme mode A}[Bad512 z.2] ≤ 1 / 2 ^ 222 := by
  refine (prEvent_bad512_owned_le (program scheme mode A) (N := 2 ^ 144)
    (fun _ hz => (ProfileB.length profile mode ha hz).trans (wide_space hq hn))).trans ?_
  let N : ℕ := 2 ^ 144
  refine le_trans ?_ (natCast_mul_inv_le (n := N*N + (N + (N*N + N*N))) (k := 512) (by decide))
  simp only [N, Nat.cast_add, Nat.cast_one]
  exact le_of_eq (by ring)

end Lite
end BonsaiProof.Compression
