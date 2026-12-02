module

public import Zpq.Reduction
public import Zpq.FixedSum

@[expose] public section
namespace Zpq.Game

/-- Read the encoding digests of a verified transcript entry using only already
sampled SHA replies. A missing dependency adds no target. The bounds apply even
to arbitrary starting tables and logs. -/
def recordedEncodings (st : Tables) (pk : Bytes) (entry : Bytes × Bytes) : List Bytes :=
  let read : Hashes Option := ⟨(st.short.lookup ·), (st.long.lookup ·)⟩
  let enc := ((verifiedEncodings read pk entry.1 entry.2).join).getD []
  (enc.take 4).filter (fun b => b.length == 20)

private theorem entries_length (st : Tables) (pk : Bytes) (log : Transcript) :
    (log.flatMap (recordedEncodings st pk)).length ≤ 4*log.length := by
  induction log with
  | nil => simp
  | cons entry rest ih =>
    have h : (recordedEncodings st pk entry).length ≤ 4 := by
      unfold recordedEncodings
      exact List.length_filter_le .. |>.trans (List.length_take_le ..)
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    omega

/-- Across s signing requests, at most four encoding targets per returned signature.
The log is newest first. In the game that starts with an empty log there can be
at most s entries. -/
def wotsTargets (s : Nat) (pk : Bytes) : Targets := fun log st _ _ =>
  ((log.take s).flatMap (recordedEncodings st pk)).toFinset

private theorem wots_max (s : Nat) (pk : Bytes) (log : Transcript) (st : Tables)
    (long : Bool) (input : Bytes) : (wotsTargets s pk log st long input).card ≤ 4*s := by
  unfold wotsTargets
  exact (List.toFinset_card_le _).trans <| (entries_length _ _ _).trans <|
    Nat.mul_le_mul_left 4 (List.length_take_le ..)

private theorem wots_sizes (s : Nat) (pk : Bytes) (log : Transcript) (st : Tables)
    (long : Bool) (input x : Bytes) (hx : x ∈ wotsTargets s pk log st long input) :
    x.length = 20 := by
  simp only [wotsTargets, List.mem_toFinset, List.mem_flatMap] at hx
  obtain ⟨_, _, mem⟩ := hx
  exact beq_iff_eq.mp ((List.mem_filter.mp mem).2)

/-- The residual game rejects a win on a fresh adversary hash reply matching
one of the verifier-readable encoding digests of earlier signatures. The
ordinary freshness and byte-verification checks still decide all other wins. -/
def withoutEncodingHits (s : Nat) (adversary : Bytes → Strategy s q) : Coins Bool :=
  withKeys (fun secret prf pk =>
    abortOn (freshHit (wotsTargets s pk)) secret prf pk [] (adversary pk))

theorem encodingHitReduction (adversary : Bytes → Strategy s q) :
    probability (experiment adversary) ≤ probability (withoutEncodingHits s adversary) +
      (q:ℚ) * (4*s) / 2^160 := by
  simpa [withoutEncodingHits] using
    removeFreshHits (wotsTargets s) (4*s) (wots_max s) (wots_sizes s) adversary

end Zpq.Game
end
