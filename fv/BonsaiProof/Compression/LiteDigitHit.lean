import BonsaiProof.Compression.LiteDigit

/-!
# The digit hit in the real Lite game

The layer prefix fixes which node the verifier sees. For a different
node at that WOTS key, a match to the first qualifying digest is paid
at the single G compression on the verifying input.
-/

open OracleComp OracleSpec ENNReal

namespace BonsaiProof.Compression.Lite

open BonsaiSpec.Scheme BonsaiSpec.Lite BonsaiSpec.Security.Compression
  BonsaiSpec.Security.Lite SchemeGame Scheme.ProfileExtraction ProfileTables ProfileVisits

variable (g : Table)

def DigitHit (t : Transcript scheme) :=
  let k : profile.Key := t.key
  ∃ D, Extracted g t D ∧ ∃ j r v,
    (frames profile profile.layers (profile.index D) profile.forsEnd)[j]? = some r ∧
    Generic.HypertreeExtraction.climb
      ((route profile (atHash g) k.S t.sig (treesFor profile (atHash g) k D) D).take j)
      (forsKey profile (atHash g) k.S t.sig D) = some v ∧
    let d := digitsAt profile (atHash g) k.S t.sig r v
    profile.validWotsDigits d = true ∧
    v ≠ (treesFor profile (atHash g) k D r).signed ∧ issuedAt (atHash g) k D r = some d

theorem digit_trace (t : Transcript scheme) (s : Cache)
    (hw : Saw g s (profile.verify hashes (Profile.Key.public t.key) t.ctx t.msg t.sig))
    (h : DigitHit g t) :
    ∃ x, s.cache x ≠ none ∧ MatchCell digitAim x g t.key := by
  obtain ⟨D, ⟨hg, -, hs, msg, hm, hd, -⟩, j, b, v, hj, hv, hvalid, hn, hi⟩ := h
  let k : profile.Key := t.key
  obtain ⟨-, -, hx⟩ := verify_calls profile t.sig k _ _ _ D hs hm hd hg hw
  have ha := loop profile k.S t.sig (treesFor profile (atHash g) k D) _ _ _ _ hx
    j b v hj hv hvalid
  refine ⟨_, saw_digit g k ha.1, D, b, v, be32At t.sig b.off, List.mem_of_getElem? hj,
    hn, rfl, ?_⟩
  exact hi.trans (congrArg some (G_at g k b.pos v (be32At t.sig b.off)))

theorem digit_hit_le (mode : Mode) {A : Adversary} {q n : ℕ} (ha : scheme.QueryBound A q n) :
    (avg fun g => Pr{let z ← transcriptAt scheme g mode A}[DigitHit g z.1]) ≤
      q * (1 / 2 ^ 144) :=
  matches_le digit_public mode ha DigitHit digit_trace

end BonsaiProof.Compression.Lite
