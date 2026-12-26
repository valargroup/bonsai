import BonsaiProof.Compression.ProfileTHits
import BonsaiProof.Compression.LiteReduction

/-!
# Removing both vector hashes from the Lite residual

Every changed T vector in extraction has an execution interval in
verification, including after private precomputation. Thus one charge
covers both T roles. The public hash changes that remain use BLAKE2s.
-/

open OracleSpec OracleComp ENNReal

namespace BonsaiProof.Compression.Lite

open BonsaiSpec.Scheme BonsaiSpec.Lite BonsaiSpec.Security.Compression
  BonsaiSpec.Security.Lite SchemeGame Scheme.ProfileExtraction ProfileTables
  Generic.MerkleExtraction ProfileVisits

variable (g : Table) (k : profile.Key) (sig : Bytes)

def ShortFors (D : Digest512) : Prop :=
  let H := atHash g
  let a := forest profile D
  let F := forsLeafAt profile H k.S a
  let P := forsParentAt profile H k.S a
  let secret := fun i => (profile.F H k.S (a.forsSecret i) k.seed).run
  let X := fun t => 2 ^ forsHeight * (t : Fin profile.forsTreeCount).val + index profile D t
  (∃ t j L R, PathCollision P (node (fun x => F x (secret x)) P) 0 (X t)
    (F (X t) (secretAt profile sig t)) (pathAt profile sig t) j L R) ∨
  (∃ t, secretAt profile sig t ≠ secret (X t) ∧
    F (X t) (secretAt profile sig t) = F (X t) (secret (X t)))

def ShortLeaf (r : Frame) (signed v : Node18) : Prop :=
  let H := atHash g
  let d := digitsAt profile H k.S sig r v
  let F := stepAt H k r
  let start := startAt H k r
  let σ := supplied profile sig r
  let issued := firstDigits H profile k.S r.pos signed
  (v ≠ signed ∧ issued = some d) ∨
  ∃ i : Chain, (vec d)[i] = 0 ∧ Hidden issued i ∧
    σ i ≠ start i ∧ F i (σ i) = F i (start i)

def ShortChange (D : Digest512) : Prop :=
  let H := atHash g
  let trees := treesFor profile H k D
  (ShortFors g k sig D ∧ profile.accepts k.mode D = true) ∨
  ∃ j r v, (frames profile profile.layers (profile.index D) profile.forsEnd)[j]? = some r ∧
    Generic.HypertreeExtraction.climb ((route profile H k.S sig trees D).take j)
      (forsKey profile H k.S sig D) = some v ∧
    EventWith profile H k.S sig r (trees r) v (ShortLeaf g k sig r (trees r).signed v)

private theorem vector_ne {α : Type} {n : ℕ} {x y : Fin n → α} (h : x ≠ y) :
    Vector.ofFn x ≠ Vector.ofFn y := by
  intro e
  apply h
  funext i
  simpa using congrArg (fun v : Vector α n => v[i]) e

theorem split_change (r : Transcript scheme) (D : Digest512) (he : Extracted g r D)
    (hc : Changed g r.key r.sig D) :
    ProfileT.Hit profile g r ∨ ShortChange g r.key r.sig D := by
  obtain ⟨hg, -, hs, msg, hm, hd, -⟩ := he
  let k : profile.Key := r.key
  let H := atHash g
  rcases hc with ⟨⟨hne, heq⟩ | hf, ha⟩ | ⟨j, b, v, hj, hv, hvalid, hl⟩
  · left
    intro t ht
    obtain ⟨-, h, -⟩ := verify_calls profile r.sig k _ _ _ D hs hm hd hg ht
    have e : roots profile H k.S r.sig D = Vector.ofFn (forged profile H k.S r.sig D) := by
      simp only [roots, Vector.idRun_ofFnM, Id.run_bind, Scheme.SpecLemmas.rootFromPath_run]
      rfl
    rw [e] at h
    exact ⟨forest profile D, .inl ⟨_, vector_ne hne, heq, h⟩⟩
  · exact .inr (.inl ⟨hf, ha⟩)
  · rcases hl with ⟨hb, ⟨hne, heq⟩ | hsmall⟩ | hp
    · left
      intro t ht
      obtain ⟨-, -, h⟩ := verify_calls profile r.sig k _ _ _ D hs hm hd hg ht
      obtain ⟨-, -, hw, -⟩ := loop profile k.S r.sig (treesFor profile H k D) _ _ _ _ h
        j b v hj hv hvalid
      erw [verified_endpoints H k r.sig b _] at hw
      have e : ProfileT.endsAt profile H k b.pos =
          Vector.ofFn (fun i => stepAt H k b i (startAt H k b i)) := by
        simp only [ProfileT.endsAt, Profile.chainValues, Vector.idRun_ofFnM]
        rfl
      refine ⟨b.pos, .inr ?_⟩
      rw [e]
      exact ⟨_, vector_ne hne, heq, hw⟩
    · exact .inr (.inr ⟨j, b, v, hj, hv, hvalid, .inl ⟨hb, hsmall⟩⟩)
    · exact .inr (.inr ⟨j, b, v, hj, hv, hvalid, .inr hp⟩)

def ShortResidual (z : Transcript scheme × Cache) :=
  DigestTrace.Prepared g z.1 z.2 ∨
  (∃ D, Extracted g z.1 D ∧ ShortChange g z.1.key z.1.sig D) ∨ OpeningGuess g z.1

theorem split_vector (z : Transcript scheme × Cache) (h : Residual g z) :
    ProfileT.Hit profile g z.1 ∨ ShortResidual g z := by
  rcases h with hp | ⟨D, he, hc⟩ | ho
  · exact .inr (.inl hp)
  · exact (split_change g _ _ he hc).imp_right fun hs => .inr (.inl ⟨D, he, hs⟩)
  · exact .inr (.inr (.inr ho))


/-- A bound in the original Lite game. All vector-hash matches together
cost one node per paid query. The two wide errors are for the real
record and the privately extended record, respectively. No independence
between those records is required. -/
theorem advantage_le_short (mode : Mode) {A : Adversary} {q n : ℕ}
    (ha : scheme.QueryBound A q n) (hn : n ≤ 2 ^ 21) (hq : q + 2 ^ 116 ≤ 2 ^ 143) :
    scheme.advantage mode A ≤ q * ((charge mode n : ℝ≥0∞) / 2 ^ 154) +
      ((1 / 2 ^ 144 * q + 1 / 2 ^ 222 +
        (avg fun g => Pr{let z ← transcriptAt scheme g mode A}[ShortResidual g z])) +
          1 / 2 ^ 222) := by
  refine (advantage_le_residual mode ha hn hq).trans
    (add_le_add le_rfl (add_le_add ?_ le_rfl))
  refine le_trans ?_ (add_le_add (ProfileT.lite_hit_le mode ha hq hn) le_rfl)
  rw [← avg_add]
  exact avg_mono fun g => (prEvent_mono _ _ _ (split_vector g)).trans (prEvent_or_le _ _ _)

end BonsaiProof.Compression.Lite
