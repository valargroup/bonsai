import BonsaiProof.Compression.LiteEndpointHit
import BonsaiProof.Compression.LiteParent

/-!
# Matching an honest parent or a derived sibling

The child pair at a computed parent differs by the extraction lemma.
At a derived sibling the verifier computes a parent at index one, above
the built slice. There is no honest pair at that address. Both cases
therefore give a target for the same single-cell estimate.
-/

open OracleComp OracleSpec ENNReal

namespace BonsaiProof.Compression.Lite

open BonsaiSpec.Scheme BonsaiSpec.Lite BonsaiSpec.Security.Compression
  BonsaiSpec.Security.Lite SchemeGame Scheme.ProfileExtraction ProfileTables ProfileVisits
  Generic.MerkleExtraction Generic.PrunedExtraction TreeStable

variable (g : Table) (k : profile.Key) {s : Cache}

theorem frame_layer {p : Profile} {ls : List Layer} {j : UInt32} {off : ℕ} {r : Frame}
    (hr : r ∈ frames p ls j off) : r.l ∈ ls := by
  induction ls generalizing j off with
  | nil => simp [frames] at hr
  | cons l ls ih =>
    rcases List.mem_cons.mp hr with rfl | ht
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih ht)

def PaidParent (s : Cache) := ∃ x, s.cache x ≠ none ∧ MatchCell parentAim x g k

theorem witness (r : Region) (hr : r.valid) (j i : ℕ) (L R : profile.Value)
    (hj : j+1 ≤ 31) (hi : Region.active (r.built k.mode) (j+1) i)
    (hw : Saw g s (profile.parent hashes k.S r.addr (j+1) i L R))
    (hn : i < 2^(r.built k.mode-(j+1)) → (L,R) ≠ pair (r.data g k) (r.built k.mode) j i)
    (he : (r.data g k).parent (j+1) i L R = value (r.data g k) (r.built k.mode) (j+1) i) :
    PaidParent g k s := by
  unfold Profile.parent at hw
  rw [Array.append_assoc] at hw
  have h := saw_short g k (a := r.addr (j+1) i) (data := L.toArray ++ R.toArray) (.inr (by simp; rfl)) hw
  exact ⟨_, h, r, j, i, L, R, hr, hj, hi, rfl, hn, (H_at g k r.addr _ _ L R).symm.trans he⟩

theorem computed_hit (r : Region) (hr : r.valid) {j i : ℕ} {L R x : profile.Value}
    {auth : List profile.Value} {w : ℕ → ℕ → profile.Value}
    (hw : Saw g s (rootFromPath (profile.parent hashes k.S r.addr) 0 i x auth))
    (hc : PathCollision (r.data g k).parent w 0 i x auth j L R)
    (hj : j+1 ≤ 31) (hi : i / 2^(j+1) < 2^(r.built k.mode-(j+1)))
    (hv : ∀ n, w j n = value (r.data g k) (r.built k.mode) j n) : PaidParent g k s := by
  have h := collision_step profile g k.S r.addr hw hc
  refine witness g k r hr j _ L R hj (.inl hi) h ?_ ?_
  · intro _
    unfold pair
    rw [← hv, ← hv]
    simpa only [Nat.zero_add] using hc.ne
  · have he := hc.eq
    simp only [Nat.zero_add, hv] at he
    exact he.trans (isParent_of_lt_built _ _ _ _ hi).symm

theorem sibling_hit (r : Region) (hr : r.valid) {j i : ℕ} {x : profile.Value}
    {auth : List profile.Value}
    (hw : Saw g s (rootFromPath (profile.parent hashes k.S r.addr) 0 i x auth))
    (hb : r.built k.mode ≤ j+1) (hj : j+1 < auth.length) (hl : j+1 ≤ 31)
    (hi : i / 2^(j+1) = 1)
    (he : Generic.MerkleExtraction.nodeAt (r.data g k).parent 0 i x auth (j+1) =
      (r.data g k).sibling (j+1)) : PaidParent g k s := by
  have hw' := path_step profile g k.S r.addr _ _ _ _ hw j (by omega)
  rw [nodeAt_succ _ _ _ _ _ _ (by omega), Nat.zero_add, hi] at he
  simp only [Nat.zero_add, hi] at hw'
  refine witness g k r hr j 1 _ _ hl (.inr ⟨hb, rfl⟩) hw' ?_ ?_
  · rw [Nat.sub_eq_zero_of_le hb, pow_zero]
    exact fun h => (Nat.lt_irrefl _ h).elim
  · exact he.trans (prunedNode_sibling _ _ _ _ hb (by decide)).symm


theorem parent_trace (t : Transcript scheme) (D : Digest512)
    (he : Extracted g t D) (hp : ParentChange g t.key t.sig D) : PublicHit parentAim g t := by
  intro s hw
  let k : profile.Key := t.key
  obtain ⟨hg, -, hs, msg, hm, hd, -⟩ := he
  obtain ⟨ho, -, ht⟩ := verify_calls profile t.sig k _ _ _ D hs hm hd hg hw
  rcases hp with ⟨i, j, L, R, hc⟩ | ⟨n, r, v, hn, hv, hd, he⟩
  · have hp := (saw_opening g k D t.sig i ho).2
    have hj : j < 10 := by
      have := hc.lt
      simp only [pathAt, Profile.pathAt, List.length_map, List.length_range] at this
      exact this
    have hi : 2^forsHeight * i.val + index profile D i < 17408 := (absoluteIndex profile D i).isLt
    let a := Region.forest (forest profile D)
    refine computed_hit g k a trivial hp hc (by omega) ?_ ?_
    · change _ < 2^(32-(j+1))
      exact (lt_of_le_of_lt (Nat.div_le_self _ _) hi).trans_le
        ((show 17408 ≤ 2^22 by decide).trans (Nat.pow_le_pow_right (by decide) (by omega)))
    · intro n
      have hlt : j < a.built k.mode := by change j < 32; omega
      exact (prunedNode_of_le _ _ _ _ hlt.le (.inr hlt)).symm
  · have hl := frame_layer (List.mem_of_getElem? hn)
    have height := Region.dimensions hl k.mode
    let a := Region.tree r.l r.pos.tree
    have ha : a.valid := hl
    have hlen : (path profile t.sig r).length = r.l.fullHeight := by simp [path, Profile.pathAt]
    have hw' := (loop profile k.S t.sig (treesFor profile (atHash g) k D) _ _ _ _
      ht n r v hn hv hd).2.2.2
    rcases he with ⟨-, hf⟩ | ⟨j, L, R, hi, hc⟩ | ⟨h, hb, hj, hi, hh⟩
    · cases hf
    · have hj := hc.lt
      refine computed_hit g k a ha hw' hc (by omega) hi (fun _ => rfl)
    · change r.l.built k.mode ≤ h at hb
      cases h with
      | zero => omega
      | succ j => exact sibling_hit g k a ha hw' hb hj (by omega) hi hh

theorem short_public : Public (PairAim (PairAim digitAim endpointAim) parentAim) := by
  apply fg_public.union parent_public
  intro g k x y z h hz
  have ht := (parent_format g k x hz).2
  rcases h with ⟨D, r, v, c, -, -, rfl, -⟩ | ⟨i, w, rfl, -⟩
  · exact absurd ht (by change counter 62 ≠ counter 122; decide)
  · simp only [endpointInput, finalS, Vector.size_toArray] at ht
    exact absurd ht (by decide)

def ShortHit (t : Transcript scheme) :=
  ∃ D, Extracted g t D ∧ ShortChange g t.key t.sig D

theorem short_hit_le (mode : Mode) {A : Adversary} {q n : ℕ} (ha : scheme.QueryBound A q n) :
    (avg fun g => Pr{let z ← transcriptAt scheme g mode A}[ShortHit g z.1]) ≤
      q * (1 / 2 ^ 144) := by
  refine matches_le short_public mode ha ShortHit ?_
  intro g t s k hw h
  obtain ⟨D, he, hc⟩ := h
  apply pair_trace g t hw
  rcases split_fg g t D he hc with hd | hf | hp
  · exact .inl fun _ h => pair_trace g t h (.inl fun _ hw => digit_trace g t _ hw hd)
  · exact .inl fun _ h => pair_trace g t h (.inr hf)
  · exact .inr (parent_trace g t D he hp)


/-- After paying for all public matches, two events remain. Either a paid
call prepared a digest later selected by the signer or verification used
a start that the signer never opened. -/
def PrivateEvent (z : Transcript scheme × Cache) :=
  DigestTrace.Prepared g z.1 z.2 ∨ OpeningGuess g z.1

theorem short_residual_le (mode : Mode) {A : Adversary} {q n : ℕ} (ha : scheme.QueryBound A q n) :
    (avg fun g => Pr{let z ← transcriptAt scheme g mode A}[ShortResidual g z]) ≤
      q * (1 / 2 ^ 144) + (avg fun g => Pr{let z ← transcriptAt scheme g mode A}[PrivateEvent g z]) := by
  refine le_trans ?_ (add_le_add (short_hit_le mode ha) le_rfl)
  rw [← avg_add]
  refine avg_mono fun g => le_trans ?_ (prEvent_or_le _ _ _)
  refine prEvent_mono _ _ _ fun z h => ?_
  rcases h with h | h | h
  · exact .inr (.inl h)
  · exact .inl h
  · exact .inr (.inr h)

/-- Unconditional reduction in the original byte game. The first term
is coverage. The next two query units cover all changed public inputs,
one for both vector lengths and one for all three short-hash roles.
The final two wide errors cover the two BLAKE2b logs. -/
theorem advantage_le_private (mode : Mode) {A : Adversary} {q n : ℕ}
    (ha : scheme.QueryBound A q n) (hn : n ≤ 2 ^ 21) (hq : q + 2 ^ 116 ≤ 2 ^ 143) :
    scheme.advantage mode A ≤ q * ((charge mode n : ℝ≥0∞) / 2 ^ 154) +
      2 * (q * (1 / 2 ^ 144)) +
      (avg fun g => Pr{let z ← transcriptAt scheme g mode A}[PrivateEvent g z]) +
      2 * (1 / 2 ^ 222) := by
  refine (advantage_le_short mode ha hn hq).trans (le_trans
    (add_le_add le_rfl (add_le_add (add_le_add le_rfl (short_residual_le mode ha)) le_rfl)) ?_)
  exact le_of_eq (by ring)

end BonsaiProof.Compression.Lite
