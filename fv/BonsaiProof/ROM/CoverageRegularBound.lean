import BonsaiProof.ROM.CoverageRegularGuess
import BonsaiProof.ROM.CoverageIdeal

/-!
# FORS coverage in the adaptive game, regular keys (B3)

The statement `CoverageBound .regular` of `BonsaiProof/ROM/SecretsSplit.lean` with an explicit
bound.

**Headlines.** For an adversary of cost at most `q` with at most `qs ≤ 2^21` signing queries
with a valid context:

- `coverageBound_regular_sharp`: the bound is
  `q / 2^162 + (q / 2^160 + q / 2^320) + q / (2^160 - (q + 2^32)) + 3 (q + 2^32 qs)² / 2^513`,
  which is infinite when the truncated denominator is zero;
- `coverageBound_regular`: the bound is
  `45/16 · q / 2^160 + q / 2^320 + 3 (q + 2^32 qs)² / 2^513`, and the last term is at most
  `2^-189` for `q ≤ 2^160` (`regularCoverEta_le`).

**The events** (`regular_events_of_coveredWin`):

1. a query of the adversary or of the final verification is keyed by SK.prf;
2. a first-stage digest equals the first-stage input of an older digest point, or two first-stage
   digests collide: with 1, the state is dirty (`Dirty`). A signing query tries at most `2^32`
   candidates;
3. in a state that is not dirty, the accepted digest point of a signed message was sampled by the
   adversary (`BonsaiProof/ROM/CoverageRegularGuess.lean`);
4. the digest at a point that the adversary or the final verification sampled is covered by the
   live digests at the points that the signing oracle sampled, at most `qs`
   (`prEvent_keptHit_le` with NUM2 for `2^23` live positions).
-/

open OracleSpec OracleComp ENNReal

namespace BonsaiProof.ROM

open BonsaiSpec.Scheme BonsaiSpec.Security.Oracle BonsaiSpec.Security.Games BonsaiProof.Scheme
  BonsaiProof.StandardModel BonsaiProof.Numerics.ForsCoverage BonsaiProof.ROM.Coverage

theorem length_allPositions : allPositions.length = 2 ^ 32 := by
  unfold allPositions
  rw [List.length_map, List.length_range]
  rfl

namespace Coverage

attribute [local irreducible] allPositions

/-! ## The live digests -/

section Live

/-- The live positions. -/
abbrev LivePos := {J : UInt32 // isLive J = true}

/-- A live position among all positions. -/
def livePosEmb : LivePos ↪ Fin (2 ^ 32) :=
  ⟨fun J => ⟨J.1.toNat, J.1.toNat_lt⟩, fun _ _ h =>
    Subtype.ext (UInt32.toNat_inj.mp (Fin.mk.inj h))⟩

/-- There are `2^23` live positions. -/
theorem card_livePos : Fintype.card LivePos = 2 ^ 23 := by
  rw [Fintype.card_subtype]
  exact Sizes.card_isLive

/-- Whether the position of a tag is live. -/
def keepLive (a : Sig (Fin (2 ^ 32)) 18 (2 ^ forsHeight)) : Bool := isLive (UInt32.ofNat a.1.val)

theorem keepLive_digestSig (d : Vector UInt8 64) : keepLive (digestSig d) = true ↔ LiveD d := by
  unfold keepLive digestSig LiveD
  rw [UInt32.ofNat_toNat]

theorem card_liveTags : Fintype.card (LivePos × (Fin 18 → Fin (2 ^ forsHeight))) = 2 ^ 203 := by
  rw [Fintype.card_prod, card_livePos, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  norm_num [forsHeight]

instance : Nonempty (LivePos × (Fin 18 → Fin (2 ^ forsHeight))) :=
  Fintype.card_pos_iff.mp (by rw [card_liveTags]; exact Nat.pow_pos (by norm_num))

/-- The law of the tag of a live digest. -/
noncomputable def liveDraw : ProbComp (Sig (Fin (2 ^ 32)) 18 (2 ^ forsHeight)) :=
  embDraw (liveSig livePosEmb)

theorem prEvent_digestDraw (a : Sig (Fin (2 ^ 32)) 18 (2 ^ forsHeight)) :
    Pr{let b ← digestDraw}[b = a] = 1 / 2 ^ 212 := by
  rw [← prEvent_digestSig_eq a, digestDraw, prEvent_map]

/-- A live digest has the law of a digest conditioned on a live position (PROB1). -/
theorem isCond_live : IsCond digestDraw liveDraw keepLive (1 / 2 ^ 9) where
  kept a ha := by
    have he : a = liveSig livePosEmb (⟨UInt32.ofNat a.1.val, ha⟩, a.2) := by
      refine Prod.ext (Fin.ext ?_) rfl
      change a.1.val = (UInt32.ofNat a.1.val).toNat
      rw [UInt32.toNat_ofNat']
      exact (Nat.mod_eq_of_lt a.1.isLt).symm
    have h1 : Pr{let b ← liveDraw}[b = a] = 1 / 2 ^ 203 := by
      have h := prEvent_embDraw (liveSig_injective (k := 18) (m := 2 ^ forsHeight) livePosEmb)
        (⟨UInt32.ofNat a.1.val, ha⟩, a.2)
      rw [← he, card_liveTags, Nat.cast_pow, Nat.cast_ofNat] at h
      exact h
    rw [prEvent_digestDraw, h1, one_div, one_div, one_div,
      ← ENNReal.mul_inv (Or.inl (by simp)) (Or.inl (by finiteness)), ← pow_add]
  other a ha := by
    refine prEvent_embDraw_of_not_mem fun b hb => ?_
    have : keepLive a = true := by
      rw [← hb]
      change isLive (UInt32.ofNat b.1.1.toNat) = true
      rw [UInt32.ofNat_toNat]
      exact b.1.2
    rw [this] at ha
    cases ha

/-- NUM2 for regular keys: the ideal coverage with `n ≤ 2^21` live signatures is at most
`2^-162`. -/
theorem avgCov₂_live_le {n : ℕ} (hn : n ≤ 2 ^ 21) :
    avgCov₂ digestDraw liveDraw Covered n [] ≤ 1 / 2 ^ 162 := by
  have hdraw : ∀ a, Pr{let b ← digestDraw}[b = a] =
      1 / (Fintype.card (Sig (Fin (2 ^ 32)) 18 (2 ^ forsHeight)) : ℝ≥0∞) := fun a => by
    rw [card_sig_digest, Nat.cast_pow, Nat.cast_ofNat]
    exact prEvent_digestDraw a
  have hnum : avgCoveredFraction livePosEmb 18 (2 ^ forsHeight) n ≤
      ((1 : ℕ) : ℚ) / ((2 ^ 162 : ℕ) : ℚ) := by
    rw [Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat]
    exact avgCoveredFraction_regular_le_sharp _ card_livePos (Fintype.card_fin _) hn
  have h := avgCov₂_le_of_live livePosEmb digestDraw hdraw n (Nat.pow_pos (by norm_num)) hnum
  rwa [Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat] at h

end Live

/-! ## Counting -/

section Count

variable {sk : SecretKey} {signed : List Bytes} {s : OwnedCache Owner hashSpec}

/-- The history of a state: the live tags at the digest points with honest owners. -/
abbrev liveHist (s : OwnedCache Owner hashSpec) :
    List (Sig (Fin (2 ^ 32)) 18 (2 ^ forsHeight)) :=
  keptTags Owner.honest (isRole .D) digestTag keepLive s

/-- An entry of the log that contributes to the history. -/
theorem length_liveHist (s : OwnedCache Owner hashSpec) :
    (liveHist s).length = (s.log.filter fun e => e.1.honest && isRole .D e.2 &&
      ((tagAt digestTag s e.2).any keepLive)).length := by
  unfold liveHist keptTags histTags
  induction s.log with
  | nil => rfl
  | cons e l ih =>
    rw [List.filterMap_cons, List.filter_cons]
    cases h : e.1.honest && isRole .D e.2 with
    | false => simpa [h] using ih
    | true =>
      cases ht : tagAt digestTag s e.2 with
      | none => simpa [h, ht] using ih
      | some a => cases hk : keepLive a <;> simpa [h, ht, hk] using ih

/-- A digest point with a message-dependent role and an honest owner is a digest point of a
candidate. -/
theorem RegInv.cand_of_isRole (h : RegInv sk signed s) {e : Owner × Point} (he : e ∈ s.log)
    (ho : e.1.honest = true) {r : Encodings.Role} (hr : r = .I ∨ r = .D)
    (hrole : isRole r e.2 = true) :
    e.1 = Owner.sign ∧ ∃ M ∈ signed, ∃ c y x d, Cand sk s M c y x d ∧ First sk s M c ∧
      (e.2 = iPt sk (first20 y) M ∧ r = .I ∨ e.2 = dPt sk (first20 y) x ∧ r = .D) := by
  have hm : isMsgPoint e.2 = true :=
    isMsgPoint_of_isRole hrole (by rcases hr with rfl | rfl <;> rfl)
  have hs := h.signOnly e.1 e.2 he ho hm
  obtain ⟨o, p⟩ := e
  dsimp only at hs hrole hm ⊢
  subst hs
  refine ⟨rfl, ?_⟩
  obtain ⟨M, hM, c, y, x, d, hc, hf, hp⟩ := h.prov p he hm
  have hrp := pointRole_of_isRole hrole
  refine ⟨M, hM, c, y, x, d, hc, hf, ?_⟩
  rcases hp with rfl | rfl | rfl
  · rw [show pointRole (randAt sk M c) = some .randomizer by
      simp [pointRole, decode_randAt, Encodings.role]] at hrp
    rcases hr with rfl | rfl <;> cases hrp
  · rw [pointRole_iPt] at hrp
    exact .inl ⟨rfl, (Option.some.inj hrp).symm⟩
  · rw [pointRole_dPt] at hrp
    exact .inr ⟨rfl, (Option.some.inj hrp).symm⟩

/-- **A signing query adds at most one live digest**: the history is at most as long as the
signing log. -/
theorem length_liveHist_le (h : RegInv sk signed s) : (liveHist s).length ≤ signed.length := by
  rw [length_liveHist]
  refine length_le_of_rel (fun e M => ∃ c y x d, Cand sk s M c y x d ∧ First sk s M c ∧ LiveD d ∧
      e = (Owner.sign, dPt sk (first20 y) x)) (h.sound.nodup_log.filter _) (fun e he => ?_) ?_
  · obtain ⟨hmem, hp⟩ := List.mem_filter.mp he
    simp only [Bool.and_eq_true] at hp
    obtain ⟨ho, M, hM, c, y, x, d, hc, hf, ⟨-, hr⟩ | ⟨hpt, -⟩⟩ :=
      h.cand_of_isRole hmem hp.1.1 (.inr rfl) hp.1.2
    · cases hr
    refine ⟨M, hM, c, y, x, d, hc, hf, ?_, Prod.ext ho hpt⟩
    have ht : tagAt digestTag s e.2 = some (digestSig d) := by
      rw [hpt]
      exact congrArg (Option.map digestSig) hc.2.2
    have hl := hp.2
    rw [ht] at hl
    exact (keepLive_digestSig d).mp hl
  · rintro e e' M ⟨c, y, x, d, hc, hf, hl, rfl⟩ ⟨c', y', x', d', hc', hf', hl', rfl⟩
    obtain rfl := First.unique hc hf hl hc' hf' hl'
    obtain ⟨rfl, rfl, -⟩ := hc.eq hc'
    rfl

/-- The first-stage points, or the digest points, number at most the non-honest entries plus
`2^32` for each signing query. -/
theorem countP_role_le (h : RegInv sk signed s) {r : Encodings.Role} (hr : r = .I ∨ r = .D) :
    s.log.countP (fun e => isRole r e.2) ≤
      otherCount Owner.honest s + signed.length * 2 ^ 32 := by
  refine (countP_le_countP_and_add (fun e => Owner.honest e.1) _ s.log).trans ?_
  rw [Nat.add_comm]
  refine Nat.add_le_add_left ?_ _
  rw [List.countP_eq_length_filter, ← length_allPositions, ← List.length_product]
  refine length_le_of_rel (fun e Mc => ∃ y x d, Cand sk s Mc.1 Mc.2 y x d ∧ e.1 = Owner.sign ∧
      (e.2 = iPt sk (first20 y) Mc.1 ∧ r = .I ∨ e.2 = dPt sk (first20 y) x ∧ r = .D))
    (h.sound.nodup_log.filter _) (fun e he => ?_) ?_
  · obtain ⟨hmem, hp⟩ := List.mem_filter.mp he
    simp only [Bool.and_eq_true] at hp
    obtain ⟨ho, M, hM, c, y, x, d, hc, -, hcase⟩ := h.cand_of_isRole hmem hp.1 hr hp.2
    exact ⟨(M, c), List.pair_mem_product.mpr ⟨hM, mem_allPositions c⟩, y, x, d, hc, ho, hcase⟩
  · rintro ⟨o, p⟩ ⟨o', p'⟩ ⟨M, c⟩ ⟨y, x, d, hc, ho, hp⟩ ⟨y', x', d', hc', ho', hp'⟩
    obtain ⟨rfl, rfl, rfl⟩ := hc.eq hc'
    dsimp only at ho ho' hp hp'
    subst ho ho'
    rcases hp with ⟨hp, rfl⟩ | ⟨hp, rfl⟩ <;> rcases hp' with ⟨hp', h'⟩ | ⟨hp', h'⟩
    · rw [hp, hp']
    · cases h'
    · cases h'
    · rw [hp, hp']

theorem hitID_le (e e' : Owner × Point) (h : linkID e e' = true) (u' : e'.2.Out) :
    Pr{let u ← ($ᵗ e.2.Out : ProbComp e.2.Out)}[hitP e.2 u e'.2 u'] ≤ 1 / 2 ^ 512 := by
  simp only [linkID, Bool.and_eq_true] at h
  exact hitP_le_of_role h.1 _ u'

end Count

/-! ## The run -/

section Run

variable {A : Adversary} {q qs : ℕ}

/-- **The state before the adversary**: no message-dependent point, and only honest entries. -/
theorem regInv_prefix {y : (Vector UInt8 40 × Node × SecretKey) × OwnedCache Owner hashSpec}
    (hy : y ∈ support (directPrefix .regular)) :
    y.1.2.2.mode = .regular ∧ y.1.2.2.S = y.1.2.1 ∧ RegInv y.1.2.2 [] y.2 ∧
      otherCount Owner.honest y.2 = 0 ∧ pairs y.1.2.2 (· ∉ []) y.2 = 0 := by
  have hp := directPrefix_facts hy
  have hsound : Sound y.2 := sound_of_mem_support_run _ sound_empty hy
  have hno := prefix_not_msg hy
  refine ⟨hp.S_mode.2, hp.S_mode.1, ⟨hsound, fun o p hmem _ hm => ?_, by simp,
    fun p hmem hm => ?_⟩, hp.count, ?_⟩
  · rw [hno _ hmem] at hm
    cases hm
  · rw [hno _ hmem] at hm
    cases hm
  · classical
    refine List.countP_eq_zero.mpr fun e he h => ?_
    rw [decide_eq_true_eq] at h
    obtain ⟨R, M, x, d, hp, -⟩ := h
    have := hno e he
    rw [hp, isMsgPoint_iPt] at this
    cases this

/-- The adversary's program alone makes at most `q` hash queries. -/
theorem isQueryBoundP_main (hA : A.QueryBound q qs) (pk : Bytes) :
    IsQueryBoundP (A.main pk) (isHashQuery · = true) q := by
  have h := isQueryBoundP_bind_mono_right (g := pure) (hA.hash pk)
    fun _ _ m _ => isQueryBoundP_pure _ _ _
  rwa [bind_pure] at h

/-- **The adversary's stage keeps the invariant.** -/
theorem regInv_advRun {sk : SecretKey} (hmode : sk.mode = .regular) {α : Type}
    (oa : OracleComp (gameSpec + signSpec) α) {signed : List Bytes}
    {s : OwnedCache Owner hashSpec} (h : RegInv sk signed s) :
    ∀ z ∈ support (advRun sk oa s), RegInv sk (signed ++ msgsOf z.1.2) z.2 := by
  induction oa using OracleComp.inductionOn generalizing signed s with
  | pure a =>
    intro z hz
    have hp : advRun sk (pure a : OracleComp (gameSpec + signSpec) α) s = pure ((a, []), s) := by
      simp [advRun, runWithLoggedOracle_def]
    rw [hp, support_pure, Set.mem_singleton_iff] at hz
    subst hz
    simpa [msgsOf_nil] using h
  | query_bind t k ih =>
    intro z hz
    rcases t with (m | p) | M
    · rw [advRun_ambient sk (.inl m) (.inl m) id (by simp [advTagImpl]),
        mem_support_bind_iff] at hz
      obtain ⟨z₁, h₁, hz⟩ := hz
      rcases step_cases _ s h₁ with he | ⟨_, _, _, ht, -, -⟩
      · exact ih _ (he ▸ h) z hz
      · cases ht
    · rw [advRun_ambient sk (.inr p) (.inr (.adversary, p)) id (by simp [advTagImpl]),
        mem_support_bind_iff] at hz
      obtain ⟨z₁, h₁, hz⟩ := hz
      refine ih _ ?_ z hz
      rcases step_cases _ s h₁ with he | ⟨o, x, u, ht, hx, he⟩
      · exact he ▸ h
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Sum.inr.inj ht)
        rw [he]
        exact regInv_ext (ext := [(.adversary, p)]) h (sound_record h.sound hx u)
          (QueryCache.le_cacheQuery _ hx) rfl fun e he => by
            rw [List.mem_singleton.mp he]
            rfl
    · rw [advRun_sign, mem_support_bind_iff] at hz
      obtain ⟨z₁, h₁, hz⟩ := hz
      rw [support_map] at hz
      obtain ⟨z', hz', rfl⟩ := hz
      have := ih _ (regInv_sign hmode h M h₁) z' hz'
      simpa [msgsOf_cons] using this

/-- **The run of the direct finish of a regular key** ends in a state that satisfies the
invariant for the messages of its signing log. -/
theorem regInv_directRun {z : Transcript × OwnedCache Owner hashSpec}
    (hz : z ∈ support (directRun .regular A)) :
    RegInv z.1.sk (z.1.signedList.map Prod.fst) z.2 := by
  have hs : Sound z.2 := sound_of_mem_support_run _ sound_empty hz
  obtain ⟨y, hy, hz⟩ := exists_prefix_of_mem_support hz
  obtain ⟨hmode, -, hinv, -, -⟩ := regInv_prefix hy
  obtain ⟨a, ha, -, -, hsk, hsigned, ext, hext, hown, hle⟩ := directSuffix_run hz
  have hlist : z.1.signedList.map Prod.fst = msgsOf a.1.2 := by
    rw [← hsigned]
    rfl
  rw [hsk, hlist]
  have := regInv_advRun hmode _ hinv a ha
  rw [List.nil_append] at this
  exact regInv_ext this hs hle hext fun e he => by rw [hown e he]; rfl

/-- **The accepted randomizers on the run.** The probability that the run ends in a state that is
not dirty, with a signed message whose accepted digest point has a non-honest owner. -/
theorem prEvent_directRun_badAt_le (hA : A.QueryBound q qs) (hlt : q + 2 ^ 32 < 2 ^ 160) :
    Pr{let z ← directRun .regular A}[
        ¬ Dirty z.1.sk z.2 ∧ ∃ M ∈ z.1.signedList.map Prod.fst, BadAt z.1.sk z.2 M] ≤
      guessBound q := by
  rw [directRun_eq_prefix_bind]
  refine prEvent_bind_le_of_forall_le_of_support _ _ _ fun y hy => ?_
  obtain ⟨hmode, -, hinv, hcount, hpairs⟩ := regInv_prefix hy
  refine le_trans ?_ (prEvent_badAt_le hmode (A.main y.1.2.2.publicKey.encode)
    (isQueryBoundP_main hA _) hlt hinv hcount hpairs)
  have hsplit : directSuffix A y =
      advRun y.1.2.2 (A.main y.1.2.2.publicKey.encode) y.2 >>= fun a =>
        (simulateQ (ownedRomImpl Owner hashSpec) (do
          let valid ← tagged .verify
            (verify Hashes.oracle y.1.2.2.publicKey.encode a.1.1.1 a.1.1.2.1 a.1.1.2.2)
          return ({ K := y.1.1, S := y.1.2.1, sk := y.1.2.2, ctx := a.1.1.1, M := a.1.1.2.1,
                    sig := a.1.1.2.2, signed := a.1.2, valid } : Transcript))).run a.2 := by
    unfold directSuffix instrumentedSuffix advRun
    simp [simulateQ_bind, StateT.run_bind]
  rw [hsplit]
  refine prEvent_bind_le_prefix _ _ _ _ fun a ha b hb hE => ?_
  have hinva := regInv_advRun hmode _ hinv a ha
  rw [List.nil_append] at hinva
  have hsb : Sound b.2 := sound_of_mem_support_run _ hinva.sound hb
  obtain ⟨hlog, hle⟩ := le_of_mem_support_run _ hb
  have hb' := mem_support_of_mem_support_simulateQ_run _ _ _ hb
  simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hb'
  obtain ⟨_, -, hb'⟩ := hb'
  rw [hb'] at hE
  obtain ⟨hclean, M, hM, hbad⟩ := hE
  obtain ⟨r, hr⟩ := hinva.settled M hM
  exact ⟨fun hd => hclean (hd.mono hlog hle), M, hM, hbad.of_le hr hinva.sound hsb hlog hle⟩

/-- **A win with a covered digest of a regular key** shows a dirty state, an accepted digest point
of the adversary, or a digest of the adversary that is covered by at most `qs` live digests of the
signing oracle. -/
theorem regular_events_of_coveredWin (hA : A.QueryBound q qs)
    {z : Transcript × OwnedCache Owner hashSpec} (hzD : z ∈ support (directRun .regular A))
    (hwin : CoveredWin z) :
    Dirty z.1.sk z.2 ∨
      (¬ Dirty z.1.sk z.2 ∧ ∃ M ∈ z.1.signedList.map Prod.fst, BadAt z.1.sk z.2 M) ∨
      ((liveHist z.2).length ≤ qs ∧
        ∃ a ∈ otherTags Owner.honest (isRole .D) digestTag z.2,
          Covered (liveHist z.2) a) := by
  by_cases hd : Dirty z.1.sk z.2
  · exact .inl hd
  by_cases hbad : ∃ M ∈ z.1.signedList.map Prod.fst, BadAt z.1.sk z.2 M
  · exact .inr (.inl ⟨hd, hbad⟩)
  refine .inr (.inr ?_)
  have hinv := regInv_directRun hzD
  have hmode := (sk_S_mode_of_mem_support hzD).2
  have hf := tableOf_agrees z.2.cache
  have hlen : z.1.signedList.length ≤ qs := signedList_length_le hA hzD
  obtain ⟨hw, M', σ, hM', hσ, -, hcov⟩ := hwin
  -- the message of the output, with its context, is not a signed message
  have hM : M' ∉ z.1.signedList.map Prod.fst := (verifySignature_of_wins_of hzD hw hM' hσ).1
  -- the two digest points of the output are cached
  have hlogs := ForgedTrace.runs_verifySignature (Hashes.ofTable (tableOf z.2.cache))
    z.1.sk.publicKey M' σ
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp
    (cached_of_verify_evaluated hzD hf hM' hσ (hlogs.evaluated (Or.inl rfl)))
  have hDc := cached_of_verify_evaluated hzD hf hM' hσ (hlogs.evaluated (Or.inr (Or.inl rfl)))
  change z.2.cache (iPt z.1.sk σ.R M') = some x at hx
  have hfx : (tableOf z.2.cache (iPt z.1.sk σ.R M') : Vector UInt8 64) = x := hf hx
  rw [I_ofTable, hfx] at hDc
  obtain ⟨d, hdd⟩ := Option.isSome_iff_exists.mp hDc
  change z.2.cache (dPt z.1.sk σ.R x) = some d at hdd
  have hfd : (tableOf z.2.cache (dPt z.1.sk σ.R x) : Vector UInt8 64) = d := hf hdd
  rw [messageDigest_ofTable, hfx, hfd] at hcov
  -- the digest point of the output is not a point of the signing oracle
  obtain ⟨o, ho⟩ := hinv.sound.covered (dPt z.1.sk σ.R x) (Option.isSome_iff_exists.mpr ⟨d, hdd⟩)
  have hon : o.honest = false := by
    cases hon : o.honest with
    | false => rfl
    | true =>
      obtain ⟨-, M'', hM'', c, y, d', hc, -, hR⟩ := hinv.cand_of_dPt ho hon
      refine absurd (dirty_of_collision (M := M') (M' := M'') hinv.sound hx ?_
        fun he => hM (he ▸ hM'')) hd
      rw [hR]
      exact hc.2.1
  have hm := mem_otherTags (tg := digestTag) ho hon (isRole_dPt _ _) hdd
  change digestSig d ∈ _ at hm
  refine ⟨(length_liveHist_le hinv).trans (by rwa [List.length_map]), digestSig d, hm, fun t => ?_⟩
  obtain ⟨sg, hsg, h1, h2⟩ := hcov t
  obtain ⟨D, hD, rfl⟩ := List.mem_map.mp hsg
  refine ⟨digestSig D, ?_, h1, h2⟩
  -- the digest of an answered signing query
  simp only [runDigests, signedDigests, List.mem_filterMap, Option.map_eq_some_iff,
    Option.bind_eq_some_iff] at hD
  obtain ⟨e, he, σe, ⟨bytes, hbytes, hdec⟩, rfl⟩ := hD
  obtain ⟨r, hcached, hans⟩ := signedList_reads_cache hzD e he
  obtain ⟨det, rfl, henc⟩ : ∃ det, r = some det ∧ det.signature.encode = bytes := by
    rw [hbytes] at hans
    cases r with
    | none => cases hans
    | some det => exact ⟨det, rfl, (Option.some.inj hans).symm⟩
  have hdet : (signMessageWithContext (Hashes.ofTable (tableOf z.2.cache)) z.1.sk e.1).run =
      some det := (natural_signMessageWithContext _ _).ofTable_of_ofCache hcached hf
  obtain rfl : det.signature = σe := by
    rw [← henc, SpecLemmas.Signature.decode_encode] at hdec
    exact Option.some.inj hdec
  obtain ⟨D, hfr, -⟩ := SpecLemmas.signMessageWithContext_eq_some _ z.1.sk e.1 det hdet
  -- the cache settles the search with the same result
  unfold signMessageWithContext at hcached
  obtain ⟨found, hfound, -⟩ := Option.bind_eq_some_iff.mp hcached
  have hfr' := (natural_findRandomizer z.1.sk e.1).ofTable_of_ofCache hfound hf
  obtain rfl : found = some (det.randomizerCounter, det.signature.R, D) := hfr'.symm.trans hfr
  rcases settled_of_ofCache hmode hfound with ⟨c, y, x', d', hres, hc, hfst, hl⟩ | ⟨hnone, -⟩
  · obtain ⟨-, hres⟩ := Prod.mk.inj (Option.some.inj hres)
    obtain ⟨hR, rfl⟩ := Prod.mk.inj hres
    have hfx' : (tableOf z.2.cache (iPt z.1.sk (first20 y) e.1) : Vector UInt8 64) = x' :=
      hf hc.2.1
    have hfd' : (tableOf z.2.cache (dPt z.1.sk (first20 y) x') : Vector UInt8 64) = D :=
      hf hc.2.2
    rw [hR, messageDigest_ofTable, hfx', hfd']
    obtain ⟨o', ho'⟩ := hinv.sound.covered (dPt z.1.sk (first20 y) x')
      (Option.isSome_iff_exists.mpr ⟨D, hc.2.2⟩)
    cases hon' : o'.honest with
    | false =>
      exact absurd ⟨e.1, List.mem_map_of_mem he, c, y, x', D, hc, hfst, hl, o', ho', hon'⟩ hbad
    | true =>
      have hmem := mem_histTags (tg := digestTag) ho' hon' (isRole_dPt _ _) hc.2.2
      change digestSig D ∈ _ at hmem
      exact List.mem_filter.mpr ⟨hmem, (keepLive_digestSig D).mpr hl⟩
  · cases hnone

end Run

/-! ## The bound -/

section Bound

variable {A : Adversary} {q qs : ℕ}

/-- The two 512-bit events and the covered digests, after the sampling of `K` and `S`. -/
theorem prEvent_regular_body_le (hA : A.QueryBound q qs) (hqs : qs ≤ 2 ^ 21)
    (K : Vector UInt8 40) (S : Node) :
    Pr{let z ← (simulateQ (ownedRomImpl Owner hashSpec)
        (directBody .regular A K S)).run OwnedCache.empty}[
        ((liveHist z.2).length ≤ qs ∧
          ∃ a ∈ otherTags Owner.honest (isRole .D) digestTag z.2, Covered (liveHist z.2) a) ∨
        PairHit (linkID) (hitP) z.2 ∨ PairHit (linkC) hitC z.2] ≤
      q / 2 ^ 162 + (((q + qs * 2 ^ 32) ^ 2 : ℕ) / 2 ^ 512 +
        ((q + qs * 2 ^ 32) ^ 2 : ℕ) / 2 ^ 513) := by
  have hq := isQueryBoundP_instrumentedBody hA .regular directPre (fun _ => pure ()) K S
  have hfacts : ∀ z ∈ support ((simulateQ (ownedRomImpl Owner hashSpec)
      (directBody .regular A K S)).run OwnedCache.empty), ∀ r : Encodings.Role, r = .I ∨ r = .D →
      z.2.log.countP (fun e => isRole r e.2) ≤ q + qs * 2 ^ 32 := by
    intro z hz r hr
    obtain ⟨hzD, -⟩ := mem_support_run_instrumented_of_body hz
    have hinv := regInv_directRun (A := A) hzD
    have h := countP_role_le hinv hr
    refine h.trans (Nat.add_le_add ?_ (Nat.mul_le_mul_right _ ?_))
    · simpa [otherCount, OwnedCache.empty] using
        otherCount_le_of_mem_support_run Owner.honest hq OwnedCache.empty hz
    · rw [List.length_map]
      exact signedList_length_le hA hzD
  have h1 := prEvent_keptHit_le (honest := Owner.honest) (cls := isRole .D) (tg := digestTag)
    isCond_live covered_cons digestTag_law _ hq qs
  have h1' : (q : ℝ≥0∞) * avgCov₂ digestDraw liveDraw Covered qs [] ≤ q / 2 ^ 162 :=
    (mul_le_mul_right (avgCov₂_live_le hqs) _).trans (mul_one_div _ _).le
  have h2 := prEvent_pairHit_le (link := linkID) (hit := hitP) (ε := 1 / 2 ^ 512)
    hitID_le _ (N := (q + qs * 2 ^ 32) ^ 2) fun z hz => by
      refine (pairCount_le_mul (fun e => isRole .I e.2) (fun e => isRole .D e.2)
        (fun e e' h => by simpa [linkID] using h) _).trans ?_
      rw [sq]
      exact Nat.mul_le_mul (hfacts z hz _ (.inl rfl)) (hfacts z hz _ (.inr rfl))
  rw [mul_one_div] at h2
  have h3 := prEvent_pairHit_le (link := linkC) (hit := hitC) (ε := 1 / 2 ^ 512)
    hitC_le _ (N := (q + qs * 2 ^ 32) ^ 2 / 2) fun z hz => by
      rw [Nat.le_div_iff_mul_le (by norm_num), Nat.mul_comm]
      exact (two_mul_pairCount_le_sq (fun e => isRole .I e.2)
        (fun e e' h => by simpa [linkC] using h) _).trans
        (Nat.pow_le_pow_left (hfacts z hz _ (.inl rfl)) 2)
  refine (prEvent_or_le _ _ _).trans (add_le_add (h1.trans h1') ?_)
  exact (prEvent_or_le _ _ _).trans (add_le_add h2 (h3.trans (natCast_half_mul_le _)))

/-- The lower-order term of FORS coverage for regular keys: the two 512-bit events, with at most
`2^32` candidates for each signing query. -/
noncomputable def regularCoverEta (q qs : ℕ) : ℝ≥0∞ :=
  ((q + qs * 2 ^ 32) ^ 2 : ℕ) / 2 ^ 512 + ((q + qs * 2 ^ 32) ^ 2 : ℕ) / 2 ^ 513

/-- The sharp bound of FORS coverage for regular keys. -/
noncomputable def regularCoverBoundSharp (q qs : ℕ) : ℝ≥0∞ :=
  (q / 2 ^ 160 + q / 2 ^ 320) + (guessBound q + (q / 2 ^ 162 + regularCoverEta q qs))

/-- The bound of FORS coverage for regular keys, linear in `q / 2^160`. -/
noncomputable def regularCoverBound (q qs : ℕ) : ℝ≥0∞ :=
  45 / 16 * q / 2 ^ 160 + (q / 2 ^ 320 + regularCoverEta q qs)

end Bound

end Coverage

open Coverage in
/-- **FORS coverage in the adaptive game, regular keys, sharp form.** The bound is
`(q / 2^160 + q / 2^320) + q / (2^160 - (q + 2^32)) + q / 2^162` plus the two 512-bit events. -/
theorem coverageBound_regular_sharp :
    CoverageBound .regular Coverage.regularCoverBoundSharp := by
  intro A q qs hs hA
  have hqs : qs ≤ 2 ^ 21 := hs
  by_cases hlt : q + 2 ^ 32 < 2 ^ 160
  swap
  · -- the sharp bound is infinite
    have h0 : 2 ^ 160 - (q + 2 ^ 32) = 0 := Nat.sub_eq_zero_of_le (Nat.le_of_not_lt hlt)
    have hq0 : (q : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have htop : guessBound q = ⊤ := by
      unfold guessBound
      rw [h0, Nat.cast_zero]
      exact ENNReal.div_zero hq0
    have : Coverage.regularCoverBoundSharp q qs = ⊤ := by
      unfold Coverage.regularCoverBoundSharp
      rw [htop, top_add, add_top]
    rw [this]
    exact le_top
  -- the events after the sampling of `K` and `S`
  have hbody : Pr{let z ← directRun .regular A}[
      ((liveHist z.2).length ≤ qs ∧
        ∃ a ∈ otherTags Owner.honest (isRole .D) digestTag z.2,
          Covered (liveHist z.2) a) ∨
      PairHit (linkID) (hitP) z.2 ∨ PairHit (linkC) hitC z.2] ≤
      q / 2 ^ 162 + regularCoverEta q qs :=
    prEvent_directRun_le_of_body
      (P := fun _ z => ((liveHist z.2).length ≤ qs ∧
        ∃ a ∈ otherTags Owner.honest (isRole .D) digestTag z.2, Covered (liveHist z.2) a) ∨
        PairHit (linkID) (hitP) z.2 ∨ PairHit (linkC) hitC z.2)
      fun K S => prEvent_regular_body_le hA hqs K S
  have hguess := prEvent_directRun_badAt_le hA hlt
  rw [prEvent_directRun_eq] at hbody hguess ⊢
  refine (prEvent_mono_of_support _ _ (fun z =>
    (∃ person input, Point.blake2bKey20 z.1.sk.skPrf person input ∈ z.2.2) ∨
      ((¬ Dirty z.1.sk z.2.1 ∧ ∃ M ∈ z.1.signedList.map Prod.fst, BadAt z.1.sk z.2.1 M) ∨
      (((liveHist z.2.1).length ≤ qs ∧
        ∃ a ∈ otherTags Owner.honest (isRole .D) digestTag z.2.1,
          Covered (liveHist z.2.1) a) ∨
      PairHit (linkID) (hitP) z.2.1 ∨ PairHit (linkC) hitC z.2.1)))
    fun z hz h => ?_).trans ?_
  · have hzD := mem_support_directRun_of_directRunQ hz
    rcases regular_events_of_coveredWin hA hzD h with (⟨o, person, input, hm, ho⟩ | hd) | hb | hc
    · exact .inl ⟨person, input, mem_qlog_of_other _ hz _ hm ho⟩
    · exact .inr (.inr (.inr hd))
    · exact .inr (.inl hb)
    · exact .inr (.inr (.inl hc))
  · exact (prEvent_or_le _ _ _).trans (add_le_add (prEvent_prfQueried_le hA .regular)
      ((prEvent_or_le _ _ _).trans (add_le_add hguess hbody)))

namespace Coverage

/-- The constant of the guessed randomizers is at most `25/16` as long as the linear bound is
below 1. -/
theorem guessBound_le {q : ℕ} (hq : 45 * q < 16 * 2 ^ 160) :
    guessBound q ≤ 25 / 16 * q / 2 ^ 160 :=
  Numerics.FinishConstants.guess_le hq

/-- **The lower-order term is small**: up to `2^160` hash queries and `2^21` signing queries, the
two 512-bit events contribute at most `2^-189`. -/
theorem regularCoverEta_le {q qs : ℕ} (hq : q ≤ 2 ^ 160) (hqs : qs ≤ 2 ^ 21) :
    regularCoverEta q qs ≤ 1 / 2 ^ 189 :=
  Numerics.FinishConstants.regular_cover_eta_le hq hqs

end Coverage

open Coverage in
/-- **FORS coverage in the adaptive game, regular keys (B3).** For every adversary of cost at most
`q` with at most `qs ≤ 2^21` signing queries, the probability that it wins the run of the direct
finish of a regular key with a covered digest is at most
`45/16 · q / 2^160 + q / 2^320 + (q + 2^32 qs)² / 2^512 + (q + 2^32 qs)² / 2^513`. The constant is
`1/4` for the covered digests, `1` for the query keyed by SK.prf and `25/16` for the guessed
randomizers. -/
theorem coverageBound_regular : CoverageBound .regular Coverage.regularCoverBound := by
  intro A q qs hs hA
  by_cases hq : 45 * q < 16 * 2 ^ 160
  · refine (coverageBound_regular_sharp A q qs hs hA).trans ?_
    unfold Coverage.regularCoverBoundSharp Coverage.regularCoverBound
    have h162 : (q : ℝ≥0∞) / 2 ^ 162 = 1 / 4 * q / 2 ^ 160 := by
      have hp : (2 : ℝ≥0∞) ^ 162 = 4 * 2 ^ 160 := by
        rw [show (162 : ℕ) = 2 + 160 from rfl, pow_add]
        norm_num
      rw [hp, div_eq_mul_inv, ENNReal.mul_inv (by simp) (by simp), div_eq_mul_inv, one_div]
      ring
    have hsum : (45 : ℝ≥0∞) / 16 = 1 + 25 / 16 + 1 / 4 := by
      rw [← ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)]
      rw [ENNReal.toReal_add (by finiteness) (by finiteness),
        ENNReal.toReal_add (by finiteness) (by finiteness)]
      simp
      norm_num
    calc _ ≤ (q / 2 ^ 160 + q / 2 ^ 320) +
          (25 / 16 * q / 2 ^ 160 + (1 / 4 * q / 2 ^ 160 + regularCoverEta q qs)) := by
          rw [h162]
          exact add_le_add le_rfl (add_le_add (guessBound_le hq) le_rfl)
      _ = _ := by
          rw [hsum]
          simp only [div_eq_mul_inv]
          ring
  · -- the bound is at least 1
    refine (prEvent_le_one _).trans ?_
    unfold Coverage.regularCoverBound
    refine le_trans ?_ le_self_add
    have hn : ((16 * 2 ^ 160 : ℕ) : ℝ≥0∞) ≤ ((45 * q : ℕ) : ℝ≥0∞) :=
      Nat.cast_le.mpr (Nat.le_of_not_lt hq)
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_ofNat,
      Nat.cast_ofNat] at hn
    rw [ENNReal.le_div_iff_mul_le (by simp) (by simp), one_mul, div_eq_mul_inv, mul_right_comm,
      ← div_eq_mul_inv, ENNReal.le_div_iff_mul_le (by simp) (by simp), mul_comm]
    exact hn

end BonsaiProof.ROM
