import BonsaiProof.ROM.SharedRegular

/-!
# Shared budget, regular keys: the target hits and the accepted randomizers at unit cost

For a regular key, the target hits of `BonsaiProof/ROM/SharedBudget.lean` and the event that the
signer accepts a randomizer that the adversary prepared (`Coverage.BadAt`) cost `q / 2^160`
together, for `q + 2^32 ≤ 2^159`: one unit of `2^-160` for every hash query of the adversary.
`BonsaiProof/ROM/SharedRegular.lean` bounds the same event by `q / (2^160 - (q + 2^32))`.

**Headline** (`prEvent_targetWin_or_badAt_le_unit`). For an adversary of cost at most `q` with
`q + 2^32 ≤ 2^159`, in the run of the direct finish of a regular key: the probability that the
adversary's output shows a collision of F, H or T, a digit-hash collision or the preimage of a
derived sibling, or that the run ends in a state that is not dirty with a signed message whose
accepted digest point has a non-honest owner, is at most `q / 2^160`.

**A prepared randomizer costs two queries.** The potential `Coverage.guessPot` of the accepted
randomizers grows, in expectation, by `w / 2^9` at a fresh answer at a digest point
`D(R, S, x)`, where `w = 2^9 / (2^160 - (q + 2^32))`. It grows only if the answer adds a live pair,
that is if the log already holds a first-stage point `I(R, M)` of an unsigned message whose
cached digest is `x`. A first-stage point of an honest owner belongs to a signed message
(`Coverage.RegInv`), so this point has a non-honest owner. A digest point with such a point is
*eligible* (`Coverage.Elig`); eligibility is decided by the state before the answer is sampled.
So the potential is charged only at the eligible digest points (`Coverage.guessPot_record_le_elig`),
and the probability of the event is at most the expectation of `1 / (2^160 - (q + 2^32))` times
their number `Coverage.eligDigests` (`Coverage.prEvent_badAt_le_tsum_elig`).

**Counting.** An eligible digest point `D(R, S, x)` has a first-stage point `I(R, M)` of a
non-honest owner whose answer is `x`; that point determines `R` and `x`, so distinct eligible
digest points have distinct first-stage points. The eligible digest points are thus at most the
first-stage points of non-honest owners and at most the digest points of non-honest owners: twice
their number is at most the sum (`Coverage.two_mul_eligDigests_le`). The points of the target
hits are not message-dependent, so the three classes are disjoint and their sizes add up to at
most `q` (`count_regular_firsts_le`). A target point costs `2^-160`, and a first-stage or digest
point costs at most `1 / (2 (2^160 - (q + 2^32)))`, which is at most `2^-160` for
`q + 2^32 ≤ 2^159`.
-/

open OracleSpec OracleComp ENNReal

namespace BonsaiProof.ROM

open BonsaiSpec.Scheme BonsaiSpec.Security.Oracle BonsaiSpec.Security.Games BonsaiProof.Scheme
  BonsaiProof.StandardModel BonsaiProof.ROM.Coverage

namespace Coverage

attribute [local irreducible] allPositions

variable {sk : SecretKey} {signed : List Bytes} {s s' : OwnedCache Owner hashSpec} {w : ℝ≥0∞}

/-! ## Eligible digest points -/

/-- The point `p` is the digest point `D(R, S, x)` of a randomizer `R` whose first-stage point
`I(R, M)` for some message is logged with a non-honest owner and has the answer `x`. -/
def Elig (sk : SecretKey) (s : OwnedCache Owner hashSpec) (p : Point) : Prop :=
  ∃ R x, p = dPt sk R x ∧
    ∃ o M, (o, iPt sk R M) ∈ s.log ∧ o.honest = false ∧ getI sk s R M = some x

open Classical in
/-- The number of eligible digest points with a non-honest owner. -/
noncomputable def eligDigests (sk : SecretKey) (s : OwnedCache Owner hashSpec) : ℕ :=
  s.log.countP fun e => !Owner.honest e.1 && decide (Elig sk s e.2)

/-- The number of first-stage points with a non-honest owner. -/
def otherFirsts (s : OwnedCache Owner hashSpec) : ℕ :=
  s.log.countP fun e => !Owner.honest e.1 && isRole .I e.2

theorem Elig.mono {p : Point} (h : Elig sk s p) (hlog : s.log <:+ s'.log)
    (hle : s.cache ≤ s'.cache) : Elig sk s' p := by
  obtain ⟨R, x, hp, o, M, hm, ho, hx⟩ := h
  exact ⟨R, x, hp, o, M, hlog.subset hm, ho, hle hx⟩

/-- A longer log with a larger cache has at least as many eligible digest points. -/
theorem eligDigests_mono (hlog : s.log <:+ s'.log) (hle : s.cache ≤ s'.cache) :
    eligDigests sk s ≤ eligDigests sk s' := by
  classical
  refine hlog.sublist.countP_le.trans (List.countP_mono_left fun e _ h => ?_)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h ⊢
  exact ⟨h.1, h.2.mono hlog hle⟩

/-- **A fresh sample of a non-honest owner at an eligible digest point adds one eligible digest
point.** -/
theorem eligDigests_record_ge {o : Owner} (ho : o.honest = false) {p : Point}
    (hp : s.cache p = none) (u : p.Out) (hE : Elig sk s p) :
    eligDigests sk s + 1 ≤ eligDigests sk (s.record o p u) := by
  classical
  have hlog : s.log <:+ (s.record o p u).log := List.suffix_cons _ _
  have hle : s.cache ≤ (s.record o p u).cache := QueryCache.le_cacheQuery _ hp
  change _ ≤ List.countP _ ((o, p) :: s.log)
  rw [List.countP_cons]
  refine Nat.add_le_add ((List.countP_mono_left fun e _ h => ?_)) ?_
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h ⊢
    exact ⟨h.1, h.2.mono hlog hle⟩
  · simp [ho, hE.mono hlog hle]

/-- The eligible digest points are digest points. -/
theorem eligDigests_le_otherDigests (sk : SecretKey) (s : OwnedCache Owner hashSpec) :
    eligDigests sk s ≤ otherDigests s := by
  classical
  refine List.countP_mono_left fun e _ h => ?_
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h ⊢
  obtain ⟨R, x, hp, -⟩ := h.2
  exact ⟨h.1, hp ▸ isRole_dPt R x⟩

/-- **Distinct eligible digest points have distinct first-stage points**: in a sound state, the
eligible digest points are at most the first-stage points with a non-honest owner. -/
theorem eligDigests_le_otherFirsts (hs : Sound s) : eligDigests sk s ≤ otherFirsts s := by
  classical
  -- the first-stage point of an eligible digest point, as an entry of the log
  have hw : ∀ e ∈ s.log.filter (fun e => !Owner.honest e.1 && decide (Elig sk s e.2)),
      ∃ e' ∈ s.log.filter (fun e => !Owner.honest e.1 && isRole .I e.2),
        ∃ R x M, e.2 = dPt sk R x ∧ e'.2 = iPt sk R M ∧ getI sk s R M = some x := by
    intro e he
    obtain ⟨-, h⟩ := List.mem_filter.mp he
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨R, x, hp, o, M, hm, ho, hx⟩ := h.2
    exact ⟨(o, iPt sk R M), List.mem_filter.mpr ⟨hm, by simp [ho, isRole_iPt]⟩, R, x, M, hp,
      rfl, hx⟩
  choose! f hf hfw using hw
  unfold eligDigests otherFirsts
  rw [List.countP_eq_length_filter, List.countP_eq_length_filter,
    ← List.toFinset_card_of_nodup (hs.nodup_log.filter _),
    ← List.toFinset_card_of_nodup (hs.nodup_log.filter _)]
  refine Finset.card_le_card_of_injOn f (fun e he => List.mem_toFinset.mpr
    (hf e (List.mem_toFinset.mp he))) fun e he e' he' hee => ?_
  have he₁ := List.mem_toFinset.mp he
  have he₁' := List.mem_toFinset.mp he'
  obtain ⟨R, x, M, hp, hq, hx⟩ := hfw e he₁
  obtain ⟨R', x', M', hp', hq', hx'⟩ := hfw e' he₁'
  rw [hee] at hq
  obtain ⟨rfl, rfl⟩ := iPt_inj (hq.symm.trans hq')
  obtain rfl : x = x' := Option.some.inj (hx.symm.trans hx')
  obtain ⟨o, pe⟩ := e
  obtain ⟨o', pe'⟩ := e'
  dsimp only at hp hp'
  subst hp hp'
  rw [hs.owner_eq (List.mem_filter.mp he₁).1 (List.mem_filter.mp he₁').1]

/-- **Twice the eligible digest points** are at most the first-stage and digest points with a
non-honest owner. -/
theorem two_mul_eligDigests_le (hs : Sound s) :
    2 * eligDigests sk s ≤ otherFirsts s + otherDigests s := by
  have h1 := eligDigests_le_otherFirsts (sk := sk) hs
  have h2 := eligDigests_le_otherDigests sk s
  omega

/-! ## The potential is charged at the eligible digest points -/

/-- **A fresh sample of one owner adds at most one live pair, and only at an eligible digest
point** whose answer is a live digest, unless the state becomes dirty. The first-stage points of
honest owners belong to signed messages, whose pairs are not counted. -/
theorem pairs_record_le_elig (hs : Sound s)
    (hsigned : ∀ o R M, (o, iPt sk R M) ∈ s.log → o.honest = true → M ∈ signed) {o : Owner}
    {p : Point} (hp : s.cache p = none) (u : p.Out) (hclean : ¬ Dirty sk (s.record o p u))
    [Decidable (Elig sk s p ∧ LiveD (asDigest p u))] :
    pairs sk (· ∉ signed) (s.record o p u) ≤
      pairs sk (· ∉ signed) s + if Elig sk s p ∧ LiveD (asDigest p u) then 1 else 0 := by
  classical
  split
  · refine (pairs_record_le _ hs hp u hclean).trans (Nat.add_le_add_left ?_ _)
    split <;> omega
  rename_i hno
  have hs' : Sound (s.record o p u) := sound_record hs hp u
  have hle : s.cache ≤ (s.record o p u).cache := QueryCache.le_cacheQuery _ hp
  -- the new entry is not a live pair
  have hnew : ¬ LivePt sk (· ∉ signed) (s.record o p u) p := by
    rintro ⟨R, M, x, d, rfl, -, hx, hd, -⟩
    have hd₀ : getD sk s R x = some d := by
      rw [← hd]
      exact (record_cache_of_ne s o _ u (iPt_ne_dPt M R R x).symm).symm
    obtain ⟨o', ho'⟩ := hs.covered (dPt sk R x) (Option.isSome_iff_exists.mpr ⟨d, hd₀⟩)
    exact hclean (dirty_of_newer (s₀ := s) (ext := [(o, iPt sk R M)]) hs' rfl hx hd ho' hp
      hs.logged)
  -- an old entry stays a live pair or stays no live pair
  have hold : ∀ e ∈ s.log, LivePt sk (· ∉ signed) (s.record o p u) e.2 →
      LivePt sk (· ∉ signed) s e.2 := by
    rintro ⟨oe, pe⟩ he ⟨R, M, x, d, rfl, hP, hx, hd, hl⟩
    have hx₀ := getI_of_mem (sk := sk) hs.logged hle he hx
    by_cases hpd : p = dPt sk R x
    · refine absurd ⟨⟨R, x, hpd, oe, M, he, ?_, hx₀⟩, ?_⟩ hno
      · cases hon : oe.honest
        · rfl
        · exact absurd (hsigned oe R M he hon) hP
      · subst hpd
        have hud : (u : Vector UInt8 64) = d :=
          Option.some.inj ((QueryCache.cacheQuery_self s.cache (dPt sk R x) u).symm.trans hd)
        exact (show LiveD u from hud ▸ hl)
    · refine ⟨R, M, x, d, rfl, hP, hx₀, ?_, hl⟩
      rw [← hd]
      exact (record_cache_of_ne s o p u (Ne.symm hpd)).symm
  change List.countP _ ((o, p) :: s.log) ≤ _ + 0
  rw [List.countP_cons, add_zero]
  simp only [hnew, decide_false, Bool.false_eq_true, ↓reduceIte, add_zero]
  exact List.countP_mono_left fun e he h => by
    rw [decide_eq_true_eq] at h ⊢
    exact hold e he h

open Classical in
/-- **One fresh answer** raises the potential by at most `w`, and only at an eligible digest
point whose answer is a live digest. -/
theorem guessPot_record_le_elig (h : RegInv sk signed s) (o : Owner) {p : Point}
    (hp : s.cache p = none) (u : p.Out) :
    guessPot sk w signed (s.record o p u) ≤ guessPot sk w signed s +
      w * (if Elig sk s p ∧ LiveD (asDigest p u) then 1 else 0) := by
  have hs' : Sound (s.record o p u) := sound_record h.sound hp u
  have hlog : s.log <:+ (s.record o p u).log := List.suffix_cons _ _
  have hc : s.cache ≤ (s.record o p u).cache := QueryCache.le_cacheQuery _ hp
  by_cases hd' : Dirty sk (s.record o p u)
  · simp [guessPot, hd']
  have hd : ¬ Dirty sk s := fun hd => hd' (hd.mono hlog hc)
  have hn := pairs_record_le_elig h.sound (fun o R M hm ho => h.mem_signed_of_iPt hm ho) hp u hd'
  simp only [guessPot, hd', hd, ↓reduceIte]
  rw [add_assoc, ← mul_add]
  refine add_le_add ?_ (mul_le_mul_right ?_ w)
  · by_cases hb : ∃ M ∈ signed, BadAt sk (s.record o p u) M
    · obtain ⟨M, hM, hbM⟩ := hb
      obtain ⟨r, hr⟩ := h.settled M hM
      rw [ite_eq_left (⟨M, hM, hbM.of_le hr h.sound hs' hlog hc⟩ :
        ∃ M ∈ signed, BadAt sk s M)]
      split <;> simp
    · rw [ite_eq_right hb]
      exact zero_le
  · refine (Nat.cast_le.mpr hn).trans (le_of_eq ?_)
    push_cast
    rfl

/-! ## The budget of the eligible digest points -/

/-- The potential of the accepted randomizers with a budget `b` of eligible digest points:
`guessPot`, and `w / 2^9` for every eligible digest point that is left of `b`. -/
noncomputable def guessElig (sk : SecretKey) (w : ℝ≥0∞) (b : ℕ) (signed : List Bytes)
    (s : OwnedCache Owner hashSpec) : ℝ≥0∞ :=
  guessPot sk w signed s + w * (1 / 2 ^ 9) * ((b - eligDigests sk s : ℕ) : ℝ≥0∞)

/-- **One hash query of the adversary** does not raise the expectation of `guessElig`, while the
budget is not used up: a fresh answer at an eligible digest point raises `guessPot` by at most
`w / 2^9` in expectation and uses one unit of the budget, and a fresh answer elsewhere raises
nothing. -/
theorem guessElig_step_le (h : RegInv sk signed s) (p : Point) {b : ℕ}
    (hb : eligDigests sk s < b) :
    ∑' z, Pr{let u ← (ownedRomImpl Owner hashSpec (.inr (.adversary, p))).run s}[u = z] *
        guessElig sk w b signed z.2 ≤ guessElig sk w b signed s := by
  classical
  cases hp : s.cache p with
  | some u => rw [ownedRomImpl_run_of_some _ hp, tsum_prEvent_pure_mul]
  | none =>
    have h1 := guessPot_step_le (w := w) h .adversary p
    rw [ownedRomImpl_run_of_none _ hp, tsum_prEvent_map_mul] at h1 ⊢
    dsimp only at h1 ⊢
    unfold guessElig
    by_cases hE : Elig sk s p
    · have hcount : ∀ u : p.Out, b - eligDigests sk (s.record .adversary p u) ≤
          b - eligDigests sk s - 1 := fun u => by
        have := eligDigests_record_ge (o := .adversary) rfl hp u hE
        omega
      refine (tsum_le_tsum fun u => mul_le_mul_right (add_le_add le_rfl
        (mul_le_mul_right (Nat.cast_le.mpr (hcount u)) _)) _).trans ?_
      simp only [mul_add]
      rw [tsum_add, tsum_uniform_mul_const (spec := hashSpec) p]
      refine (add_le_add h1 le_rfl).trans (le_of_eq ?_)
      obtain ⟨k, hk⟩ : ∃ k, b - eligDigests sk s = k + 1 :=
        ⟨b - eligDigests sk s - 1, by omega⟩
      rw [hk, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, mul_add, mul_one, add_assoc,
        add_comm (w * (1 / 2 ^ 9))]
    · have hcount : ∀ u : p.Out, b - eligDigests sk (s.record .adversary p u) ≤
          b - eligDigests sk s := fun u =>
        Nat.sub_le_sub_left (eligDigests_mono (List.suffix_cons _ _)
          (QueryCache.le_cacheQuery _ hp)) b
      have hpot : ∀ u : p.Out, guessPot sk w signed (s.record .adversary p u) ≤
          guessPot sk w signed s := fun u => by
        have := guessPot_record_le_elig (w := w) h .adversary hp u
        rwa [ite_eq_right fun hc => hE hc.1, mul_zero, add_zero] at this
      refine (tsum_le_tsum fun u => mul_le_mul_right (add_le_add (hpot u)
        (mul_le_mul_right (Nat.cast_le.mpr (hcount u)) _)) _).trans ?_
      exact (tsum_uniform_mul_const (spec := hashSpec) p _).le

/-- **The expected potential at the end of the adversary's stage, with a budget of eligible
digest points.** For an adversary with at most `n` hash queries left, and a budget `b` of at
least `n` more digest points with a non-honest owner than the state has, the expectation of
`guessElig` does not grow over the adversary's stage. -/
theorem expected_guessElig_le (hmode : sk.mode = .regular) {q b : ℕ} (hw : w ≠ ⊤)
    (hwq : 1 / 2 ^ 160 ≤ 1 / 2 ^ 9 * w * (1 - ((q + 2 ^ 32 : ℕ) : ℝ≥0∞) / 2 ^ 160))
    {α : Type} (oa : OracleComp (gameSpec + signSpec) α) {n : ℕ}
    (hn : IsQueryBoundP oa (isHashQuery · = true) n) (h : RegInv sk signed s)
    (hq : otherCount Owner.honest s + n ≤ q) (hb : otherDigests s + n ≤ b) :
    ∑' z, Pr{let u ← advRun sk oa s}[u = z] *
        guessElig sk w b (signed ++ msgsOf z.1.2) z.2 ≤ guessElig sk w b signed s := by
  induction oa using OracleComp.inductionOn generalizing n signed s with
  | pure a =>
    have hp : advRun sk (pure a : OracleComp (gameSpec + signSpec) α) s = pure ((a, []), s) := by
      simp [advRun, runWithLoggedOracle_def]
    rw [hp, tsum_prEvent_pure_mul]
    simp [msgsOf_nil]
  | query_bind t k ih =>
    rw [isQueryBoundP_query_bind_iff] at hn
    obtain ⟨hpos, hk⟩ := hn
    rcases t with (m | p) | M
    · have hk' : ∀ u, IsQueryBoundP (k u) (isHashQuery · = true) n := fun u => hk u
      rw [advRun_ambient sk (.inl m) (.inl m) id (by simp [advTagImpl]), tsum_prEvent_bind_mul,
        ownedRomImpl_run_inl, tsum_prEvent_map_mul]
      exact (tsum_le_tsum fun u => mul_le_mul_right (ih _ (hk' u) h hq hb) _).trans
        (tsum_prEvent_mul_of_const_on_support _ fun _ _ => rfl).le
    · have hn0 : 0 < n := hpos.resolve_left (by simp [isHashQuery])
      have hk' : ∀ u, IsQueryBoundP (k u) (isHashQuery · = true) (n - 1) := fun u => hk u
      rw [advRun_ambient sk (.inr p) (.inr (.adversary, p)) id (by simp [advTagImpl]),
        tsum_prEvent_bind_mul]
      have hstep : ∑' z₁, Pr{let u ← (ownedRomImpl Owner hashSpec
          (.inr (.adversary, p))).run s}[u = z₁] *
            (∑' z, Pr{let u ← advRun sk (k (id z₁.1)) z₁.2}[u = z] *
              guessElig sk w b (signed ++ msgsOf z.1.2) z.2) ≤
          ∑' z₁, Pr{let u ← (ownedRomImpl Owner hashSpec (.inr (.adversary, p))).run s}[u = z₁] *
            guessElig sk w b signed z₁.2 := by
        refine tsum_le_tsum fun z₁ => ?_
        by_cases hz : z₁ ∈ support ((ownedRomImpl Owner hashSpec (.inr (.adversary, p))).run s)
        · refine mul_le_mul_right ?_ _
          rcases step_cases _ s hz with he | ⟨o, x, u, ht, hx, he⟩
          · refine ih _ (hk' _) (he ▸ h) ?_ ?_ <;>
            · rw [he]
              omega
          · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Sum.inr.inj ht)
            refine ih _ (hk' _) ?_ ?_ ?_
            · rw [he]
              exact regInv_ext (ext := [(.adversary, p)]) h (sound_record h.sound hx u)
                (QueryCache.le_cacheQuery _ hx) rfl fun e he => by
                  rw [List.mem_singleton.mp he]
                  rfl
            · rw [he, otherCount_record]
              simp only [Owner.honest, Bool.false_eq_true, ↓reduceIte]
              omega
            · rw [he, otherDigests_record]
              split <;> omega
        · exact (mul_eq_zero_of_left (prEvent_eq_zero_of_not_mem_support _ hz) _).le.trans zero_le
      exact hstep.trans (guessElig_step_le h p
        ((eligDigests_le_otherDigests sk s).trans_lt (by omega)))
    · have hk' : ∀ u, IsQueryBoundP (k u) (isHashQuery · = true) n := fun u => hk u
      rw [advRun_sign, tsum_prEvent_bind_mul]
      have hstep : ∑' z₁, Pr{let u ← (simulateQ (ownedRomImpl Owner hashSpec)
          (ownedSigningOracle sk M)).run s}[u = z₁] *
            (∑' z, Pr{let u ← (fun z' : (α × QueryLog signSpec) × OwnedCache Owner hashSpec =>
                ((z'.1.1, ⟨M, z₁.1⟩ :: z'.1.2), z'.2)) <$> advRun sk (k z₁.1) z₁.2}[u = z] *
              guessElig sk w b (signed ++ msgsOf z.1.2) z.2) ≤
          ∑' z₁, Pr{let u ← (simulateQ (ownedRomImpl Owner hashSpec)
            (ownedSigningOracle sk M)).run s}[u = z₁] *
            (guessPot sk w (signed ++ (messageWithContext M.1 M.2).toList) z₁.2 +
              w * (1 / 2 ^ 9) * ((b - eligDigests sk s : ℕ) : ℝ≥0∞)) := by
        refine tsum_le_tsum fun z₁ => ?_
        by_cases hz : z₁ ∈ support ((simulateQ (ownedRomImpl Owner hashSpec)
            (ownedSigningOracle sk M)).run s)
        · refine mul_le_mul_right ?_ _
          rw [tsum_prEvent_map_mul]
          have hc := otherCount_le_of_mem_support_run Owner.honest
            (isQueryBoundP_tagged_of_honest Owner.honest (o := .sign) rfl (signingOracle sk M))
            s hz
          obtain ⟨hlog₁, hle₁⟩ := le_of_mem_support_run _ hz
          obtain ⟨-, ext, hlog, hown⟩ :=
            tagged_run Owner.sign (signingOracle sk M) (a := z₁.1) (s' := z₁.2) hz
          have hcount : otherDigests z₁.2 = otherDigests s :=
            otherDigests_of_honest hlog fun e he => by rw [(hown e he).1]; rfl
          have hih := ih _ (hk' z₁.1) (regInv_sign hmode h M hz) (by omega) (by omega)
          refine le_trans (le_of_eq ?_) (hih.trans (add_le_add le_rfl (mul_le_mul_right
            (Nat.cast_le.mpr (Nat.sub_le_sub_left (eligDigests_mono hlog₁ hle₁) b)) _)))
          refine tsum_congr fun z => ?_
          simp [msgsOf_cons]
        · simp [prEvent_eq_zero_of_not_mem_support _ hz]
      refine hstep.trans ?_
      simp only [mul_add]
      rw [tsum_add, ENNReal.tsum_mul_right, tsum_prEvent_eq_one, one_mul]
      exact add_le_add (guessPot_sign_le hmode h M (by omega) hw hwq) le_rfl

/-- **A prepared randomizer is accepted, with the count of the eligible digest points.** From a
state without message-dependent points and with no entry of the adversary, for an adversary with
at most `q` hash queries and `m + (q + 2^32) = 2^160`: the probability that the stage ends in a
state that is not dirty, with a signed message whose accepted digest point has a non-honest
owner, is at most the expectation of `1 / m` times the number of eligible digest points. -/
theorem prEvent_badAt_le_tsum_elig (hmode : sk.mode = .regular) {α : Type}
    (oa : OracleComp (gameSpec + signSpec) α) {q m : ℕ}
    (hn : IsQueryBoundP oa (isHashQuery · = true) q) (hm0 : m ≠ 0)
    (hN : m + (q + 2 ^ 32) = 2 ^ 160)
    (h : RegInv sk [] s) (hq : otherCount Owner.honest s = 0) (hp : pairs sk (· ∉ []) s = 0) :
    Pr{let z ← advRun sk oa s}[¬ Dirty sk z.2 ∧ ∃ M ∈ msgsOf z.1.2, BadAt sk z.2 M] ≤
      ∑' z, Pr{let u ← advRun sk oa s}[u = z] *
        (1 / (m : ℝ≥0∞) * (eligDigests sk z.2 : ℕ)) := by
  classical
  have h29 : (2 : ℝ≥0∞) ^ 9 ≠ 0 := pow_ne_zero _ two_ne_zero
  have h29T : (2 : ℝ≥0∞) ^ 9 ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofNat_ne_top
  have hwq := BonsaiProof.Numerics.FinishConstants.weight_le h29 h29T hm0 hN
  rw [Nat.cast_pow, Nat.cast_ofNat] at hwq
  have hw' : (2 : ℝ≥0∞) ^ 9 / m * (1 / 2 ^ 9) = 1 / (m : ℝ≥0∞) := by
    rw [mul_comm, BonsaiProof.Numerics.FinishConstants.weight_cancel h29 h29T m]
  have hd0 : otherDigests s = 0 :=
    Nat.le_zero.mp ((otherDigests_le_otherCount _).trans hq.le)
  have he0 : eligDigests sk s = 0 :=
    Nat.le_zero.mp ((eligDigests_le_otherDigests sk s).trans hd0.le)
  have hexp := expected_guessElig_le (w := 2 ^ 9 / m) (q := q) (b := q) hmode
    (ENNReal.div_ne_top h29T (Nat.cast_ne_zero.mpr hm0)) hwq oa hn h (by rw [hq, zero_add])
    (by rw [hd0, zero_add])
  have h0 : guessPot sk (2 ^ 9 / m) [] s = 0 := by
    have hb : ¬ ∃ M ∈ ([] : List Bytes), BadAt sk s M := by simp
    unfold guessPot
    rw [hp, ite_eq_right hb]
    simp
  unfold guessElig at hexp
  rw [h0, zero_add, he0, Nat.sub_zero, hw'] at hexp
  simp only [mul_add] at hexp
  rw [tsum_add] at hexp
  -- the budget that is left, and the budget that is used
  have hfin : ∑' z, Pr{let u ← advRun sk oa s}[u = z] *
      (1 / (m : ℝ≥0∞) * ((q - eligDigests sk z.2 : ℕ) : ℝ≥0∞)) ≠ ⊤ :=
    ne_top_of_le_ne_top
      (ENNReal.mul_ne_top (by simp [Nat.cast_ne_zero.mpr hm0]) (ENNReal.natCast_ne_top q))
      (le_add_self.trans hexp)
  have hfull : 1 / (m : ℝ≥0∞) * (q : ℕ) ≤
      ∑' z, Pr{let u ← advRun sk oa s}[u = z] *
        (1 / (m : ℝ≥0∞) * ((q - eligDigests sk z.2 : ℕ) : ℝ≥0∞)) +
      ∑' z, Pr{let u ← advRun sk oa s}[u = z] *
        (1 / (m : ℝ≥0∞) * (eligDigests sk z.2 : ℕ)) := by
    rw [← tsum_add]
    refine le_trans (le_of_eq ?_) (tsum_le_tsum fun z => (?_ : Pr{let u ← advRun sk oa s}[u = z] *
      (1 / (m : ℝ≥0∞) * (q : ℕ)) ≤ _))
    · rw [ENNReal.tsum_mul_right, tsum_prEvent_eq_one, one_mul]
    · rw [← mul_add, ← mul_add, ← Nat.cast_add]
      exact mul_le_mul_right (mul_le_mul_right (Nat.cast_le.mpr (by omega)) _) _
  have hcost : ∀ z : (α × QueryLog signSpec) × OwnedCache Owner hashSpec,
      (¬ Dirty sk z.2 ∧ ∃ M ∈ msgsOf z.1.2, BadAt sk z.2 M) →
        1 ≤ guessPot sk (2 ^ 9 / m) ([] ++ msgsOf z.1.2) z.2 := by
    intro z hz
    rw [List.nil_append]
    unfold guessPot
    rw [ite_eq_right hz.1, ite_eq_left hz.2]
    exact le_self_add
  refine (prEvent_le_tsum_prEvent_mul_cost _ _ _ hcost).trans ?_
  refine ENNReal.le_of_add_le_add_right hfin ?_
  rw [add_comm (∑' z, Pr{let u ← advRun sk oa s}[u = z] *
    (1 / (m : ℝ≥0∞) * (eligDigests sk z.2 : ℕ)))]
  exact hexp.trans hfull

end Coverage

/-! ## The run -/

section Run

open Coverage

attribute [local irreducible] allPositions

variable {A : Adversary} {q qs : ℕ}
  {y : (Vector UInt8 40 × Node × SecretKey) × OwnedCache Owner hashSpec}

/-- **The accepted randomizers on the rest of the run, with the count of the eligible digest
points.** From a state at the end of the phase before the adversary of a regular key: the
probability that the run ends in a state that is not dirty, with a signed message whose accepted
digest point has a non-honest owner, is at most the expectation of `1 / m` times the number of
eligible digest points of the final state. -/
theorem prEvent_suffix_badAt_le_tsum_elig (hA : A.QueryBound q qs) {m : ℕ} (hm0 : m ≠ 0)
    (hN : m + (q + 2 ^ 32) = 2 ^ 160) (hy : y ∈ support (directPrefix .regular)) :
    Pr{let z ← directSuffix A y}[
        ¬ Dirty z.1.sk z.2 ∧ ∃ M ∈ z.1.signedList.map Prod.fst, BadAt z.1.sk z.2 M] ≤
      ∑' z, Pr{let u ← directSuffix A y}[u = z] *
        (1 / (m : ℝ≥0∞) * (eligDigests z.1.sk z.2 : ℕ)) := by
  obtain ⟨hmode, -, hinv, hcount, hpairs⟩ := regInv_prefix hy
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
  -- the event of the final state is the event at the end of the adversary's stage
  refine (prEvent_bind_le_prefix _ _ _ (fun a => ¬ Dirty y.1.2.2 a.2 ∧
    ∃ M ∈ msgsOf a.1.2, BadAt y.1.2.2 a.2 M) fun a ha b hb hE => ?_).trans ?_
  · have hinva := regInv_advRun hmode _ hinv a ha
    rw [List.nil_append] at hinva
    have hsb : Sound b.2 := sound_of_mem_support_run _ hinva.sound hb
    obtain ⟨hlog, hle⟩ := le_of_mem_support_run _ hb
    have hb' := mem_support_of_mem_support_simulateQ_run _ _ _ hb
    simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hb'
    obtain ⟨_, -, hb'⟩ := hb'
    rw [hb'] at hE
    exact badAt_stage_of_final hinva hsb hlog hle hE
  -- the count of the eligible digest points grows over the final verification
  refine (prEvent_badAt_le_tsum_elig hmode (A.main y.1.2.2.publicKey.encode)
    (isQueryBoundP_main hA _) hm0 hN hinv hcount hpairs).trans ?_
  refine tsum_prEvent_le_bind _ _ _ _ fun a _ b hb => mul_le_mul_right (Nat.cast_le.mpr ?_) _
  have hb' := mem_support_of_mem_support_simulateQ_run _ _ _ hb
  simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hb'
  obtain ⟨_, -, hb'⟩ := hb'
  obtain ⟨hlog, hle⟩ := le_of_mem_support_run _ hb
  rw [hb']
  exact eligDigests_mono hlog hle

/-- **One budget for the targets, the first-stage points and the digest points.** In the rest of
a run of the direct finish for an adversary of cost at most `q`: the fresh samples of non-honest
owners at points that are not message-dependent, the first-stage points with a non-honest owner
and the digest points with a non-honest owner are together at most `q`. -/
theorem count_regular_firsts_le (hA : A.QueryBound q qs) {mode : Mode}
    (hy : y ∈ support (directPrefix mode))
    {z : Transcript × OwnedCache Owner hashSpec} (hz : z ∈ support (directSuffix A y)) :
    freshClassCount Owner.honest (fun t => !isMsgPoint t) y.2 z.2 +
      (otherFirsts z.2 + otherDigests z.2) ≤ q := by
  have hq : otherCount Owner.honest z.2 ≤ q := by
    have h := otherCount_le_of_mem_support_run Owner.honest
      (isQueryBoundP_instrumentedSuffix hA (fun _ => pure ()) y.1) y.2 hz
    rwa [(directPrefix_facts hy).count, zero_add] at h
  have hmsg : otherFirsts z.2 + otherDigests z.2 ≤
      z.2.log.countP fun e => !Owner.honest e.1 && isMsgPoint e.2 := by
    refine countP_add_countP_le z.2.log _ _ _ (fun e _ h => ?_) (fun e _ h => ?_)
      fun e _ h h' => ?_
    · simp only [Bool.and_eq_true] at h ⊢
      exact ⟨h.1, isMsgPoint_of_isRole h.2 rfl⟩
    · simp only [Bool.and_eq_true] at h ⊢
      exact ⟨h.1, isMsgPoint_of_isRole h.2 rfl⟩
    · simp only [Bool.and_eq_true] at h h'
      have := (pointRole_of_isRole h.2).symm.trans (pointRole_of_isRole h'.2)
      cases this
  refine (add_le_add (freshClassCount_le Owner.honest _ y.2 z.2) hmsg).trans
    ((countP_add_countP_le z.2.log _ _ (fun e => !Owner.honest e.1) (fun e _ h => ?_)
      (fun e _ h => ?_) fun e _ h h' => ?_).trans hq)
  · simp only [Bool.and_eq_true] at h
    exact h.1
  · simp only [Bool.and_eq_true] at h
    exact h.1
  · simp only [Bool.and_eq_true, Bool.not_eq_true'] at h h'
    rw [h'.2] at h
    exact absurd h.2 (by simp)

/-- **The target hits and the accepted randomizers of a regular key, at unit cost.** For an
adversary of cost at most `q` with `q + 2^32 ≤ 2^159`, in the run of the direct finish of a
regular key: the probability that the adversary's output shows a collision of F, H or T, a
digit-hash collision or the preimage of a derived sibling, or that the run ends in a state that
is not dirty with a signed message whose accepted digest point has a non-honest owner, is at
most `q / 2^160`. A query at a point that is not message-dependent is charged `2^-160` for the
target of its point; an eligible digest point is charged `1 / (2^160 - (q + 2^32))` for the live
pair that it may add, and it is paid by a first-stage point and a digest point of the adversary. -/
theorem prEvent_targetWin_or_badAt_le_unit (hA : A.QueryBound q qs)
    (hq : q + 2 ^ 32 ≤ 2 ^ 159) :
    Pr{let z ← directRun .regular A}[
        (CollisionWin z ∨ ResidualWin .digitCollision z ∨ ResidualWin .siblingPreimage z) ∨
          (¬ Dirty z.1.sk z.2 ∧ ∃ M ∈ z.1.signedList.map Prod.fst, BadAt z.1.sk z.2 M)] ≤
      q / 2 ^ 160 := by
  have h160 : (2 : ℕ) ^ 160 = 2 ^ 159 + 2 ^ 159 := by norm_num
  have hlt : q + 2 ^ 32 < 2 ^ 160 := by omega
  refine prEvent_directRun_le_of_suffix fun y hy => ?_
  have hp := directPrefix_facts hy
  have hm0 : 2 ^ 160 - (q + 2 ^ 32) ≠ 0 := Nat.sub_ne_zero_of_lt hlt
  have hN : 2 ^ 160 - (q + 2 ^ 32) + (q + 2 ^ 32) = 2 ^ 160 := Nat.sub_add_cancel hlt.le
  -- the target hits
  have hF := (credit_freshHit (honest := Owner.honest)
    (cls := fun t => !isMsgPoint t) (ε := 1 / 2 ^ 160)
    (hit := Shared.JointHit y.1.2.2 y.2) (Shared.prEvent_jointHit_le _ _)
    (fun t u h => by simp [h.1]) y.2).prEvent_le
      (instrumentedSuffix A (fun _ => pure ()) y.1) y.2 (not_freshBad_self hp.logged)
  -- the accepted randomizers
  have hG := prEvent_suffix_badAt_le_tsum_elig hA hm0 hN hy
  -- an eligible digest point costs at most two units
  have hle : 1 / ((2 ^ 160 - (q + 2 ^ 32) : ℕ) : ℝ≥0∞) ≤ 2 * (1 / 2 ^ 160) := by
    have h2 : (2 : ℝ≥0∞) * (1 / 2 ^ 160) = 1 / ((2 ^ 159 : ℕ) : ℝ≥0∞) :=
      calc (2 : ℝ≥0∞) * (1 / 2 ^ 160) = 2 * 1 / (2 * 2 ^ 159) := by
            rw [mul_one, mul_one_div]
            norm_num
        _ = 1 / ((2 ^ 159 : ℕ) : ℝ≥0∞) := by
            rw [ENNReal.mul_div_mul_left _ _ (by norm_num) (by norm_num), Nat.cast_pow,
              Nat.cast_ofNat]
    rw [h2]
    exact ENNReal.div_le_div_left (Nat.cast_le.mpr (by omega)) 1
  calc _ ≤ Pr{let z ← directSuffix A y}[
          FreshBad Owner.honest y.2 (Shared.JointHit y.1.2.2 y.2) z.2 ∨
            (¬ Dirty z.1.sk z.2 ∧ ∃ M ∈ z.1.signedList.map Prod.fst, BadAt z.1.sk z.2 M)] :=
        prEvent_mono_of_support _ _ _ fun z hz hE =>
          hE.imp (fun h => .inr (Shared.freshHit_of_targetWin hy hz h)) id
    _ ≤ _ := (prEvent_or_le _ _ _).trans (add_le_add hF hG)
    _ = ∑' z, Pr{let u ← directSuffix A y}[u = z] *
          (1 / 2 ^ 160 * (freshClassCount Owner.honest (fun t => !isMsgPoint t) y.2
              z.2 : ℕ) +
            1 / ((2 ^ 160 - (q + 2 ^ 32) : ℕ) : ℝ≥0∞) * (eligDigests z.1.sk z.2 : ℕ)) := by
        rw [← tsum_add]
        exact tsum_congr fun z => (mul_add _ _ _).symm
    _ ≤ q / 2 ^ 160 := tsum_prEvent_mul_le_of_forall_mem_support _ fun z hz => by
        have hs : Sound z.2 := sound_of_mem_support_run _ (regInv_prefix hy).2.2.1.sound hz
        have htwo := two_mul_eligDigests_le (sk := z.1.sk) hs
        have hc := count_regular_firsts_le hA hy hz
        calc _ ≤ 1 / 2 ^ 160 * (freshClassCount Owner.honest (fun t => !isMsgPoint t) y.2
              z.2 : ℕ) + 1 / 2 ^ 160 * ((2 * eligDigests z.1.sk z.2 : ℕ) : ℝ≥0∞) := by
              refine add_le_add le_rfl ((mul_le_mul_left hle _).trans (le_of_eq ?_))
              push_cast
              ring
          _ ≤ 1 / 2 ^ 160 * (q : ℕ) := by
              rw [← mul_add, ← Nat.cast_add]
              exact mul_le_mul_right (Nat.cast_le.mpr (by omega)) _
          _ = q / 2 ^ 160 := by rw [mul_comm, mul_one_div]

end Run

end BonsaiProof.ROM
