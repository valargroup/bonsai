import BonsaiProof.ROM.CoverageRegularSearch

/-!
# The state of the run of a regular key at signing boundaries

The invariant of the signing oracle of a regular key, and the deterministic facts about accepted
and prepared randomizers that the coverage bound of regular keys uses. The messages are messages
with their contexts; a signing query that is refused for its context changes neither the state
nor the signed messages (`regInv_sign`).

- `Cand sk s M c y x d`: the state `s` holds the three answers of the candidate `c` for `M`.
- `First sk s M c`: every smaller candidate is in the cache and has a digest that is not live.
- `RegInv sk signed s`: at a signing boundary, the randomizer search of every signed message is
  settled by the cache, and every message-dependent point with an honest owner was sampled by the
  signing oracle at a candidate of a signed message before which no candidate is live.
- `BadAt sk s M`: the digest point of the accepted candidate of `M` has a non-honest owner.
- `LivePt sk P s p`, for a predicate `P` on messages (the signed ones): `p` is the first-stage
  point of a prepared live pair, a message outside `P` and a randomizer whose digest is known
  and live. `pairs` is their number.
- `regInv_ext`, `regInv_sign`: the invariant is kept by other owners and by the signing oracle.
- `pairs_record_le`: a fresh sample of another owner adds at most one live pair, and only if it
  is a live digest, unless the state becomes dirty.
- `pairs_sign_le`: a signing query for `M` adds no live pair of another message.
-/

open OracleSpec OracleComp ENNReal

namespace BonsaiProof.ROM

open BonsaiSpec.Scheme BonsaiSpec.Security.Oracle BonsaiSpec.Security.Games BonsaiProof.Scheme
  BonsaiProof.StandardModel BonsaiProof.ROM.Coverage

namespace Coverage

/-! ## Candidates in a cache -/

section Cand

/-- A search over a cache that ends with a result: the attempts before it failed. -/
theorem searchFrom_option_first {α : Type} {attempt : UInt32 → Option (Option α)} (fuel : ℕ)
    (c c' : UInt32) (r : α) (h : searchFrom attempt fuel c = some (some (c', r))) :
    ∃ j < fuel, c' = c + UInt32.ofNat j ∧ attempt c' = some (some r) ∧
      ∀ i < j, attempt (c + UInt32.ofNat i) = some none := by
  induction fuel generalizing c with
  | zero => cases h
  | succ fuel ih =>
    rw [searchFrom_option_succ] at h
    cases hc : attempt c with
    | none => rw [hc] at h; cases h
    | some r' =>
      rw [hc] at h
      cases r' with
      | some r' =>
        obtain ⟨rfl, rfl⟩ : c = c' ∧ r' = r := by simpa using h
        exact ⟨0, Nat.succ_pos _, (UInt32.add_zero c).symm, hc, fun i hi => by omega⟩
      | none =>
        obtain ⟨j, hj, hc', hr, hlt⟩ := ih (c + 1) h
        refine ⟨j + 1, by omega, by rw [SpecLemmas.add_ofNat_succ, hc'], hr, fun i hi => ?_⟩
        cases i with
        | zero => rw [show c + UInt32.ofNat 0 = c from UInt32.add_zero c]; exact hc
        | succ i => rw [SpecLemmas.add_ofNat_succ]; exact hlt i (by omega)

variable (sk : SecretKey) (s : OwnedCache Owner hashSpec) (M : Bytes)

/-- The state holds the three answers of the candidate `c` for the message `M`. -/
def Cand (c : UInt32) (y x d : Vector UInt8 64) : Prop :=
  getY sk s M c = some y ∧ getI sk s (first20 y) M = some x ∧ getD sk s (first20 y) x = some d

/-- Every candidate before `c` is in the cache, with a digest that is not live. -/
def First (c : UInt32) : Prop := ∀ c' < c, ∃ y x d, Cand sk s M c' y x d ∧ ¬ LiveD d

/-- The digest point of the accepted candidate of `M` has a non-honest owner. -/
def BadAt : Prop :=
  ∃ c y x d, Cand sk s M c y x d ∧ First sk s M c ∧ LiveD d ∧
    ∃ o : Owner, (o, dPt sk (first20 y) x) ∈ s.log ∧ o.honest = false

variable {sk s M} {s' : OwnedCache Owner hashSpec}

theorem Cand.mono {c : UInt32} {y x d : Vector UInt8 64} (h : Cand sk s M c y x d)
    (hle : s.cache ≤ s'.cache) : Cand sk s' M c y x d :=
  ⟨hle h.1, hle h.2.1, hle h.2.2⟩

theorem Cand.eq {c : UInt32} {y x d y' x' d' : Vector UInt8 64} (h : Cand sk s M c y x d)
    (h' : Cand sk s M c y' x' d') : y = y' ∧ x = x' ∧ d = d' := by
  obtain rfl : y = y' := Option.some.inj (h.1.symm.trans h'.1)
  obtain rfl : x = x' := Option.some.inj (h.2.1.symm.trans h'.2.1)
  exact ⟨rfl, rfl, Option.some.inj (h.2.2.symm.trans h'.2.2)⟩

theorem First.mono {c : UInt32} (h : First sk s M c) (hle : s.cache ≤ s'.cache) :
    First sk s' M c := fun c' hc' =>
  let ⟨y, x, d, hc, hd⟩ := h c' hc'
  ⟨y, x, d, hc.mono hle, hd⟩

/-- Two live candidates before which no candidate is live are the same. -/
theorem First.unique {c c' : UInt32} {y x d y' x' d' : Vector UInt8 64}
    (hc : Cand sk s M c y x d) (hf : First sk s M c) (hd : LiveD d)
    (hc' : Cand sk s M c' y' x' d') (hf' : First sk s M c') (hd' : LiveD d') : c = c' := by
  rcases lt_trichotomy c.toNat c'.toNat with h | h | h
  · obtain ⟨_, _, _, h1, h2⟩ := hf' c (UInt32.lt_iff_toNat_lt.mpr h)
    exact absurd ((hc.eq h1).2.2 ▸ hd) h2
  · exact UInt32.toNat_inj.mp h
  · obtain ⟨_, _, _, h1, h2⟩ := hf c' (UInt32.lt_iff_toNat_lt.mpr h)
    exact absurd ((hc'.eq h1).2.2 ▸ hd') h2

/-- A candidate read from a cache. -/
theorem candidate_ofCache (hmode : sk.mode = .regular) {c : UInt32}
    {r : Option (Node × Vector UInt8 64)}
    (h : randomizerCandidate (Hashes.ofCache s.cache) sk M c = some r) :
    ∃ y x d, Cand sk s M c y x d ∧ ((LiveD d ∧ r = some (first20 y, d)) ∨
      (¬ LiveD d ∧ r = none)) := by
  unfold randomizerCandidate at h
  obtain ⟨R, hR, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨D, hD, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.mp hR
  unfold messageDigest at hD
  obtain ⟨x, hx, hD⟩ := Option.bind_eq_some_iff.mp hD
  refine ⟨y, x, D, ⟨(query_ofCache _ _).symm.trans hy, (query_ofCache _ _).symm.trans hx,
    (query_ofCache _ _).symm.trans hD⟩, ?_⟩
  rw [hmode] at h
  have h' := Option.some.inj h
  by_cases hl : LiveD D
  · have ha : acceptsPosition .regular (positionJ D) = true := hl
    rw [ha] at h'
    exact .inl ⟨hl, h'.symm⟩
  · have ha : acceptsPosition .regular (positionJ D) = false := by
      simpa [acceptsPosition, LiveD] using hl
    rw [ha] at h'
    exact .inr ⟨hl, h'.symm⟩

/-- The randomizer search of `M` is settled by the cache: it found the first live candidate, or
every candidate is in the cache and none is live. -/
def Settled (sk : SecretKey) (s : OwnedCache Owner hashSpec) (M : Bytes)
    (r : Option (UInt32 × Node × Vector UInt8 64)) : Prop :=
  (∃ c y x d, r = some (c, first20 y, d) ∧ Cand sk s M c y x d ∧ First sk s M c ∧ LiveD d) ∨
    (r = none ∧ ∀ c, ∃ y x d, Cand sk s M c y x d ∧ ¬ LiveD d)

theorem settled_of_ofCache (hmode : sk.mode = .regular)
    {r : Option (UInt32 × Node × Vector UInt8 64)}
    (h : findRandomizer (Hashes.ofCache s.cache) sk M = some r) : Settled sk s M r := by
  cases r with
  | none =>
    refine .inr ⟨rfl, fun c => ?_⟩
    obtain ⟨y, x, d, hc, h | h⟩ :=
      candidate_ofCache hmode (smallestCounter_option_eq_some_none h c)
    · cases h.2
    · exact ⟨y, x, d, hc, h.1⟩
  | some r =>
    obtain ⟨c, R, D⟩ := r
    obtain ⟨j, hj, hcj, hr, hlt⟩ := searchFrom_option_first _ _ _ _ h
    obtain ⟨y, x, d, hc, h | h⟩ := candidate_ofCache hmode hr
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h.2)
      refine .inl ⟨c, y, x, D, rfl, hc, fun c' hc' => ?_, h.1⟩
      have hj' : c.toNat = j := by
        rw [hcj, UInt32.zero_add, UInt32.toNat_ofNat']
        exact Nat.mod_eq_of_lt hj
      have h0 := hlt c'.toNat (by rw [← hj']; exact UInt32.lt_iff_toNat_lt.mp hc')
      rw [UInt32.zero_add, UInt32.ofNat_toNat] at h0
      obtain ⟨y', x', d', hc', h | h⟩ := candidate_ofCache hmode h0
      · cases h.2
      · exact ⟨y', x', d', hc', h.1⟩
    · cases h.2

theorem Settled.mono {r : Option (UInt32 × Node × Vector UInt8 64)} (h : Settled sk s M r)
    (hle : s.cache ≤ s'.cache) : Settled sk s' M r := by
  rcases h with ⟨c, y, x, d, hr, hc, hf, hd⟩ | ⟨hr, h⟩
  · exact .inl ⟨c, y, x, d, hr, hc.mono hle, hf.mono hle, hd⟩
  · exact .inr ⟨hr, fun c => let ⟨y, x, d, hc, hd⟩ := h c; ⟨y, x, d, hc.mono hle, hd⟩⟩

/-- A candidate before which no candidate is live is in a cache that settles the search. -/
theorem Settled.cand {r : Option (UInt32 × Node × Vector UInt8 64)} (h : Settled sk s M r)
    {c : UInt32} (hc : ∀ c' < c, ∀ y x d, Cand sk s M c' y x d → ¬ LiveD d) :
    (∃ y x d, Cand sk s M c y x d) ∧ First sk s M c := by
  rcases h with ⟨c₀, y, x, d, -, hc₀, hf, hd⟩ | ⟨-, h⟩
  · rcases lt_trichotomy c.toNat c₀.toNat with hlt | heq | hgt
    · obtain ⟨y', x', d', h', -⟩ := hf c (UInt32.lt_iff_toNat_lt.mpr hlt)
      exact ⟨⟨y', x', d', h'⟩, fun c' hc' => hf c' (UInt32.lt_iff_toNat_lt.mpr
        ((UInt32.lt_iff_toNat_lt.mp hc').trans hlt))⟩
    · obtain rfl := UInt32.toNat_inj.mp heq
      exact ⟨⟨y, x, d, hc₀⟩, hf⟩
    · exact absurd hd (hc c₀ (UInt32.lt_iff_toNat_lt.mpr hgt) y x d hc₀)
  · exact ⟨let ⟨y, x, d, h', _⟩ := h c; ⟨y, x, d, h'⟩, fun c' _ => h c'⟩

/-- **A bad accepted candidate was bad when the search was settled.** -/
theorem BadAt.of_le {r : Option (UInt32 × Node × Vector UInt8 64)} (h : BadAt sk s' M)
    (hr : Settled sk s M r) (hs : Sound s) (hs' : Sound s') (hlog : s.log <:+ s'.log)
    (hle : s.cache ≤ s'.cache) : BadAt sk s M := by
  obtain ⟨c, y, x, d, hc, hf, hd, o, ho, hon⟩ := h
  rcases hr with ⟨c₀, y₀, x₀, d₀, -, hc₀, hf₀, hd₀⟩ | ⟨-, h⟩
  · obtain rfl := First.unique hc hf hd (hc₀.mono hle) (hf₀.mono hle) hd₀
    obtain ⟨rfl, rfl, rfl⟩ := hc.eq (hc₀.mono hle)
    obtain ⟨o', ho'⟩ := hs.covered (dPt sk (first20 y) x)
      (Option.isSome_iff_exists.mpr ⟨d, hc₀.2.2⟩)
    obtain rfl := hs'.owner_eq ho (hlog.subset ho')
    exact ⟨c, y, x, d, hc₀, hf₀, hd, o, ho', hon⟩
  · obtain ⟨y₀, x₀, d₀, hc₀, hd₀⟩ := h c
    exact absurd ((hc.eq (hc₀.mono hle)).2.2 ▸ hd) hd₀

end Cand

/-! ## The invariant -/

section Inv

variable {sk : SecretKey} {signed : List Bytes} {s s' : OwnedCache Owner hashSpec}

/-- **The invariant of the signing oracle of a regular key** at a signing boundary. -/
structure RegInv (sk : SecretKey) (signed : List Bytes) (s : OwnedCache Owner hashSpec) :
    Prop where
  sound : Sound s
  /-- A message-dependent point with an honest owner was sampled by the signing oracle. -/
  signOnly : ∀ o p, (o, p) ∈ s.log → o.honest = true → isMsgPoint p = true → o = Owner.sign
  /-- The randomizer search of every signed message is settled. -/
  settled : ∀ M ∈ signed, ∃ r, Settled sk s M r
  /-- A message-dependent point of the signing oracle belongs to a candidate of a signed message
  before which no candidate is live. -/
  prov : ∀ p, (Owner.sign, p) ∈ s.log → isMsgPoint p = true →
    ∃ M ∈ signed, ∃ c y x d, Cand sk s M c y x d ∧ First sk s M c ∧
      (p = randAt sk M c ∨ p = iPt sk (first20 y) M ∨ p = dPt sk (first20 y) x)

/-- Queries of non-honest owners keep the invariant. -/
theorem regInv_ext (h : RegInv sk signed s) (hs' : Sound s') (hle : s.cache ≤ s'.cache)
    {ext : List (Owner × Point)} (hlog : s'.log = ext ++ s.log)
    (hext : ∀ e ∈ ext, e.1.honest = false) : RegInv sk signed s' := by
  have hold : ∀ o p, (o, p) ∈ s'.log → o.honest = true → (o, p) ∈ s.log := fun o p hp ho => by
    rw [hlog] at hp
    refine (List.mem_append.mp hp).resolve_left fun he => ?_
    rw [show o.honest = false from hext _ he] at ho
    cases ho
  refine ⟨hs', fun o p hp ho hm => h.signOnly o p (hold o p hp ho) ho hm,
    fun M hM => let ⟨r, hr⟩ := h.settled M hM; ⟨r, hr.mono hle⟩, fun p hp hm => ?_⟩
  obtain ⟨M, hM, c, y, x, d, hc, hf, hcase⟩ := h.prov p (hold _ p hp rfl) hm
  exact ⟨M, hM, c, y, x, d, hc.mono hle, hf.mono hle, hcase⟩

/-- **A run of the signing oracle keeps the invariant**, with the message with its context
added. A query with a context of more than 255 bytes is refused without a hash query: the state
and the signed messages are unchanged. -/
theorem regInv_sign (hmode : sk.mode = .regular) (h : RegInv sk signed s)
    (query : Bytes × Bytes) {z : Except SignError Bytes × OwnedCache Owner hashSpec}
    (hz : z ∈ support ((simulateQ (ownedRomImpl Owner hashSpec)
      (ownedSigningOracle sk query)).run s)) :
    RegInv sk (signed ++ (messageWithContext query.1 query.2).toList) z.2 := by
  cases hM' : messageWithContext query.1 query.2 with
  | none =>
    rw [ownedSigningOracle_of_not_valid sk (validContext_of_none hM'), simulateQ_pure,
      StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    rw [hz]
    simpa using h
  | some M =>
  rw [Option.toList_some]
  have hs' : Sound z.2 := sound_of_mem_support_run _ h.sound hz
  have hle : s.cache ≤ z.2.cache := (le_of_mem_support_run _ hz).2
  obtain ⟨hrun, ext, hlog, hown⟩ :=
    tagged_run Owner.sign (signingOracle sk query) (a := z.1) (s' := z.2) hz
  rw [signingOracle_of_some sk hM'] at hrun
  have hnat := (natural_signMessageWithContext sk M).map signAnswer
  have hcache := hnat.ofCache_of_mem_support_run hrun
  obtain ⟨r, hr, -⟩ := Option.map_eq_some_iff.mp hcache
  unfold signMessageWithContext at hr
  obtain ⟨found, hfr, -⟩ := Option.bind_eq_some_iff.mp hr
  have hset : Settled sk z.2 M found := settled_of_ofCache hmode hfr
  refine ⟨hs', fun o p hp ho hm => ?_, fun M' hM' => ?_, fun p hp hm => ?_⟩
  · rw [hlog] at hp
    rcases List.mem_append.mp hp with he | he
    · exact (hown _ he).1
    · exact h.signOnly o p he ho hm
  · rcases List.mem_append.mp hM' with hM' | hM'
    · obtain ⟨r, hr⟩ := h.settled M' hM'
      exact ⟨r, hr.mono hle⟩
    · rw [List.mem_singleton.mp hM']
      exact ⟨found, hset⟩
  · rw [hlog] at hp
    rcases List.mem_append.mp hp with he | he
    · have hf := tableOf_agrees z.2.cache
      have hsome : (z.2.cache p).isSome = true :=
        hs'.logged (Owner.sign, p) (by rw [hlog]; exact List.mem_append_left _ he)
      obtain ⟨q, hq, hqp⟩ := hnat.sampled_mem_trace hrun hf (hown _ he).2 hsome
      rw [trace_map] at hq
      obtain ⟨c, hlt, hcase⟩ := msg_signMessageWithContext (Hashes.ofTable (tableOf z.2.cache))
        sk M q hq (by rw [hqp]; exact hm)
      -- the values of a cached candidate under the table
      have hval : ∀ c' y x d, Cand sk z.2 M c' y x d →
          candidateR (Hashes.ofTable (tableOf z.2.cache)) sk M c' = first20 y ∧
          candidateI (Hashes.ofTable (tableOf z.2.cache)) sk M c' = x ∧
          candidateD (Hashes.ofTable (tableOf z.2.cache)) sk M c' = d := by
        intro c' y x d hc'
        have hy : (tableOf z.2.cache (randAt sk M c') : Vector UInt8 64) = y := hf hc'.1
        have hx : (tableOf z.2.cache (iPt sk (first20 y) M) : Vector UInt8 64) = x := hf hc'.2.1
        have hd : (tableOf z.2.cache (dPt sk (first20 y) x) : Vector UInt8 64) = d := hf hc'.2.2
        have h1 : candidateR (Hashes.ofTable (tableOf z.2.cache)) sk M c' = first20 y :=
          congrArg first20 hy
        have h2 : candidateI (Hashes.ofTable (tableOf z.2.cache)) sk M c' = x := by
          unfold candidateI
          rw [h1]
          exact hx
        refine ⟨h1, h2, ?_⟩
        unfold candidateD
        rw [h1, h2]
        exact hd
      obtain ⟨⟨y, x, d, hc⟩, hfirst⟩ := hset.cand (c := c) fun c' hc' y x d hcand hl => by
        have h0 := hlt c' hc'
        rw [(hval c' y x d hcand).2.2, hmode] at h0
        have ha : acceptsPosition .regular (positionJ d) = true := hl
        rw [ha] at h0
        cases h0
      obtain ⟨h1, h2, -⟩ := hval c y x d hc
      rw [h1, h2, hqp] at hcase
      exact ⟨M, by simp, c, y, x, d, hc, hfirst, hcase⟩
    · obtain ⟨M', hM', c, y, x, d, hc, hf, hcase⟩ := h.prov p he hm
      exact ⟨M', List.mem_append_left _ hM', c, y, x, d, hc.mono hle, hf.mono hle, hcase⟩

/-- A first-stage point of the signing oracle belongs to a signed message. -/
theorem RegInv.mem_signed_of_iPt (h : RegInv sk signed s) {o : Owner} {R : Node} {M : Bytes}
    (hmem : (o, iPt sk R M) ∈ s.log) (ho : o.honest = true) : M ∈ signed := by
  obtain rfl := h.signOnly _ _ hmem ho (isMsgPoint_iPt R M)
  obtain ⟨M', hM', c, y, x, d, -, -, hp | hp | hp⟩ := h.prov _ hmem (isMsgPoint_iPt R M)
  · exact absurd hp.symm (randAt_ne_iPt M' M c R)
  · rw [(iPt_inj hp).2]
    exact hM'
  · exact absurd hp (iPt_ne_dPt M R _ _)

/-- A digest point of the signing oracle is the digest point of a candidate of a signed
message. -/
theorem RegInv.cand_of_dPt (h : RegInv sk signed s) {o : Owner} {R : Node} {x : Vector UInt8 64}
    (hmem : (o, dPt sk R x) ∈ s.log) (ho : o.honest = true) :
    o = Owner.sign ∧ ∃ M ∈ signed, ∃ c y d, Cand sk s M c y x d ∧ First sk s M c ∧
      R = first20 y := by
  obtain rfl := h.signOnly _ _ hmem ho (isMsgPoint_dPt R x)
  refine ⟨rfl, ?_⟩
  obtain ⟨M', hM', c, y, x', d, hc, hf, hp | hp | hp⟩ := h.prov _ hmem (isMsgPoint_dPt R x)
  · exact absurd hp.symm (randAt_ne_dPt M' c R x)
  · exact absurd hp.symm (iPt_ne_dPt M' _ R x)
  · obtain ⟨hR, rfl⟩ := dPt_inj hp
    exact ⟨M', hM', c, y, d, hc, hf, hR⟩

/-- Two messages with one first-stage digest at one randomizer make the state dirty. -/
theorem dirty_of_collision (hs : Sound s) {R : Node} {M M' : Bytes} {x : Vector UInt8 64}
    (hx : getI sk s R M = some x) (hx' : getI sk s R M' = some x) (hne : M ≠ M') :
    Dirty sk s := by
  obtain ⟨o₁, h₁⟩ := hs.covered (iPt sk R M) (Option.isSome_iff_exists.mpr ⟨x, hx⟩)
  obtain ⟨o₂, h₂⟩ := hs.covered (iPt sk R M') (Option.isSome_iff_exists.mpr ⟨x, hx'⟩)
  have hne' : (o₁, iPt sk R M) ≠ (o₂, iPt sk R M') := fun h =>
    hne (iPt_inj (Prod.mk.inj h).2).2
  rcases exists_split_of_mem h₁ h₂ hne' with ⟨l₁, l₂, hl, hmem⟩ | ⟨l₁, l₂, hl, hmem⟩
  · exact .inr (.inr ⟨l₁, _, l₂, hl, _, hmem, by simp [linkC, isRole_iPt], x, x, hx, hx', rfl⟩)
  · exact .inr (.inr ⟨l₁, _, l₂, hl, _, hmem, by simp [linkC, isRole_iPt], x, x, hx', hx, rfl⟩)

/-- A first-stage point that is newer than its digest point makes the state dirty. -/
theorem dirty_of_newer {s₀ : OwnedCache Owner hashSpec} (hs : Sound s)
    {ext : List (Owner × Point)} (hlog : s.log = ext ++ s₀.log) {R : Node} {M : Bytes}
    {x d : Vector UInt8 64} {o : Owner} (hx : getI sk s R M = some x)
    (hd : getD sk s R x = some d) (hD : (o, dPt sk R x) ∈ s₀.log)
    (hI : getI sk s₀ R M = none) (hs₀ : s₀.Logged) : Dirty sk s := by
  obtain ⟨o₁, h₁⟩ := hs.covered (iPt sk R M) (Option.isSome_iff_exists.mpr ⟨x, hx⟩)
  rw [hlog] at h₁
  have h₂ : (o₁, iPt sk R M) ∈ ext := (List.mem_append.mp h₁).resolve_right fun he => by
    have := hs₀ _ he
    rw [show s₀.cache (o₁, iPt sk R M).2 = none from hI] at this
    cases this
  obtain ⟨l₁, l₂, hl⟩ := List.append_of_mem h₂
  refine .inr (.inl ⟨l₁, (o₁, iPt sk R M), l₂ ++ s₀.log, by rw [hlog, hl]; simp, (o, dPt sk R x),
    List.mem_append_right _ hD, ?_, x, d, hx, hd, ?_⟩)
  · simp [linkID, isRole_iPt, isRole_dPt]
  · simp [hitP, dArg, decode_dPt, asDigest, iPt, Call.point]

end Inv

/-! ## Prepared live pairs -/

section Pairs

variable {sk : SecretKey} {signed : List Bytes} {s s' : OwnedCache Owner hashSpec}

/-- `p` is the first-stage point of a message that satisfies `P`, and its digest is known and
live. -/
def LivePt (sk : SecretKey) (P : Bytes → Prop) (s : OwnedCache Owner hashSpec) (p : Point) : Prop :=
  ∃ R M x d, p = iPt sk R M ∧ P M ∧ getI sk s R M = some x ∧ getD sk s R x = some d ∧ LiveD d

open Classical in
/-- The number of live pairs of the messages that satisfy `P`. -/
noncomputable def pairs (sk : SecretKey) (P : Bytes → Prop) (s : OwnedCache Owner hashSpec) : ℕ :=
  s.log.countP fun e => decide (LivePt sk P s e.2)

/-- A logged first-stage point keeps its answer. -/
theorem getI_of_mem (hs : s.Logged) (hle : s.cache ≤ s'.cache) {o : Owner} {R : Node} {M : Bytes}
    (hmem : (o, iPt sk R M) ∈ s.log) {x : Vector UInt8 64} (hx : getI sk s' R M = some x) :
    getI sk s R M = some x := cache_eq_of_le hs hle hmem hx

/-- **A fresh sample of one owner adds at most one live pair**, and only if it is a live digest at
a digest point, unless the state becomes dirty. -/
theorem pairs_record_le (P : Bytes → Prop) (hs : Sound s) {o : Owner} {p : Point}
    (hp : s.cache p = none) (u : p.Out) (hclean : ¬ Dirty sk (s.record o p u))
    [Decidable (∃ R x, p = dPt sk R x ∧ LiveD (asDigest p u))] :
    pairs sk P (s.record o p u) ≤
      pairs sk P s + if ∃ R x, p = dPt sk R x ∧ LiveD (asDigest p u) then 1 else 0 := by
  classical
  have hs' : Sound (s.record o p u) := sound_record hs hp u
  have hle : s.cache ≤ (s.record o p u).cache := QueryCache.le_cacheQuery _ hp
  -- the new entry is not a live pair
  have hnew : ¬ LivePt sk P (s.record o p u) p := by
    rintro ⟨R, M, x, d, rfl, -, hx, hd, -⟩
    have hd₀ : getD sk s R x = some d := by
      rw [← hd]
      exact (record_cache_of_ne s o _ u (iPt_ne_dPt M R R x).symm).symm
    obtain ⟨o', ho'⟩ := hs.covered (dPt sk R x) (Option.isSome_iff_exists.mpr ⟨d, hd₀⟩)
    exact hclean (dirty_of_newer (s₀ := s) (ext := [(o, iPt sk R M)]) hs' rfl hx hd ho' hp
      hs.logged)
  -- an old entry that became a live pair
  have hold : ∀ e ∈ s.log, LivePt sk P (s.record o p u) e.2 → ¬ LivePt sk P s e.2 →
      ∃ R M x, e.2 = iPt sk R M ∧ getI sk (s.record o p u) R M = some x ∧ p = dPt sk R x ∧
        LiveD (asDigest p u) := by
    rintro ⟨oe, pe⟩ he ⟨R, M, x, d, rfl, hP, hx, hd, hl⟩ hno
    have hx₀ := getI_of_mem (sk := sk) hs.logged hle he hx
    have hpd : p = dPt sk R x := by
      by_contra hne
      refine hno ⟨R, M, x, d, rfl, hP, hx₀, ?_, hl⟩
      rw [← hd]
      exact (record_cache_of_ne s o p u (Ne.symm hne)).symm
    refine ⟨R, M, x, rfl, hx, hpd, ?_⟩
    subst hpd
    have hud : (u : Vector UInt8 64) = d :=
      Option.some.inj ((QueryCache.cacheQuery_self s.cache (dPt sk R x) u).symm.trans hd)
    exact (show LiveD u from hud ▸ hl)
  have hsplit : ∀ l : List (Owner × Point),
      l.countP (fun e => decide (LivePt sk P (s.record o p u) e.2)) ≤
        l.countP (fun e => decide (LivePt sk P s e.2)) +
          l.countP (fun e => decide (LivePt sk P (s.record o p u) e.2 ∧ ¬ LivePt sk P s e.2)) := by
    intro l
    induction l with
    | nil => simp
    | cons e l ih =>
      simp only [List.countP_cons, decide_eq_true_eq]
      by_cases h1 : LivePt sk P (s.record o p u) e.2 <;> by_cases h2 : LivePt sk P s e.2 <;>
        simp only [h1, h2, not_true, not_false_iff, and_true, and_false, ↓reduceIte] <;> omega
  have hcount : pairs sk P (s.record o p u) =
      s.log.countP fun e => decide (LivePt sk P (s.record o p u) e.2) := by
    change List.countP _ ((o, p) :: s.log) = _
    rw [List.countP_cons]
    simp [hnew]
  rw [hcount]
  refine (hsplit s.log).trans (Nat.add_le_add_left ?_ _)
  split
  · refine countP_le_one_of_unique _ _ hs.nodup_log fun e he e' he' h1 h2 => ?_
    rw [decide_eq_true_eq] at h1 h2
    obtain ⟨R, M, x, hpe, hx, hpd, -⟩ := hold e he h1.1 h1.2
    obtain ⟨R', M', x', hpe', hx', hpd', -⟩ := hold e' he' h2.1 h2.2
    obtain ⟨rfl, rfl⟩ := dPt_inj (hpd.symm.trans hpd')
    obtain rfl : M = M' := by
      by_contra hne
      exact hclean (dirty_of_collision hs' hx hx' hne)
    obtain ⟨oe, pe⟩ := e
    obtain ⟨oe', pe'⟩ := e'
    dsimp only at hpe hpe'
    subst hpe hpe'
    rw [hs.owner_eq he he']
  · rename_i hno
    refine (List.countP_eq_zero.mpr fun e he h => hno ?_).le
    rw [decide_eq_true_eq] at h
    obtain ⟨R, M, x, -, -, hpd, hl⟩ := hold e he h.1 h.2
    exact ⟨R, x, hpd, hl⟩

/-- **A signing query for `M` adds no live pair of a message that is still unsigned**, unless the
state becomes dirty. -/
theorem pairs_sign_le (hs : Sound s) {M : Bytes} (h' : RegInv sk (signed ++ [M]) s')
    {ext : List (Owner × Point)} (hlog : s'.log = ext ++ s.log) (hle : s.cache ≤ s'.cache)
    (hext : ∀ e ∈ ext, e.1 = Owner.sign) (hclean : ¬ Dirty sk s') :
    pairs sk (· ∉ signed ++ [M]) s' ≤ pairs sk (· ∉ signed ++ [M]) s := by
  classical
  unfold pairs
  rw [hlog, List.countP_append]
  have h0 : ext.countP (fun e => decide (LivePt sk (· ∉ signed ++ [M]) s' e.2)) = 0 := by
    refine List.countP_eq_zero.mpr fun e he h => ?_
    rw [decide_eq_true_eq] at h
    obtain ⟨R, M', x, d, hp, hM', -⟩ := h
    refine hM' (h'.mem_signed_of_iPt (o := e.1) (R := R) ?_ (by rw [hext e he]; rfl))
    rw [hlog, ← hp]
    exact List.mem_append_left _ he
  rw [h0, zero_add]
  refine List.countP_mono_left fun e he h => ?_
  rw [decide_eq_true_eq] at h ⊢
  obtain ⟨R, M', x, d, hp, hM', hx, hd, hl⟩ := h
  obtain ⟨oe, pe⟩ := e
  dsimp only at hp
  subst hp
  refine ⟨R, M', x, d, rfl, hM', getI_of_mem hs.logged hle he hx, ?_, hl⟩
  obtain ⟨o, ho⟩ := h'.sound.covered (dPt sk R x) (Option.isSome_iff_exists.mpr ⟨d, hd⟩)
  rw [hlog] at ho
  rcases List.mem_append.mp ho with ho' | ho'
  · exfalso
    obtain ⟨-, M'', hM'', c, y, d', hc, -, rfl⟩ := h'.cand_of_dPt (o := o) (R := R) (x := x)
      (by rw [hlog]; exact ho) (by rw [show o = Owner.sign from hext _ ho']; rfl)
    exact hclean (dirty_of_collision h'.sound hx hc.2.1 fun he => hM' (he ▸ hM''))
  · exact cache_eq_of_le hs.logged hle ho' hd

/-- The live pairs of a new message and of the messages that stay unsigned. -/
theorem pairs_add_le {M : Bytes} (hM : M ∉ signed) (s : OwnedCache Owner hashSpec) :
    pairs sk (· = M) s + pairs sk (· ∉ signed ++ [M]) s ≤ pairs sk (· ∉ signed) s := by
  classical
  refine countP_add_countP_le s.log _ _ _ (fun e _ h => ?_) (fun e _ h => ?_) fun e _ h h' => ?_
  · rw [decide_eq_true_eq] at h ⊢
    obtain ⟨R, M', x, d, hp, rfl, hr⟩ := h
    exact ⟨R, M', x, d, hp, hM, hr⟩
  · rw [decide_eq_true_eq] at h ⊢
    obtain ⟨R, M', x, d, hp, hM', hr⟩ := h
    exact ⟨R, M', x, d, hp, fun hm => hM' (List.mem_append_left _ hm), hr⟩
  · rw [decide_eq_true_eq] at h h'
    obtain ⟨R, M₁, x, d, hp, rfl, -⟩ := h
    obtain ⟨R', M₂, x', d', hp', hM₂, -⟩ := h'
    exact hM₂ ((iPt_inj (hp.symm.trans hp')).2 ▸ by simp)

/-- The randomizers of the live pairs of `M`. -/
theorem exists_live_set (hs : Sound s) (M : Bytes) :
    ∃ L : Finset Node, L.card ≤ pairs sk (· = M) s ∧
      ∀ R x d, getI sk s R M = some x → getD sk s R x = some d → LiveD d → R ∈ L := by
  classical
  let f : Owner × Point → Node := fun e =>
    ((iArgs e.2).map Prod.fst).getD (Vector.replicate 20 0)
  refine ⟨((s.log.filter fun e => decide (LivePt sk (· = M) s e.2)).map f).toFinset, ?_,
    fun R x d hx hd hl => ?_⟩
  · refine (List.toFinset_card_le _).trans ?_
    rw [List.length_map, ← List.countP_eq_length_filter]
    exact le_rfl
  · obtain ⟨o, ho⟩ := hs.covered (iPt sk R M) (Option.isSome_iff_exists.mpr ⟨x, hx⟩)
    refine List.mem_toFinset.mpr (List.mem_map.mpr ⟨(o, iPt sk R M), List.mem_filter.mpr ⟨ho, ?_⟩,
      by simp [f, iArgs, decode_iPt]⟩)
    rw [decide_eq_true_eq]
    exact ⟨R, M, x, d, rfl, rfl, hx, hd, hl⟩

/-- The known randomizers of an unsigned message number at most the non-honest entries. -/
theorem exists_known_set (h : RegInv sk signed s) {M : Bytes} (hM : M ∉ signed) :
    ∃ T : Finset Node, T.card ≤ otherCount Owner.honest s ∧
      ∀ R, getI sk s R M ≠ none → R ∈ T := by
  classical
  let f : Owner × Point → Node := fun e =>
    ((iArgs e.2).map Prod.fst).getD (Vector.replicate 20 0)
  refine ⟨((s.log.filter fun e => !Owner.honest e.1).map f).toFinset, ?_, fun R hR => ?_⟩
  · refine (List.toFinset_card_le _).trans ?_
    rw [List.length_map, ← List.countP_eq_length_filter]
    exact le_rfl
  · obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.mp hR
    obtain ⟨o, ho⟩ := h.sound.covered (iPt sk R M) (Option.isSome_iff_exists.mpr ⟨x, hx⟩)
    refine List.mem_toFinset.mpr (List.mem_map.mpr ⟨(o, iPt sk R M), List.mem_filter.mpr ⟨ho, ?_⟩,
      by simp [f, iArgs, decode_iPt]⟩)
    cases hon : o.honest with
    | true => exact absurd (h.mem_signed_of_iPt ho hon) hM
    | false => simp

end Pairs

end Coverage

end BonsaiProof.ROM
