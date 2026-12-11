import BonsaiProof.ROM.CoverageCustodyBound

/-!
# The randomizer search of a regular key against prepared randomizers

PROB1 is the statement about the randomizer search of a regular key: the search accepts the first
candidate whose digest has a live position, and the accepted digest is a fresh uniform digest
conditioned on a live position. This file proves it in the random-oracle model in the form that
the FORS coverage bound of regular keys (B3) needs, as a bound on the exception: the search
accepts a randomizer that the adversary prepared.

A regular signer tries randomizers `R` one after another and takes the first one whose digest has
a live position. The adversary can prepare randomizers for a message before the message is signed.
Only the accepted randomizer matters, so only the prepared randomizers whose digest is already
known and live matter: the finite set `L`.

- `Dirty sk s`: a point keyed by SK.prf was sampled by a non-honest owner, or a first-stage digest
  equals the first-stage input of an older digest point, or two first-stage digests collide.
- `SearchInv`: the hypotheses on the state before the candidate `c` of a search for `M` with
  `fuel` candidates left. The randomizer points of these candidates are not cached, the known
  randomizers of `M` (those with a cached first stage) number at most `τ - fuel`, and every known
  digest of `M` at a randomizer outside `L` is not live.
- `prEvent_search_le`: from such a state, the search ends in a state that is not dirty with a
  randomizer of `L` with probability at most `K`, for every `K` with
  `#L / 2^160 ≤ 2^-9 * K * (1 - τ / 2^160)`.

**Proof.** Each candidate is in `L` with probability at most `#L / 2^160`. If it is not a known
randomizer, its digest is a fresh sample or the state becomes dirty, and a fresh digest is live
with probability `2^-9`, which ends the search outside `L`. So the probability `K` satisfies
`K = #L / 2^160 + (1 - 2^-9 * (1 - τ / 2^160)) * K` at worst. The number of candidates does not
enter. Known randomizers whose digest is not yet known and candidates that repeat an earlier one
are covered by the same step: the first give a fresh digest, and the second a known digest that is
not live.
-/

open OracleSpec OracleComp ENNReal

namespace BonsaiProof.ROM

open BonsaiSpec.Scheme BonsaiSpec.Security.Oracle BonsaiSpec.Security.Games BonsaiProof.Scheme
  BonsaiProof.StandardModel BonsaiProof.ROM.Coverage

namespace Coverage

/-! ## Points and dirty states -/

/-- The position of a digest is live. -/
def LiveD (d : Vector UInt8 64) : Prop := isLive (positionJ d) = true

instance : DecidablePred LiveD := fun _ => inferInstanceAs (Decidable (_ = true))

variable {sk : SecretKey} {M : Bytes}

theorem randAt_inj {M M' : Bytes} {c c' : UInt32} (h : randAt sk M c = randAt sk M' c') :
    M = M' ∧ c = c' := by
  have := (decode_randAt (sk := sk) M c).symm.trans
    ((congrArg Encodings.decode h).trans (decode_randAt M' c'))
  injection this with this
  injection this with _ _ h1 h2
  exact ⟨h1, h2⟩

theorem randAt_ne_iPt (M M' : Bytes) (c : UInt32) (R : Node) : randAt sk M c ≠ iPt sk R M' :=
  fun h => by
    have := (decode_randAt (sk := sk) M c).symm.trans
      ((congrArg Encodings.decode h).trans (decode_iPt R M'))
    cases this

theorem randAt_ne_dPt (M : Bytes) (c : UInt32) (R : Node) (x : Vector UInt8 64) :
    randAt sk M c ≠ dPt sk R x := fun h => by
  have := (decode_randAt (sk := sk) M c).symm.trans
    ((congrArg Encodings.decode h).trans (decode_dPt R x))
  cases this

theorem iPt_ne_dPt (M : Bytes) (R R' : Node) (x : Vector UInt8 64) :
    iPt sk R M ≠ dPt sk R' x := fun h => by
  have := (decode_iPt (sk := sk) R M).symm.trans
    ((congrArg Encodings.decode h).trans (decode_dPt R' x))
  cases this

/-- The pairs of a first-stage point and an older digest point, with any owners. -/
def linkID (e e' : Owner × Point) : Bool := isRole .I e.2 && isRole .D e'.2

/-- **A dirty state.** A point keyed by SK.prf has a non-honest owner, or a first-stage digest
equals the first-stage input of an older digest point, or two first-stage digests collide. -/
def Dirty (sk : SecretKey) (s : OwnedCache Owner hashSpec) : Prop :=
  (∃ o person input, (o, Point.blake2bKey20 sk.skPrf person input) ∈ s.log ∧ o.honest = false) ∨
    PairHit (linkID) (hitP) s ∨ PairHit (linkC) hitC s

/-- A pair hit stays when the log and the cache grow. -/
theorem _root_.BonsaiProof.ROM.PairHit.mono {ι Ω : Type} {spec : OracleSpec ι}
    {link : Ω × ι → Ω × ι → Bool}
    {hit : (t : ι) → spec.Range t → (t' : ι) → spec.Range t' → Prop} {s s' : OwnedCache Ω spec}
    (h : PairHit link hit s) (hlog : s.log <:+ s'.log) (hle : s.cache ≤ s'.cache) :
    PairHit link hit s' := by
  obtain ⟨l₁, e, l₂, hl, e', he', hlink, u, u', hu, hu', hh⟩ := h
  obtain ⟨ext, hext⟩ := hlog
  exact ⟨ext ++ l₁, e, l₂, by rw [← hext, hl, List.append_assoc], e', he', hlink, u, u', hle hu,
    hle hu', hh⟩

/-- A dirty state stays dirty. -/
theorem Dirty.mono {s s' : OwnedCache Owner hashSpec} (h : Dirty sk s) (hlog : s.log <:+ s'.log)
    (hle : s.cache ≤ s'.cache) : Dirty sk s' := by
  rcases h with ⟨o, person, i, hm, ho⟩ | h | h
  · exact .inl ⟨o, person, i, hlog.subset hm, ho⟩
  · exact .inr (.inl (h.mono hlog hle))
  · exact .inr (.inr (h.mono hlog hle))

/-! ## The hash queries of one owner as a handler -/

/-- The hash queries of the owner `o` against the random oracle with owners. -/
def ownerImpl (o : Owner) : QueryImpl hashSpec (StateT (OwnedCache Owner hashSpec) ProbComp) :=
  ⟨fun t => ownedRomImpl Owner hashSpec (.inr (o, t))⟩

/-- A specification function run by the owner `o` is the function with the hash functions of
`ownerImpl o`. -/
theorem simulateQ_ownedRomImpl_tagged {α : Type}
    {g : (m : Type → Type) → [Monad m] → Hashes m → m α} (hg : Natural g) (o : Owner) :
    simulateQ (ownedRomImpl Owner hashSpec) (tagged o (g (OracleComp gameSpec) Hashes.oracle)) =
      g (StateT (OwnedCache Owner hashSpec) ProbComp) (Hashes.ofImpl (ownerImpl o)) := by
  rw [tagged, ← QueryImpl.simulateQ_compose, hg.simulateQ_oracle]
  congr 1
  simp only [Hashes.ofImpl, hashPart, ownerImpl, QueryImpl.apply_compose, tagImpl,
    simulateQ_spec_query]

/-- A randomizer candidate as three queries. -/
theorem randomizerCandidate_ofImpl {m : Type → Type} [Monad m] [LawfulMonad m]
    (impl : QueryImpl hashSpec m) (sk : SecretKey) (M : Bytes) (c : UInt32) :
    randomizerCandidate (Hashes.ofImpl impl) sk M c =
      ((impl (randAt sk M c) : m (Vector UInt8 64)) >>= fun y =>
        (impl (iPt sk (first20 y) M) : m (Vector UInt8 64)) >>= fun x =>
          (impl (dPt sk (first20 y) x) : m (Vector UInt8 64)) >>= fun d =>
            pure (if acceptsPosition sk.mode (positionJ d) then some (first20 y, d)
              else none)) := by
  unfold randomizerCandidate messageDigest
  simp only [bind_assoc]
  exact bind_map_left (x := (impl (randAt sk M c) : m (Vector UInt8 64))) first20 _

/-! ## Typed reads, queries and records

The answer type of the three message-dependent points is 64 bytes by computation. The definitions
below fix this type. -/

section Typed

/-- The cached answers at the three message-dependent points, as 64-byte strings. -/
def getY (sk : SecretKey) (s : OwnedCache Owner hashSpec) (M : Bytes) (c : UInt32) :
    Option (Vector UInt8 64) := s.cache (randAt sk M c)

@[inherit_doc getY]
def getI (sk : SecretKey) (s : OwnedCache Owner hashSpec) (R : Node) (M : Bytes) :
    Option (Vector UInt8 64) := s.cache (iPt sk R M)

@[inherit_doc getY]
def getD (sk : SecretKey) (s : OwnedCache Owner hashSpec) (R : Node) (x : Vector UInt8 64) :
    Option (Vector UInt8 64) := s.cache (dPt sk R x)

/-- The states after the signing oracle sampled an answer at one of the three points. -/
def addY (sk : SecretKey) (s : OwnedCache Owner hashSpec) (M : Bytes) (c : UInt32)
    (y : Vector UInt8 64) : OwnedCache Owner hashSpec := s.record .sign (randAt sk M c) y

@[inherit_doc addY]
def addI (sk : SecretKey) (s : OwnedCache Owner hashSpec) (R : Node) (M : Bytes)
    (x : Vector UInt8 64) : OwnedCache Owner hashSpec := s.record .sign (iPt sk R M) x

@[inherit_doc addY]
def addD (sk : SecretKey) (s : OwnedCache Owner hashSpec) (R : Node) (x d : Vector UInt8 64) :
    OwnedCache Owner hashSpec := s.record .sign (dPt sk R x) d

/-- The queries of the signing oracle at the three points. -/
def askY (sk : SecretKey) (M : Bytes) (c : UInt32) :
    StateT (OwnedCache Owner hashSpec) ProbComp (Vector UInt8 64) :=
  ownerImpl .sign (randAt sk M c)

@[inherit_doc askY]
def askI (sk : SecretKey) (R : Node) (M : Bytes) :
    StateT (OwnedCache Owner hashSpec) ProbComp (Vector UInt8 64) := ownerImpl .sign (iPt sk R M)

@[inherit_doc askY]
def askD (sk : SecretKey) (R : Node) (x : Vector UInt8 64) :
    StateT (OwnedCache Owner hashSpec) ProbComp (Vector UInt8 64) := ownerImpl .sign (dPt sk R x)

/-- A uniform 64-byte string. -/
abbrev unif64 : ProbComp (Vector UInt8 64) := $ᵗ Vector UInt8 64

variable {s : OwnedCache Owner hashSpec} {c c' : UInt32} {R R' : Node} {x x' y d : Vector UInt8 64}

theorem record_cache_of_ne (s : OwnedCache Owner hashSpec) (o : Owner) (x : Point) (u : x.Out)
    {p : Point} (h : p ≠ x) : (s.record o x u).cache p = s.cache p :=
  QueryCache.cacheQuery_of_ne _ _ h

theorem askY_run_none (h : getY sk s M c = none) :
    (askY sk M c).run s = (fun y => (y, addY sk s M c y)) <$> unif64 :=
  ownedRomImpl_run_of_none (t := randAt sk M c) Owner.sign h

theorem askI_run_none (h : getI sk s R M = none) :
    (askI sk R M).run s = (fun x => (x, addI sk s R M x)) <$> unif64 :=
  ownedRomImpl_run_of_none (t := iPt sk R M) Owner.sign h

theorem askI_run_some (h : getI sk s R M = some x) : (askI sk R M).run s = pure (x, s) :=
  ownedRomImpl_run_of_some (t := iPt sk R M) Owner.sign h

theorem askD_run_none (h : getD sk s R x = none) :
    (askD sk R x).run s = (fun d => (d, addD sk s R x d)) <$> unif64 :=
  ownedRomImpl_run_of_none (t := dPt sk R x) Owner.sign h

theorem askD_run_some (h : getD sk s R x = some d) : (askD sk R x).run s = pure (d, s) :=
  ownedRomImpl_run_of_some (t := dPt sk R x) Owner.sign h

theorem sound_addY (hs : Sound s) (h : getY sk s M c = none) : Sound (addY sk s M c y) :=
  sound_record (x := randAt sk M c) hs h y

theorem sound_addI (hs : Sound s) (h : getI sk s R M = none) : Sound (addI sk s R M x) :=
  sound_record (x := iPt sk R M) hs h x

theorem sound_addD (hs : Sound s) (h : getD sk s R x = none) : Sound (addD sk s R x d) :=
  sound_record (x := dPt sk R x) hs h d

theorem getY_addY (h : c' ≠ c) : getY sk (addY sk s M c y) M c' = getY sk s M c' :=
  record_cache_of_ne s .sign (randAt sk M c) _ fun he => h (randAt_inj he).2

theorem getI_addY : getI sk (addY sk s M c y) R M = getI sk s R M :=
  record_cache_of_ne s .sign (randAt sk M c) _ (randAt_ne_iPt M M c R).symm

theorem getD_addY : getD sk (addY sk s M c y) R x = getD sk s R x :=
  record_cache_of_ne s .sign (randAt sk M c) _ (randAt_ne_dPt M c R x).symm

theorem getY_addI : getY sk (addI sk s R M x) M c = getY sk s M c :=
  record_cache_of_ne s .sign (iPt sk R M) _ (randAt_ne_iPt M M c R)

theorem getI_addI_self : getI sk (addI sk s R M x) R M = some x :=
  QueryCache.cacheQuery_self _ (iPt sk R M) _

theorem getI_addI (h : R' ≠ R) : getI sk (addI sk s R M x) R' M = getI sk s R' M :=
  record_cache_of_ne s .sign (iPt sk R M) _ fun he => h (iPt_inj he).1

theorem getD_addI : getD sk (addI sk s R M x) R' x' = getD sk s R' x' :=
  record_cache_of_ne s .sign (iPt sk R M) _ (iPt_ne_dPt M R R' x').symm

theorem getY_addD : getY sk (addD sk s R x d) M c = getY sk s M c :=
  record_cache_of_ne s .sign (dPt sk R x) _ (randAt_ne_dPt M c R x)

theorem getI_addD : getI sk (addD sk s R x d) R' M = getI sk s R' M :=
  record_cache_of_ne s .sign (dPt sk R x) _ (iPt_ne_dPt M R' R x)

theorem getD_addD_self : getD sk (addD sk s R x d) R x = some d :=
  QueryCache.cacheQuery_self _ (dPt sk R x) _

theorem getD_addD (h : R' ≠ R) : getD sk (addD sk s R x d) R' x' = getD sk s R' x' :=
  record_cache_of_ne s .sign (dPt sk R x) _ fun he => h (dPt_inj he).1

/-- A fresh first-stage digest whose digest point is already cached makes the state dirty. -/
theorem dirty_addI (hs : Sound s) (hd : getD sk s R x = some d) :
    Dirty sk (addI sk s R M x) := by
  obtain ⟨o, ho⟩ := hs.covered (dPt sk R x) (Option.isSome_iff_exists.mpr ⟨d, hd⟩)
  refine .inr (.inl ⟨[], (.sign, iPt sk R M), s.log, rfl, _, ho, ?_, x, d, getI_addI_self,
    getD_addI.trans hd, ?_⟩)
  · simp [linkID, isRole_iPt, isRole_dPt]
  · simp [hitP, dArg, decode_dPt, asDigest, iPt, Call.point]

end Typed

/-! ## The search -/

section Search

/-- The state before the candidate `c` of a search for `M` with `fuel` candidates left. -/
structure SearchInv (sk : SecretKey) (M : Bytes) (L : Finset Node) (τ fuel : ℕ) (c : UInt32)
    (s : OwnedCache Owner hashSpec) : Prop where
  sound : Sound s
  fuel_le : fuel ≤ 2 ^ 32
  /-- The randomizer points of the remaining candidates are not cached. -/
  fresh : ∀ j < fuel, getY sk s M (c + UInt32.ofNat j) = none
  /-- The randomizers with a cached first stage for `M` number at most `τ - fuel`. -/
  known : ∃ T : Finset Node, T.card + fuel ≤ τ ∧ ∀ R, getI sk s R M ≠ none → R ∈ T
  /-- A known digest of `M` at a randomizer outside `L` is not live. -/
  dead : ∀ R ∉ L, ∀ x d, getI sk s R M = some x → getD sk s R x = some d → ¬ LiveD d

variable {L : Finset Node} {τ fuel : ℕ} {c : UInt32} {s s' : OwnedCache Owner hashSpec}

/-- The state after a rejected candidate with the randomizer `R`. -/
theorem SearchInv.next (h : SearchInv sk M L τ (fuel + 1) c s) (hs' : Sound s') (R : Node)
    (hY : ∀ c', c' ≠ c → getY sk s' M c' = getY sk s M c')
    (hI : ∀ R', R' ≠ R → getI sk s' R' M = getI sk s R' M)
    (hD : ∀ R' x, R' ≠ R → getD sk s' R' x = getD sk s R' x)
    (hR : ∀ x d, getI sk s' R M = some x → getD sk s' R x = some d → ¬ LiveD d) :
    SearchInv sk M L τ fuel (c + 1) s' := by
  have hf := h.fuel_le
  refine ⟨hs', by omega, fun j hj => ?_, ?_, fun R' hR' x d hx hd => ?_⟩
  · rw [← SpecLemmas.add_ofNat_succ, hY, h.fresh (j + 1) (by omega)]
    intro hc
    have h0 : UInt32.ofNat (j + 1) = 0 := by simpa using hc
    have h1 := congrArg UInt32.toNat h0
    rw [UInt32.toNat_ofNat'] at h1
    change (j + 1) % 2 ^ 32 = 0 at h1
    omega
  · obtain ⟨T, hT, hmem⟩ := h.known
    refine ⟨insert R T, ?_, fun R' hR' => ?_⟩
    · have := Finset.card_insert_le R T
      omega
    · by_cases he : R' = R
      · simp [he]
      · rw [hI R' he] at hR'
        exact Finset.mem_insert_of_mem (hmem R' hR')
  · by_cases he : R' = R
    · subst he
      exact hR x d hx hd
    · rw [hI R' he] at hx
      rw [hD R' x he] at hd
      exact h.dead R' hR' x d hx hd

/-- The event that a search ends in a state that is not dirty with a randomizer of `L`. -/
def EndsIn (sk : SecretKey) (L : Finset Node)
    (z : Option (UInt32 × Node × Vector UInt8 64) × OwnedCache Owner hashSpec) : Prop :=
  ¬ Dirty sk z.2 ∧ ∃ c R D, z.1 = some (c, R, D) ∧ R ∈ L

/-- The hash functions of the signing oracle. -/
abbrev signH : Hashes (StateT (OwnedCache Owner hashSpec) ProbComp) :=
  Hashes.ofImpl (ownerImpl .sign)

/-- The rest of a search after the digest `d` of the candidate `c` with the randomizer `R`. -/
def searchRest (sk : SecretKey) (M : Bytes) (fuel : ℕ) (c : UInt32) (R : Node)
    (d : Vector UInt8 64) :
    StateT (OwnedCache Owner hashSpec) ProbComp (Option (UInt32 × Node × Vector UInt8 64)) :=
  if LiveD d then pure (some (c, R, d))
  else searchFrom (randomizerCandidate signH sk M) fuel (c + 1)

theorem searchFrom_succ_sign (hmode : sk.mode = .regular) (fuel : ℕ) (c : UInt32) :
    searchFrom (randomizerCandidate signH sk M) (fuel + 1) c =
      (askY sk M c >>= fun y => askI sk (first20 y) M >>= fun x =>
        askD sk (first20 y) x >>= searchRest sk M fuel c (first20 y)) := by
  rw [searchFrom, randomizerCandidate_ofImpl]
  simp only [bind_assoc, pure_bind]
  refine bind_congr fun y => bind_congr fun x => bind_congr fun d => ?_
  unfold searchRest
  rw [hmode]
  by_cases hl : LiveD d
  · have : acceptsPosition .regular (positionJ d) = true := hl
    simp [this, hl]
  · have : acceptsPosition .regular (positionJ d) = false := by
      simpa [acceptsPosition, LiveD] using hl
    simp [this, hl]

/-- A run of the search extends the log and the cache. -/
theorem search_le {fuel : ℕ} {c : UInt32}
    {z : Option (UInt32 × Node × Vector UInt8 64) × OwnedCache Owner hashSpec}
    (hz : z ∈ support ((searchFrom (randomizerCandidate signH sk M) fuel c).run s)) :
    s.log <:+ z.2.log ∧ s.cache ≤ z.2.cache := by
  have hn : Natural fun _ _ H => searchFrom (randomizerCandidate H sk M) fuel c :=
    ⟨fun F H => by simp⟩
  rw [signH, ← simulateQ_ownedRomImpl_tagged hn] at hz
  exact le_of_mem_support_run _ hz

/-! ### The probability of one search -/

/-- A uniform digest is live with probability `2^-9`. -/
theorem prEvent_liveD :
    Pr{let d ← ($ᵗ Vector UInt8 64 : ProbComp (Vector UInt8 64))}[LiveD d] = 1 / 2 ^ 9 :=
  AcceptanceProbability.prEvent_isLive_positionJ

/-- The probability that a uniform digest is not live. -/
noncomputable def deadProb : ℝ≥0∞ :=
  Pr{let d ← ($ᵗ Vector UInt8 64 : ProbComp (Vector UInt8 64))}[¬ LiveD d]

theorem live_add_dead : 1 / 2 ^ 9 + deadProb = 1 := by
  rw [← prEvent_liveD, deadProb, prEvent_add_prEvent_not_eq_prEvent_true, prEvent_true_eq_one]

theorem deadProb_le_one : deadProb ≤ 1 := prEvent_le_one _

/-- The digest step at a digest point that is not cached. -/
theorem prEvent_digest_step_le {R : Node} (hR : R ∉ L) {x : Vector UInt8 64} {K : ℝ≥0∞}
    (hd : getD sk s R x = none)
    (hK : ∀ d, ¬ LiveD d →
      Pr{let z ← (searchFrom (randomizerCandidate signH sk M) fuel (c + 1)).run (addD sk s R x d)}[
        EndsIn sk L z] ≤ K) :
    Pr{let z ← StateT.run (askD sk R x >>= searchRest sk M fuel c R) s}[EndsIn sk L z] ≤
      deadProb * K := by
  rw [StateT.run_bind, askD_run_none hd, bind_map_left]
  refine prEvent_bind_le_mul _ _ _ (fun d => ¬ LiveD d) (fun d hl => ?_) fun d hl => ?_
  · unfold searchRest
    rw [ite_eq_right hl]
    exact hK d hl
  · unfold searchRest
    rw [ite_eq_left (not_not.mp hl), StateT.run_pure]
    refine prEvent_eq_zero_of_forall_mem_support _ _ fun z hz => ?_
    rw [support_pure, Set.mem_singleton_iff] at hz
    subst hz
    rintro ⟨-, c', R', D', h, hL⟩
    obtain ⟨-, h⟩ := Prod.mk.inj (Option.some.inj h)
    exact hR ((Prod.mk.inj h).1 ▸ hL)

/-- **One candidate outside `L`.** After the randomizer point of the candidate `c` returned `y`,
with the randomizer `R` outside `L`: the search ends in `L` with probability at most `K`, and at
most `deadProb * K` if the first stage of the candidate is not cached. -/
theorem prEvent_candidate_le (h : SearchInv sk M L τ (fuel + 1) c s) {K : ℝ≥0∞}
    (ih : ∀ s', SearchInv sk M L τ fuel (c + 1) s' →
      Pr{let z ← (searchFrom (randomizerCandidate signH sk M) fuel (c + 1)).run s'}[
        EndsIn sk L z] ≤ K)
    (y : Vector UInt8 64) {R : Node} (hR : R ∉ L) :
    Pr{let z ← StateT.run (askI sk R M >>= fun x => askD sk R x >>= searchRest sk M fuel c R)
        (addY sk s M c y)}[EndsIn sk L z] ≤
      if getI sk s R M = none then deadProb * K else K := by
  have hY0 : getY sk s M c = none := by
    have := h.fresh 0 (Nat.succ_pos _)
    rwa [show c + UInt32.ofNat 0 = c from UInt32.add_zero c] at this
  have hs₁ : Sound (addY sk s M c y) := sound_addY h.sound hY0
  rw [StateT.run_bind]
  cases hx : getI sk s R M with
  | some x =>
    have hx₁ : getI sk (addY sk s M c y) R M = some x := getI_addY.trans hx
    rw [askI_run_some hx₁, pure_bind]
    simp only [reduceCtorEq, ↓reduceIte]
    cases hd : getD sk (addY sk s M c y) R x with
    | some d =>
      have hdead : ¬ LiveD d := h.dead R hR x d hx (getD_addY.symm.trans hd)
      rw [StateT.run_bind, askD_run_some hd, pure_bind]
      unfold searchRest
      rw [ite_eq_right (show ¬ LiveD d from hdead)]
      refine ih _ (h.next hs₁ R (fun _ hc => getY_addY hc) (fun _ _ => getI_addY)
        (fun _ _ _ => getD_addY) fun x' d' hx' hd' => ?_)
      obtain rfl : x = x' := Option.some.inj (hx₁.symm.trans hx')
      obtain rfl : d = d' := Option.some.inj (hd.symm.trans hd')
      exact hdead
    | none =>
      refine (prEvent_digest_step_le hR hd fun d hl => ih _ (h.next (sound_addD hs₁ hd) R
        (fun _ hc => getY_addD.trans (getY_addY hc)) (fun _ _ => getI_addD.trans getI_addY)
        (fun _ _ hne => (getD_addD hne).trans getD_addY) fun x' d' hx' hd' => ?_)).trans
        (mul_le_of_le_one_left' deadProb_le_one)
      obtain rfl : x = x' := Option.some.inj (hx₁.symm.trans (getI_addD.symm.trans hx'))
      obtain rfl : d = d' := Option.some.inj (getD_addD_self.symm.trans hd')
      exact hl
  | none =>
    have hx₁ : getI sk (addY sk s M c y) R M = none := getI_addY.trans hx
    rw [askI_run_none hx₁, bind_map_left]
    simp only [↓reduceIte]
    refine prEvent_bind_le_of_forall_le _ _ _ fun x => ?_
    have hs₂ : Sound (addI sk (addY sk s M c y) R M x) := sound_addI hs₁ hx₁
    cases hd : getD sk (addI sk (addY sk s M c y) R M x) R x with
    | some d =>
      -- the state is dirty
      have hdirty : Dirty sk (addI sk (addY sk s M c y) R M x) :=
        dirty_addI hs₁ (getD_addI.symm.trans hd)
      rw [StateT.run_bind, askD_run_some hd, pure_bind]
      refine (prEvent_eq_zero_of_forall_mem_support _ _ fun z hz => ?_).le.trans zero_le
      refine fun hE => hE.1 ?_
      unfold searchRest at hz
      split at hz
      · rw [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
        subst hz
        exact hdirty
      · obtain ⟨h1, h2⟩ := search_le hz
        exact hdirty.mono h1 h2
    | none =>
      refine prEvent_digest_step_le hR hd fun d hl => ih _ (h.next (sound_addD hs₂ hd) R
        (fun _ hc => getY_addD.trans (getY_addI.trans (getY_addY hc)))
        (fun _ hne => getI_addD.trans ((getI_addI hne).trans getI_addY))
        (fun _ _ hne => (getD_addD hne).trans (getD_addI.trans getD_addY))
        fun x' d' hx' hd' => ?_)
      obtain rfl : x = x' := Option.some.inj (getI_addI_self.symm.trans (getI_addD.symm.trans hx'))
      obtain rfl : d = d' := Option.some.inj (getD_addD_self.symm.trans hd')
      exact hl

/-- The first 20 bytes of a uniform 64-byte answer are in a finite set with probability at most
its size times `2^-160`. -/
theorem prEvent_first20_mem_le (T : Finset Node) :
    Pr{let y ← ($ᵗ Vector UInt8 64 : ProbComp (Vector UInt8 64))}[first20 y ∈ T] ≤
      T.card / 2 ^ 160 := by
  refine (prEvent_mono _ _ (fun y => ∃ R ∈ T.toList, first20 y = R) fun y hy =>
    ⟨_, Finset.mem_toList.mpr hy, rfl⟩).trans ((prEvent_exists_mem_list_le _ T.toList _
      fun R _ => prEvent_first20_le R).trans ?_)
  rw [Finset.length_toList, mul_one_div]

/-- **The randomizer search of a regular key against prepared randomizers** (PROB1 in the
random-oracle model). From a state before the candidate `c`, the search ends in a state that is
not dirty with a randomizer of `L` with probability at most `K`, for every finite `K` with
`#L / 2^160 ≤ 2^-9 * K * (1 - τ / 2^160)`. The number of candidates left enters only through
`τ`, which bounds the known randomizers and the candidates left together (`SearchInv.known`).
The subtraction is truncated: for `τ ≥ 2^160` the hypothesis forces `L` to be empty. The caller
has `τ = q + 2^32 < 2^160`. -/
theorem prEvent_search_le (hmode : sk.mode = .regular) {K : ℝ≥0∞} (hKtop : K ≠ ⊤)
    (hK : (L.card : ℝ≥0∞) / 2 ^ 160 ≤ 1 / 2 ^ 9 * K * (1 - τ / 2 ^ 160))
    (h : SearchInv sk M L τ fuel c s) :
    Pr{let z ← (searchFrom (randomizerCandidate signH sk M) fuel c).run s}[EndsIn sk L z] ≤ K := by
  classical
  induction fuel generalizing c s with
  | zero =>
    rw [searchFrom, StateT.run_pure]
    refine (prEvent_eq_zero_of_forall_mem_support _ _ fun z hz => ?_).le.trans zero_le
    rw [support_pure, Set.mem_singleton_iff] at hz
    subst hz
    rintro ⟨-, c', R', D', h, -⟩
    cases h
  | succ fuel ih =>
    have hY0 : getY sk s M c = none := by
      have := h.fresh 0 (Nat.succ_pos _)
      rwa [show c + UInt32.ofNat 0 = c from UInt32.add_zero c] at this
    obtain ⟨T, hT, hmem⟩ := h.known
    rw [searchFrom_succ_sign hmode, StateT.run_bind, askY_run_none hY0, bind_map_left]
    set U : ProbComp (Vector UInt8 64) := unif64 with hU
    set F : Vector UInt8 64 → ProbComp _ := fun y => StateT.run (askI sk (first20 y) M >>= fun x =>
      askD sk (first20 y) x >>= searchRest sk M fuel c (first20 y)) (addY sk s M c y) with hF
    change Pr{let z ← U >>= F}[EndsIn sk L z] ≤ K
    -- the bound of one outcome
    have hout : ∀ y, Pr{let z ← F y}[EndsIn sk L z] +
        1 / 2 ^ 9 * K * (if first20 y ∈ T then 0 else 1) ≤
          (if first20 y ∈ L then 1 else 0) + K := fun y => by
      have hpl : 1 / 2 ^ 9 * K * (if first20 y ∈ T then (0 : ℝ≥0∞) else 1) ≤ 1 / 2 ^ 9 * K := by
        split <;> simp
      by_cases hL : first20 y ∈ L
      · simp only [hL, ↓reduceIte]
        refine add_le_add (prEvent_le_one _) (hpl.trans (mul_le_of_le_one_left' ?_))
        exact le_self_add.trans live_add_dead.le
      · have hc := prEvent_candidate_le h (fun s' hs' => ih hs') y hL
        simp only [hL, ↓reduceIte, zero_add]
        by_cases hTy : first20 y ∈ T
        · simp only [hTy, ↓reduceIte, mul_zero, add_zero]
          refine hc.trans ?_
          split
          · exact mul_le_of_le_one_left' deadProb_le_one
          · exact le_rfl
        · have hn : getI sk s (first20 y) M = none := by
            by_contra hne
            exact hTy (hmem _ hne)
          rw [ite_eq_left hn] at hc
          simp only [hTy, ↓reduceIte, mul_one]
          refine (add_le_add hc le_rfl).trans (le_of_eq ?_)
          rw [← add_mul, add_comm, live_add_dead, one_mul]
    -- the average over the outcomes
    have hind : ∀ (P : Vector UInt8 64 → Prop) [DecidablePred P], ∑' y, Pr{let u ← U}[u = y] *
        (if P y then 1 else 0) = Pr{let y ← U}[P y] := fun P _ => by
      rw [prEvent_eq_tsum_ite]
      exact tsum_congr fun y => by split <;> simp
    have havg : Pr{let z ← U >>= F}[EndsIn sk L z] +
        1 / 2 ^ 9 * K * Pr{let y ← U}[¬ first20 y ∈ T] ≤ Pr{let y ← U}[first20 y ∈ L] + K := by
      have h1 : ∑' y, Pr{let u ← U}[u = y] * (Pr{let z ← F y}[EndsIn sk L z] +
          1 / 2 ^ 9 * K * (if first20 y ∈ T then 0 else 1)) ≤
          ∑' y, Pr{let u ← U}[u = y] * ((if first20 y ∈ L then 1 else 0) + K) :=
        tsum_le_tsum fun y => mul_le_mul_right (hout y) _
      simp only [mul_add] at h1
      rw [tsum_add, tsum_add, hind fun y => first20 y ∈ L, ENNReal.tsum_mul_right,
        tsum_prEvent_eq_one, one_mul, ← prEvent_bind_eq_tsum] at h1
      refine le_trans (le_of_eq ?_) h1
      refine congrArg (Pr{let z ← U >>= F}[EndsIn sk L z] + ·) ?_
      rw [← hind fun y => ¬ first20 y ∈ T, ← ENNReal.tsum_mul_left]
      refine tsum_congr fun y => ?_
      by_cases hTy : first20 y ∈ T <;> simp [hTy, mul_comm]
    have hnot : 1 - (τ : ℝ≥0∞) / 2 ^ 160 ≤ Pr{let y ← U}[¬ first20 y ∈ T] := by
      rw [tsub_le_iff_right]
      calc (1 : ℝ≥0∞) = Pr{let y ← U}[first20 y ∈ T] + Pr{let y ← U}[¬ first20 y ∈ T] := by
            rw [prEvent_add_prEvent_not_eq_prEvent_true, prEvent_true_eq_one]
        _ ≤ (τ : ℝ≥0∞) / 2 ^ 160 + Pr{let y ← U}[¬ first20 y ∈ T] :=
            add_le_add ((prEvent_first20_mem_le T).trans
              (ENNReal.div_le_div_right (Nat.cast_le.mpr (by omega)) _)) le_rfl
        _ = _ := add_comm _ _
    have hfin : 1 / 2 ^ 9 * K * Pr{let y ← U}[¬ first20 y ∈ T] ≠ ⊤ :=
      ENNReal.mul_ne_top (ENNReal.mul_ne_top (by finiteness) hKtop)
        (ne_top_of_le_ne_top one_ne_top (prEvent_le_one _))
    refine ENNReal.le_of_add_le_add_right hfin (havg.trans ?_)
    rw [add_comm K]
    exact add_le_add ((prEvent_first20_mem_le L).trans (hK.trans (mul_le_mul_right hnot _))) le_rfl

end Search

end Coverage

end BonsaiProof.ROM
