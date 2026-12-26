import BonsaiProof.Compression.LiteDigestTrace

/-!
# The first honest owner of a Lite digest

A candidate submitted on a fresh message can have an honest first owner
only if two different framed messages gave the same inner message hash
under the same randomizer and public key. Track even the rejected signing
trials, since a candidate for a regular key need not be in its live slice.
-/

open OracleSpec OracleComp

namespace BonsaiProof.Compression.Lite.DigestTrace

open BonsaiSpec.Scheme BonsaiSpec.Lite BonsaiSpec.Security.Compression
  BonsaiSpec.Security.Lite SchemeGame SchemeGame.FixedTrace ProfileTables
  BonsaiSpec.Concrete.Blake2 ROM OutsideDigest

variable (g : Table) {s : Cache} {x : CQ} {α : Type}

theorem existing {a : OracleComp Spec α}
    (ha : AllQueriesSatisfy a (fun t => t ≠ .inr (true, x)))
    {z : α × Cache} (hz : z ∈ support (FixedTrace.run g a s))
    (hl : (true, x) ∈ z.2.log) : (true, x) ∈ s.log := by
  induction a using OracleComp.inductionOn generalizing s with
  | pure v =>
    simp [FixedTrace.run] at hz
    rw [hz] at hl
    exact hl
  | query_bind t f ih =>
    rw [allQueriesSatisfy_query_bind_iff] at ha
    obtain ⟨y, hy, hz⟩ := (FixedTrace.bind g).mp hz
    have h := ih _ (ha.2 y.1) hz
    rcases t with n | ⟨o, u⟩
    · rw [FixedTrace.run, simulateQ_spec_query] at hy
      change y ∈ support (simulateQ (tableImpl g) ((fun r => (r, s)) <$>
        (liftM (gameSpec.query (.inl n)) : OracleComp gameSpec _))) at hy
      rw [simulateQ_map, support_map] at hy
      obtain ⟨_, -, rfl⟩ := hy
      exact h
    · rw [FixedTrace.query, support_pure, Set.mem_singleton_iff] at hy
      subst y
      change (true,x) ∈ (advance g s o u).log at h
      unfold advance at h
      split at h
      · exact h
      · exact (List.mem_cons.mp h).resolve_left fun e => ha.1 (congrArg Sum.inr e.symm)

theorem prior_safe {a : OracleComp gameSpec α} (ha : Safe 100 a)
    {z : α × Cache} (hz : z ∈ support (atOwner g true a s))
    (hx : finalD x = true) (hl : (true, x) ∈ z.2.log) : (true, x) ∈ s.log := by
  refine existing g ?_ hz hl
  refine ha.simulateQ fun t ht => ?_
  rcases t with n | u
  · exact (allQueriesSatisfy_query_iff _ _).2 (by simp)
  · apply (allQueriesSatisfy_query_iff _ _).2
    intro e
    cases e
    have he := ht _ rfl
    cases x <;> exact Bool.false_ne_true (he.symm.trans hx)

variable (k : profile.Key) (msg : Bytes) {last : Cache}

theorem trial_origin (hm : msg.size < 2 ^ 64) (c : UInt32)
    {z : Option (profile.Value × Digest512) × Cache}
    (hz : z ∈ support (atOwner g true (profile.randomizer hashes k msg c) s))
    (hs : Good g s) (hle : z.2.cache ≤ last.cache)
    (hx : finalD x = true) (hl : (true,x) ∈ z.2.log) :
    (true, x) ∈ s.log ∨ ∃ R, x = point g k R msg ∧ Stored g k R msg last := by
  rw [Profile.randomizer, seq] at hz
  obtain ⟨⟨R, t⟩, ht, hz⟩ := hz
  dsimp only at hz
  erw [digest_compression, bind_assoc, seq] at hz
  obtain ⟨⟨I, u⟩, hu, hz⟩ := hz
  dsimp only at hz
  rw [bind_map_left, seq] at hz
  obtain ⟨⟨v, a⟩, ha, hz⟩ := hz
  simp only [atOwner, tagged, FixedTrace.run, simulateQ_pure, StateT.run_pure,
    support_pure, Set.mem_singleton_iff] at hz
  subst z
  have ht' := (preserves g hs ht).1
  obtain ⟨hi, hst⟩ := inner_stored g k R msg ht' hu
  change I = _ at hi
  subst I
  by_cases he : x = point g k R msg
  · exact .inr ⟨R, he, Stored.mono g k hst ((extends_cache g (preserves g ht' hu).1 ha).trans hle)⟩
  left
  refine prior_safe g ?_ ht hx (prior_safe g ?_ hu hx ?_)
  · unfold Profile.long
    refine allQueriesSatisfy_bind ?_ fun _ => allQueriesSatisfy_pure _ _
    exact hashWith_outside_digest (by decide) (by decide) _ _ _
      (by simp [profile, Profile.lite]; omega) (by simp [profile, Profile.lite])
  · exact hashWith_outside_digest (by decide) (by decide) _ _ _
      (by simp [Profile.Key.public, profile, Profile.lite]; omega) (fun _ _ => ivI_ne_ivD)
  · change (v, a) ∈ support (FixedTrace.run g
      (liftM (Spec.query (.inr (true, point g k R msg)))) u) at ha
    exact existing g ((allQueriesSatisfy_query_iff _ _).2 (by simp [Ne.symm he])) ha hl

theorem search_origin (hm : msg.size < 2 ^ 64) (n : ℕ) (c : UInt32)
    {z : Option (UInt32 × profile.Value × Digest512) × Cache}
    (hz : z ∈ support (atOwner g true (searchFrom (profile.randomizer hashes k msg) n c) s))
    (hs : Good g s) (hle : z.2.cache ≤ last.cache)
    (hx : finalD x = true) (hl : (true,x) ∈ z.2.log) :
    (true, x) ∈ s.log ∨ ∃ R, x = point g k R msg ∧ Stored g k R msg last := by
  induction n generalizing c s with
  | zero => exact .inl (prior_safe g (safe_pure _ _) hz hx hl)
  | succ n ih =>
    rw [searchFrom, seq] at hz
    obtain ⟨⟨v, u⟩, hu, hz⟩ := hz
    have hg := (preserves g hs hu).1
    have hu' := (extends_cache g hg hz).trans hle
    cases v with
    | none =>
      rcases ih _ hz hg with hp | hp
      · exact trial_origin g k msg hm _ hu hs hu' hx hp
      · exact .inr hp
    | some a =>
      exact trial_origin g k msg hm _ hu hs hu' hx (prior_safe g (safe_pure _ _) hz hx hl)

theorem sign_origin (ctx M : Bytes) (hm : ∀ msg, messageWithContext ctx M = some msg → msg.size < 2 ^ 64)
    {z : Except SignError Bytes × Cache}
    (hz : z ∈ support (atOwner g true (profile.sign hashes k ctx M) s))
    (hs : Good g s) (hle : z.2.cache ≤ last.cache)
    (hx : finalD x = true) (hl : (true,x) ∈ z.2.log) :
    (true, x) ∈ s.log ∨ ∃ msg R, messageWithContext ctx M = some msg ∧ x = point g k R msg ∧ Stored g k R msg last := by
  unfold Profile.sign at hz
  split at hz
  · rename_i m e
    rw [seq] at hz
    obtain ⟨⟨v, u⟩, hu, hz⟩ := hz
    have hp : (true, x) ∈ u.log := by
      refine prior_safe g ?_ hz hx hl
      cases v with
      | none => exact safe_pure _ _
      | some a => exact signAt profile 100 OutsideDigest.lite _ _ _
    exact (search_origin g k m (hm _ e) _ _ hu hs
      ((extends_cache g (preserves g hs hu).1 hz).trans hle) hx hp).imp_right fun ⟨R, h⟩ => ⟨m, R, e, h⟩
  · exact .inl (prior_safe g (safe_pure _ _) hz hx hl)

def Origin (last : Cache) (log : SignLog) (p : CQ) :=
  ∃ ctx M msg R, log.wasQueried (ctx, M) = true ∧ messageWithContext ctx M = some msg ∧
    p = point g k R msg ∧ Stored g k R msg last

theorem adaptive_origin (a : OracleComp Adv α)
    (hb : IsQueryBoundP a (isLongSignQuery · = true) 0)
    {z : (α × SignLog) × Cache}
    (hz : z ∈ support (FixedTrace.run g (simulateQ (record scheme k) a).run s))
    (hs : Good g s) (hle : z.2.cache ≤ last.cache)
    (hx : finalD x = true) (hl : (true,x) ∈ z.2.log) :
    (true,x) ∈ s.log ∨ Origin g k last z.1.2 x := by
  induction a using OracleComp.inductionOn generalizing s z with
  | pure a =>
    simp [FixedTrace.run] at hz
    rw [hz] at hl
    exact .inl hl
  | query_bind t f ih =>
    rw [isQueryBoundP_query_bind_iff] at hb
    rw [simulateQ_bind, simulateQ_spec_query, WriterT.run_bind', FixedTrace.bind] at hz
    obtain ⟨⟨⟨r, log⟩, u⟩, hu, hz⟩ := hz
    simp only [FixedTrace.run, simulateQ_map, StateT.run_map, support_map, Set.mem_image] at hz
    obtain ⟨y, hy, rfl⟩ := hz
    rcases ih r (by simpa using hb.2 r) (z := y) hy (preserves g hs hu).1 hle hl with hp | ⟨c, m, w, R, hq, hw, he⟩
    · have hle' := (extends_cache g (preserves g hs hu).1 hy).trans hle
      rcases t with (n | v) | ⟨ctx, M⟩
      · exact .inl (existing g (by simp [record, tagImpl]) hu hp)
      · exact .inl (existing g (by simp [record, tagImpl]) hu hp)
      · have hm : ∀ m, messageWithContext ctx M = some m → m.size < 2 ^ 64 := by
          intro m e
          have h := hb.1.resolve_right (by decide)
          simp [isLongSignQuery, e, signLengthBound] at h
          exact Nat.lt_of_not_ge (of_decide_eq_false h)
        simp [record, FixedTrace.run] at hu
        obtain ⟨hv, rfl⟩ := hu
        rcases sign_origin g k ctx M hm (z := (r, u)) hv hs hle' hx hp with ha | ⟨w, R, hw, he⟩
        · exact .inl ha
        · exact .inr ⟨ctx, M, w, R, by simp [Prod.map], hw, he⟩
    · exact .inr ⟨c, m, w, R, by simp [Prod.map, hq], hw, he⟩

variable {A : Adversary} {q n : ℕ} {mode : Mode}

theorem origin (ha : scheme.QueryBound A q n) {z : Transcript scheme × Cache}
    (hz : z ∈ support (transcriptAt scheme g mode A))
    (hx : finalD x = true) (hl : (true,x) ∈ z.2.log) :
    Origin g z.1.key z.2 z.1.signed x := by
  obtain ⟨⟨sk, t⟩, ht, hz⟩ := (FixedTrace.bind g (a := tagged true (scheme.keyGen mode))
    (f := play scheme A) (s := OwnedCache.empty)).mp hz
  let key : profile.Key := sk
  change z ∈ support (FixedTrace.run g (play scheme A key) t) at hz
  rw [play_eq, FixedTrace.bind] at hz
  obtain ⟨⟨⟨⟨ctx, M, sig⟩, log⟩, u⟩, hu, hz⟩ := hz
  simp only at hz
  rw [FixedTrace.bind] at hz
  obtain ⟨⟨b, v⟩, hv, hz⟩ := hz
  simp only [FixedTrace.run, simulateQ_pure, StateT.run_pure, support_pure,
    Set.mem_singleton_iff] at hz
  subst z
  have hp : (true,x) ∈ u.log := by
    refine existing g ?_ hv hl
    have h (a : OracleComp gameSpec Bool) : AllQueriesSatisfy a (fun _ => True) := by
      induction a using OracleComp.inductionOn with
      | pure => exact allQueriesSatisfy_pure _ _
      | query_bind t f ih => exact (allQueriesSatisfy_query_bind_iff _ _ _).mpr ⟨trivial, ih⟩
    refine (h _).simulateQ ?_
    rintro (i | y) _ <;> exact (allQueriesSatisfy_query_iff _ _).2 (by simp)
  have hg := (preserves g (empty g) ht).1
  refine (adaptive_origin g key _ (ha.signLength _) hu hg
    (extends_cache g (preserves g hg hu).1 hv) hx hp).resolve_left ?_
  intro h
  have hn := prior_safe g (OutsideDigest.keyGen profile 100 OutsideDigest.lite (by decide)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) mode) ht hx h
  exact List.not_mem_nil hn

theorem point_inj {R T : profile.Value} {m w : Bytes}
    (h : point g k R m = point g k T w) :
    R = T ∧ inner g k R m = inner g k T w := by
  have he := congrArg Input.m (Query.blake2b.inj h)
  simp only [outer] at he
  have e := eq_of_block_eq (by simp) (by simp) (by simp [profile, Profile.lite]; decide) he
  obtain ⟨ha, hi⟩ := Array.append_inj e (by simp)
  exact ⟨Vector.toArray_inj.mp (Array.append_inj ha (by simp)).1, Vector.toArray_inj.mp hi⟩

/-- The honest-first case is included in the same 512-bit exceptions
as in the standard proof, with both hashes read from the real cache. -/
theorem prior_collision (ha : scheme.QueryBound A q n) {z : Transcript scheme × Cache}
    (hz : z ∈ support (transcriptAt scheme g mode A)) (hp : Prior g z.1 z.2) :
    Bad512 z.2 := by
  obtain ⟨msg, hm, hf, hst, hl⟩ := hp
  obtain ⟨ctx, M, m, T, hq, he, eq, hst'⟩ := origin g ha hz (outer_class _ _ _) hl
  obtain ⟨rfl, hi⟩ := point_inj g z.1.key eq
  by_contra hb
  have hc : TableInj (bTab z.2.cache) := Classical.byContradiction fun h => hb (.inl h)
  have hiv : ∀ y, bTab z.2.cache y ≠ some ivI := fun y hy => hb (.inr (.inl ⟨y, hy⟩))
  unfold Stored at hst hst'
  erw [hi] at hst
  have h := hashWith_inj hc _ hiv hst hst'
  obtain rfl : msg = m := (Array.append_right_inj _).mp h
  obtain ⟨rfl, rfl⟩ := Scheme.SpecLemmas.messageWithContext_inj he hm
  exact Bool.false_ne_true (hf.symm.trans hq)

end BonsaiProof.Compression.Lite.DigestTrace
