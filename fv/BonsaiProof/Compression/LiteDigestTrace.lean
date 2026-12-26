import BonsaiProof.Compression.FixedTrace
import BonsaiProof.Compression.LiteSplit

/-!
# Origins of Lite digest points

At a fixed table, recover the exact input of the outer compression,
including the inner message hash. Retain the first owner even when a
later call at this input would carry the opposite tag.
-/

open OracleSpec OracleComp

namespace BonsaiProof.Compression.Lite.DigestTrace

open BonsaiSpec.Scheme BonsaiSpec.Lite BonsaiSpec.Security.Compression
  BonsaiSpec.Security.Lite SchemeGame SchemeGame.FixedTrace Scheme.ProfileExtraction
  ProfileTables BonsaiSpec.Concrete.Blake2 ROM

variable (g : Table) (k : profile.Key) {s : Cache} {o : Bool}

def inner (R : profile.Value) (msg : Bytes) :=
  ((atHash g).b #[] messagePersonalization.toArray (R.toArray ++ k.public ++ msg)).run

def point (R : profile.Value) (msg : Bytes) : CQ :=
  .blake2b (outer R k.S (inner g k R msg))

def Stored (R : profile.Value) (msg : Bytes) (t : Cache) :=
  hashWith (bTab t.cache) 64 #[] messagePersonalization.toArray
    (R.toArray ++ k.public ++ msg) = some (inner g k R msg)

theorem Stored.mono {R : profile.Value} {msg : Bytes} {u v : Cache}
    (hs : Stored g k R msg u) (hle : u.cache ≤ v.cache) : Stored g k R msg v :=
  hashWith_mono (fun _ _ h => hle h) _ _ hs

theorem inner_stored (R : profile.Value) (msg : Bytes) (hs : Good g s)
    {z : Digest512 × Cache}
    (hz : z ∈ support (atOwner g o (hashes.b #[] messagePersonalization.toArray
        (R.toArray ++ k.public ++ msg)) s)) :
    z.1 = inner g k R msg ∧ Stored g k R msg z.2 := by
  have hi : z.1 = inner g k R msg := by
    refine value g hz _ ?_
    exact congrArg (fun H : Profile.Hash ProbComp =>
      H.b #[] messagePersonalization.toArray (R.toArray ++ k.public ++ msg)) (map_at g)
  refine ⟨hi, ?_⟩
  unfold Stored
  rw [← look_hashWith, ← hi]
  exact replay g (noUnif_hashWith _ _ _ _) hs hz

def Found (R : profile.Value) (msg : Bytes) (D : Digest512) (t : Cache) :=
  Seen g t (point g k R msg) ∧ answerTag (point g k R msg) (g (point g k R msg)) = tag D

theorem digest_seen (R : profile.Value) (msg : Bytes) (hs : Good g s)
    {z : Digest512 × Cache}
    (hz : z ∈ support (atOwner g o (profile.digest hashes R k.S k.public msg) s)) :
    Found g k R msg z.1 z.2 ∧ Stored g k R msg z.2 := by
  erw [digest_compression, seq] at hz
  obtain ⟨⟨I, t⟩, ht, hz⟩ := hz
  obtain ⟨hi, hst⟩ := inner_stored g k R msg hs ht
  change I = _ at hi
  subst I
  have ht' := (preserves g hs ht).1
  refine ⟨?_, Stored.mono g k hst (extends_cache g ht' hz)⟩
  rw [atOwner, tagged, simulateQ_map, FixedTrace.run, simulateQ_map, StateT.run_map,
    simulateQ_map, support_map] at hz
  obtain ⟨y, hy, rfl⟩ := hz
  change y ∈ support (FixedTrace.run g (liftM (Spec.query (.inr (o, point g k R msg)))) t) at hy
  erw [query, support_pure, Set.mem_singleton_iff] at hy
  subst y
  exact ⟨(step g ht' o _).2.1, rfl⟩

theorem randomizer_at (msg : Bytes) (c : UInt32) :
    simulateQ (tableImpl g) (profile.randomizer hashes k msg c) =
      pure (profile.randomizer (atHash g) k msg c).run := by
  rw [← _root_.simulateQ'_apply, Scheme.ProfileNatural.randomizer, map_at,
    ← Scheme.ProfileNatural.randomizer]
  rfl

theorem trial_seen (msg : Bytes) (c : UInt32) (hs : Good g s)
    {R : profile.Value} {D : Digest512} {t : Cache}
    (hz : (some (R, D), t) ∈ support (atOwner g true (profile.randomizer hashes k msg c) s)) :
    Found g k R msg D t := by
  rw [Profile.randomizer, seq] at hz
  obtain ⟨⟨u, a⟩, ha, hz⟩ := hz
  rw [seq] at hz
  obtain ⟨⟨v, b⟩, hb, hz⟩ := hz
  have hd := digest_seen g k u msg (preserves g hs ha).1 hb
  simp only [atOwner, tagged, simulateQ_pure, FixedTrace.run, StateT.run_pure, support_pure,
    Set.mem_singleton_iff, Prod.mk.injEq] at hz
  split at hz
  · obtain ⟨e, rfl⟩ := hz
    cases e
    exact hd.1
  · cases hz.1

theorem sign_seen (ctx M msg : Bytes) (hm : messageWithContext ctx M = some msg)
    {c : UInt32} {R : profile.Value} {D : Digest512}
    (hc : (smallestCounter (profile.randomizer (atHash g) k msg)).run = some (c, R, D))
    (hs : Good g s) {z : Except SignError Bytes × Cache}
    (hz : z ∈ support (atOwner g true (profile.sign hashes k ctx M) s)) :
    Found g k R msg D z.2 := by
  unfold Profile.sign at hz
  rw [hm] at hz
  simp only at hz
  rw [seq] at hz
  obtain ⟨y, hy, hz⟩ := hz
  obtain ⟨t, u, ht, hu, hle⟩ := selected g (randomizer_at g k msg) hc hs hy
  obtain ⟨h, e⟩ := trial_seen g k msg c ht hu
  exact ⟨(preserves g (preserves g hs hy).1 hz).2 _ (hle _ h), e⟩


abbrev SignLog := QueryLog BonsaiSpec.Security.Games.signSpec

theorem adaptive {α : Type} (a : OracleComp Adv α) (hs : Good g s)
    {z : (α × SignLog) × Cache}
    (hz : z ∈ support (FixedTrace.run g (simulateQ (record scheme k) a).run s))
    {ctx M msg : Bytes} (hl : z.1.2.wasQueried (ctx, M) = true)
    (hm : messageWithContext ctx M = some msg)
    {c : UInt32} {R : profile.Value} {D : Digest512}
    (hc : (smallestCounter (profile.randomizer (atHash g) k msg)).run = some (c, R, D)) :
    Found g k R msg D z.2 := by
  induction a using OracleComp.inductionOn generalizing s z with
  | pure a =>
    simp [FixedTrace.run] at hz
    simp [hz] at hl
  | query_bind t f ih =>
    rw [simulateQ_bind, simulateQ_spec_query, WriterT.run_bind', FixedTrace.bind] at hz
    obtain ⟨⟨⟨r, log⟩, u⟩, hu, hz⟩ := hz
    simp only [FixedTrace.run, simulateQ_map, StateT.run_map, support_map, Set.mem_image] at hz
    obtain ⟨y, hy, rfl⟩ := hz
    simp only [Prod.map, QueryLog.wasQueried_append, Bool.or_eq_true] at hl
    rcases hl with hl | hl
    · have hle := (preserves g (preserves g hs hu).1 hy).2
      rcases t with (n | x) | ⟨ctx', M'⟩
      · simp [record, FixedTrace.run] at hu
        obtain ⟨_, _, _, _, rfl, _⟩ := hu
        simp at hl
      · simp [record, FixedTrace.run] at hu
        obtain ⟨_, _, _, _, rfl, _⟩ := hu
        simp at hl
      · simp [record, FixedTrace.run] at hu
        obtain ⟨hv, rfl⟩ := hu
        simp [QueryLog.wasQueried_eq_decide_mem_map_fst] at hl
        obtain ⟨rfl, rfl⟩ := hl
        obtain ⟨h, e⟩ := sign_seen g k (z := (r,u)) _ _ _ hm hc hs hv
        exact ⟨hle _ h, e⟩
    · exact ih r (z := y) (preserves g hs hu).1 hy hl

theorem verify_seen (ctx M msg sig : Bytes) (hm : messageWithContext ctx M = some msg)
    (hsize : sig.size = profile.signatureSize) (hs : Good g s) {z : Bool × Cache}
    (hz : z ∈ support (atOwner g false (profile.verify hashes k.public ctx M sig) s)) :
    Found g k (profile.read sig 0) msg
      (profile.digest (atHash g) (profile.read sig 0) k.S k.public msg).run z.2 ∧
    Stored g k (profile.read sig 0) msg z.2 := by
  have he : k.public.size = 2 * profile.n := by simp [Profile.Key.public]; omega
  unfold Profile.verify at hz
  simp only [he, hsize, bne_self_eq_false, Bool.or_self, Bool.false_eq_true,
    ↓reduceIte, hm, read_seed] at hz
  rw [seq] at hz
  obtain ⟨y, hy, hz⟩ := hz
  have e : y.1 = (profile.digest (atHash g) (profile.read sig 0) k.S k.public msg).run := by
    refine value g hy _ ?_
    have hd {m n : Type → Type} [Monad m] [Monad n] (f : m →ᵐ n) (H : Profile.Hash m) :
        f (profile.digest H (profile.read sig 0) k.S k.public msg) =
          profile.digest (Scheme.ProfileNatural.mapHash f H) (profile.read sig 0) k.S k.public msg := by
      simp [Profile.digest, Scheme.ProfileNatural.mapHash]
    rw [← _root_.simulateQ'_apply, hd, map_at, ← hd]
    rfl
  obtain ⟨⟨hd, ht⟩, hst⟩ := digest_seen g k _ _ hs hy
  exact ⟨⟨(preserves g (preserves g hs hy).1 hz).2 _ hd, ht.trans (congrArg tag e)⟩,
    Stored.mono g k hst (extends_cache g (preserves g hs hy).1 hz)⟩

theorem verify_record (P : ByteScheme) (sk : P.Key) (p : Profile) (pk ctx M sig : Bytes) :
    (simulateQ (record P sk) (p.verify hashes pk ctx M sig : OracleComp Adv Bool)).run =
      (fun b => (b, [])) <$> tagged false (p.verify hashes pk ctx M sig : OracleComp gameSpec Bool) := by
  let F := simulateQ' (record P sk)
  let G := (logLift SignLog (OracleComp Spec)).comp (simulateQ' (tagImpl compSpec false))
  have he : Scheme.ProfileNatural.mapHash F (hashes (m := OracleComp Adv)) =
      Scheme.ProfileNatural.mapHash G (hashes (m := OracleComp gameSpec)) := by
    simp only [Scheme.ProfileNatural.mapHash, hashes]
    congr 1
    · funext person msg
      simp only [hashWith_map F, hashWith_map G]
      rfl
    · funext key person msg
      simp only [hashWith_map F, hashWith_map G]
      rfl
  have h := Scheme.ProfileNatural.verify F p (hashes (m := OracleComp Adv)) pk ctx M sig
  rw [he, ← Scheme.ProfileNatural.verify] at h
  rw [← _root_.simulateQ'_apply, h]
  rfl

theorem play_eq (A : Adversary) :
    play scheme A k = (do
      let ((ctx, M, sig), log) ← (simulateQ (record scheme k) (A.main k.public)).run
      let b ← tagged false (profile.verify hashes k.public ctx M sig)
      return ⟨k, ctx, M, sig, b, log⟩) := by
  unfold play inspectOutput
  rw [simulateQ_bind, WriterT.run_bind', bind_assoc]
  refine bind_congr fun y => ?_
  obtain ⟨⟨ctx, M, sig⟩, log⟩ := y
  simp only [simulateQ_bind, WriterT.run_bind', simulateQ_pure, WriterT.run_pure']
  erw [verify_record scheme k profile]
  simp
  rfl

def Traced (t : Transcript scheme) (s : Cache) : Prop :=
  (∀ ctx M msg c R D, t.signed.wasQueried (ctx, M) = true →
    messageWithContext ctx M = some msg →
    (smallestCounter (profile.randomizer (atHash g) t.key msg)).run = some (c, R, D) →
    Found g t.key R msg D s) ∧
  (∀ msg, messageWithContext t.ctx t.msg = some msg → t.sig.size = profile.signatureSize →
    let sk : profile.Key := t.key
    let R := profile.read t.sig 0
    Found g sk R msg (profile.digest (atHash g) R sk.S sk.public msg).run s ∧ Stored g sk R msg s)

theorem play_traced (A : Adversary) (hs : Good g s) {z : Transcript scheme × Cache}
    (hz : z ∈ support (FixedTrace.run g (play scheme A k) s)) : z.1.key = k ∧ Traced g z.1 z.2 := by
  rw [play_eq, FixedTrace.bind] at hz
  obtain ⟨⟨⟨⟨ctx, M, sig⟩, log⟩, u⟩, hu, hz⟩ := hz
  simp only at hz
  rw [FixedTrace.bind] at hz
  obtain ⟨⟨b, t⟩, ht, hz⟩ := hz
  simp only [FixedTrace.run, simulateQ_pure, StateT.run_pure, support_pure,
    Set.mem_singleton_iff] at hz
  subst z
  have hg := (preserves g hs hu).1
  refine ⟨rfl, ?_, ?_⟩
  · intro ctx' M' msg c R D hl hm hc
    obtain ⟨h, e⟩ := adaptive g k _ hs hu hl hm hc
    exact ⟨(preserves g hg ht).2 _ h, e⟩
  · intro msg hm hsize
    exact verify_seen g k _ _ msg _ hm hsize hg ht

theorem traced {A : Adversary} {mode : Mode} {z : Transcript scheme × Cache}
    (hz : z ∈ support (transcriptAt scheme g mode A)) :
    (z.1.key : profile.Key).mode = mode ∧ Traced g z.1 z.2 := by
  obtain ⟨y, hy, hz⟩ := (FixedTrace.bind g (a := tagged true (scheme.keyGen mode))
    (f := play scheme A) (s := OwnedCache.empty)).mp hz
  obtain ⟨he, ht⟩ := play_traced g y.1 A (preserves g (empty g) hy).1 hz
  refine ⟨?_, ht⟩
  rw [he]
  apply SearchBudget.generated (z := y)
  rw [runT, support_eq_of_evalDistEq (owned_eq_tables _), mem_support_bind_iff]
  exact ⟨g, mem_support_uniformSample _, hy⟩

/-- Either the signer's search encountered an earlier paid point, or the
candidate's outer compression was first sampled by an honest call. -/
def Prepared (t : Transcript scheme) (s : Cache) :=
  ∃ ctx M msg c R D, t.signed.wasQueried (ctx, M) = true ∧
    messageWithContext ctx M = some msg ∧
    (smallestCounter (profile.randomizer (atHash g) t.key msg)).run = some (c,R,D) ∧
    (false, point g t.key R msg) ∈ s.log

def Prior (t : Transcript scheme) (s : Cache) :=
  ∃ msg, messageWithContext t.ctx t.msg = some msg ∧
    t.signed.wasQueried (t.ctx, t.msg) = false ∧
    Stored g t.key (profile.read t.sig 0) msg s ∧
    (true, point g t.key (profile.read t.sig 0) msg) ∈ s.log

theorem ownership {A : Adversary} {mode : Mode} {z : Transcript scheme × Cache}
    (hz : z ∈ support (transcriptAt scheme g mode A)) (ho : Ownership g mode z) :
    Prepared g z.1 z.2 ∨ Prior g z.1 z.2 := by
  obtain ⟨hk, hsign, hverify⟩ := traced g hz
  obtain ⟨D, ⟨-, hf, hsize, msg, hm, rfl, -⟩, h⟩ := ho
  by_contra! hbad
  apply h
  constructor
  · obtain ⟨⟨⟨hc, o, hl⟩, he⟩, hst⟩ := hverify msg hm hsize
    cases o
    · rw [← he]
      exact mem_otherTags hl rfl (outer_class _ _ _) hc
    · exact (hbad.2 ⟨msg, hm, hf, hst, hl⟩).elim
  · rintro E ⟨ctx, M, msg, c, R, hl, hm, hsel⟩
    obtain ⟨⟨hc, o, ho⟩, he⟩ := hsign _ _ _ _ _ _ hl hm hsel
    cases o
    · exact (hbad.1 ⟨ctx, M, msg, c, R, E, hl, hm, hsel, ho⟩).elim
    refine List.mem_filter.mpr ⟨?_, ?_⟩
    · rw [← he]
      exact mem_histTags ho rfl (outer_class _ _ _) hc
    · rw [keep_tag, ← hk]
      exact randomizer_accepts _ _ _ _ _ _ _ hsel

end BonsaiProof.Compression.Lite.DigestTrace
