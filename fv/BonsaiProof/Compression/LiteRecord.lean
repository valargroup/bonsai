import BonsaiProof.Compression.ProfileSearch
import BonsaiProof.Compression.Transcript
import BonsaiProof.Compression.ProfileTables

/-!
# The digest budget of the real adaptive experiment

The sign and length predicates are stated for the adversary alone, while
the compression predicate also includes final verification. Transport the
two signing constraints through verification and then use one induction on
the actual logged oracle implementation. A repeated query costs a slot
even though it leaves the record unchanged.
-/

open OracleComp OracleSpec

namespace BonsaiProof.Compression

open BonsaiSpec.Scheme BonsaiSpec.Security.Compression BonsaiSpec.Security.Lite
  BonsaiSpec.Lite SchemeGame ROM

/-- Verification has access only to compressions, independently of the profile. -/
theorem profile_verify_only (p : Profile) (pk ctx m sig : Bytes) :
    AllQueriesSatisfy (p.verify hashes pk ctx m sig : OracleComp Adv Bool)
      (fun t => isCompQuery t = true) := by
  let impl : QueryImpl compSpec (OracleComp Adv) :=
    ⟨fun x => Adv.query (.inl (.inr x))⟩
  have he : Scheme.ProfileNatural.mapHash (simulateQ' impl) (hashes (m := OracleComp compSpec)) =
      hashes (m := OracleComp Adv) := by
    simp only [Scheme.ProfileNatural.mapHash, hashes]
    congr 1
    · funext person msg
      rw [← _root_.simulateQ'_apply, hashWith_map]
      congr 1
    · funext key person msg
      rw [← _root_.simulateQ'_apply, hashWith_map]
      congr 1
  have e := Scheme.ProfileNatural.verify (simulateQ' impl) p
    (hashes (m := OracleComp compSpec)) pk ctx m sig
  rw [he, _root_.simulateQ'_apply] at e
  rw [← e]
  have h (a : OracleComp compSpec Bool) : AllQueriesSatisfy a (fun _ => True) := by
    induction a using OracleComp.inductionOn with
    | pure => exact allQueriesSatisfy_pure _ _
    | query_bind t k ih => exact (allQueriesSatisfy_query_bind_iff _ _ _).mpr ⟨trivial, ih⟩
  exact (h _).simulateQ fun t _ => (allQueriesSatisfy_query_iff _ _).mpr rfl

theorem profile_checked_bound (p : Profile) (A : Adversary) (pk : Bytes)
    (P : Adv.Domain → Prop) [DecidablePred P] (hp : ∀ t, isCompQuery t = true → ¬ P t)
    {n : ℕ} (ha : IsQueryBoundP (A.main pk) P n) :
    IsQueryBoundP ((ofProfile p).checked A pk) P n := by
  unfold ByteScheme.checked
  rw [← Nat.add_zero n]
  refine isQueryBoundP_bind ha fun ⟨ctx, m, sig⟩ _ => ?_
  exact isQueryBoundP_bind_zero _ _ (isQueryBoundP_zero_of_all
    (profile_verify_only p pk ctx m sig) hp) fun _ => isQueryBoundP_pure _ _ _

namespace Lite.SearchBudget

abbrev exec {α : Type} (a : OracleComp Spec α) (s : Cache) :=
  (simulateQ (ownedRomImpl Bool compSpec) a).run s

variable {q n : ℕ} {s : Cache}

theorem step (k : profile.Key) (h : SearchBudget k.mode q n s)
    (t : Adv.Domain) (hl : ¬ isLongSignQuery t = true)
    {z : (Adv.Range t × QueryLog BonsaiSpec.Security.Games.signSpec) × Cache}
    (hz : z ∈ support (exec (record scheme k t).run s)) :
    SearchBudget k.mode (q + if isCompQuery t then 1 else 0)
      (n + if isSignQuery t then 1 else 0) z.2 := by
  rcases t with (r | x) | ⟨ctx, m⟩
  · simp [exec, record, tagImpl] at hz
    obtain ⟨u, s', hu, rfl⟩ := hz
    rcases step_cases _ _ hu with he | ⟨_, _, _, e, _⟩
    · change s' = s at he
      subst s'
      exact h
    · cases e
  · simp [exec, record, tagImpl] at hz
    obtain ⟨u, s', hu, rfl⟩ := hz
    rcases step_cases _ _ hu with he | ⟨o, x', u, e, hx, he⟩
    · change s' = s at he
      subst s'
      exact h.weaken (Nat.le_succ _) le_rfl
    · cases e
      change s' = _ at he
      subst s'
      exact h.paid hx u
  · simp [exec, record] at hz
    obtain ⟨v, t, hy, rfl⟩ := hz
    by_cases hc : ctx.size ≤ maxContextBytes
    · have hm : ∀ msg, messageWithContext ctx m = some msg → msg.size < 2 ^ 64 := by
        intro msg he
        simp [isLongSignQuery, he, signLengthBound] at hl
        exact Nat.lt_of_not_ge (of_decide_eq_false hl)
      simpa only [isCompQuery, isSignQuery, hc, Bool.false_eq_true, decide_true, ↓reduceIte, Nat.add_zero] using
        sign k h ctx m hm hy
    · have he : messageWithContext ctx m = none := by simp [messageWithContext, hc]
      change (v,t) ∈ support (runT (profile.sign hashes k ctx m) s) at hy
      simp [Profile.sign, he, runT, tagged] at hy
      simp [isCompQuery, isSignQuery, hc, hy, h]

/-- Both counters are additive over a continuation, using the separate
bounds on paid compressions and well-framed signing requests. -/
theorem adaptive (k : profile.Key) {α : Type} (a : OracleComp Adv α)
    {u v : ℕ} (hc : IsQueryBoundP a (isCompQuery · = true) u)
    (hs : IsQueryBoundP a (isSignQuery · = true) v)
    (hl : IsQueryBoundP a (isLongSignQuery · = true) 0)
    (h : SearchBudget k.mode q n s)
    {z : (α × QueryLog BonsaiSpec.Security.Games.signSpec) × Cache}
    (hz : z ∈ support (exec (simulateQ (record scheme k) a).run s)) :
    SearchBudget k.mode (q + u) (n + v) z.2 := by
  induction a using OracleComp.inductionOn generalizing q n s u v z with
  | pure a =>
    simp only [simulateQ_pure, WriterT.run_pure', exec, StateT.run_pure, support_pure,
      Set.mem_singleton_iff] at hz
    rw [hz]
    exact h.weaken (Nat.le_add_right _ _) (Nat.le_add_right _ _)
  | query_bind t f ih =>
    rw [isQueryBoundP_query_bind_iff] at hc hs hl
    rw [simulateQ_bind, simulateQ_spec_query, WriterT.run_bind', exec,
      simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hz
    obtain ⟨⟨⟨r, log⟩, t'⟩, ht, hz⟩ := hz
    have ht' := step k h t (fun e => (Nat.lt_irrefl 0) (hl.1.resolve_left (not_not.mpr e))) ht
    simp only [simulateQ_map, StateT.run_map, support_map, Set.mem_image] at hz
    obtain ⟨y, hy, rfl⟩ := hz
    have h' := ih r (hc.2 r) (hs.2 r) (by simpa using hl.2 r) ht' hy
    refine h'.weaken ?_ ?_
    · split <;> rename_i e
      · have := hc.1.resolve_left (not_not.mpr e)
        omega
      · omega
    · split <;> rename_i e
      · have := hs.1.resolve_left (not_not.mpr e)
        omega
      · omega

theorem checked (k : profile.Key) {A : Adversary} (ha : scheme.QueryBound A q n)
    (h : SearchBudget k.mode 0 0 s)
    {z : ((Bool × Bytes × Bytes) × QueryLog BonsaiSpec.Security.Games.signSpec) × Cache}
    (hz : z ∈ support (exec (simulateQ (record scheme k)
      (scheme.checked A (scheme.publicKey k))).run s)) :
    SearchBudget k.mode q n z.2 := by
  have hs := profile_checked_bound profile A _ _ (fun t ht => by
    rcases t with (x | x) | x <;> simp [isCompQuery, isSignQuery] at *) (ha.sign (scheme.publicKey k))
  have hl := profile_checked_bound profile A _ _ (fun t ht => by
    rcases t with (x | x) | x <;> simp [isCompQuery, isLongSignQuery] at *) (ha.signLength (scheme.publicKey k))
  simpa using adaptive k _ (ha.comp _) hs hl h hz

/-- The sampled key carries the requested mode, even after logging. -/
theorem generated {mode : Mode} {z : scheme.Key × Cache}
    (hz : z ∈ support (runT (scheme.keyGen mode) OwnedCache.empty)) :
    (z.1 : profile.Key).mode = mode := by
  rw [runT, support_eq_of_evalDistEq (owned_eq_tables _), mem_support_bind_iff] at hz
  obtain ⟨g, -, hz⟩ := hz
  have hk : z.1 ∈ support (Prod.fst <$> recordedAt g (tagged true (scheme.keyGen mode))) := by
    rw [support_map]
    exact ⟨z, hz, rfl⟩
  rw [recordedAt, ← simulateQ_map, trace_erase, erase_tagged] at hk
  change (z.1 : profile.Key) ∈ support (simulateQ (tableImpl g) (do
    let K ← $ᵗ Vector UInt8 36
    let S ← $ᵗ Vector UInt8 18
    profile.keyGen hashes mode K S : OracleComp gameSpec profile.Key)) at hk
  erw [simulateQ_bind, mem_support_bind_iff] at hk
  obtain ⟨K, -, hk⟩ := hk
  erw [simulateQ_bind, mem_support_bind_iff] at hk
  obtain ⟨S, -, hk⟩ := hk
  erw [ProfileTables.keyGen_at, support_pure, Set.mem_singleton_iff] at hk
  exact congrArg (Profile.Key.mode (p := profile)) hk

/-- The complete real experiment, including final verification. -/
theorem real {mode : Mode} {A : Adversary} (ha : scheme.QueryBound A q n)
    {z : Bool × Cache} (hz : z ∈ support (run scheme mode A)) :
    SearchBudget mode q n z.2 := by
  rw [run, program, simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hz
  obtain ⟨a, ha', hz⟩ := hz
  have hm := generated ha'
  have hb := keyGen mode ha'
  rw [← hm] at hb ⊢
  rw [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hz
  obtain ⟨b, hb', hz⟩ := hz
  rw [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
  rw [hz]
  exact checked a.1 ha hb hb'

/-- A complete-table transcript has the same real record. The pointwise
bound uses full support of the uniform table, without conditioning on a win. -/
theorem transcript {g : Table} {mode : Mode} {A : Adversary} (ha : scheme.QueryBound A q n)
    {z : Transcript scheme × Cache} (hz : z ∈ support (transcriptAt scheme g mode A)) :
    SearchBudget mode q n z.2 := by
  refine real ha (z := (z.1.win, z.2)) ?_
  rw [support_eq_of_evalDistEq (run_eq_tables _ _ _), mem_support_bind_iff]
  refine ⟨g, mem_support_uniformSample _, ?_⟩
  rw [project_transcript, support_map]
  exact ⟨z, hz, rfl⟩

end Lite.SearchBudget
end BonsaiProof.Compression
