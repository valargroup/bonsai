import BonsaiProof.Compression.LiteRevealed

/-!
# Record paid inputs and the conservative disclosure set
-/

open OracleSpec OracleComp ENNReal

namespace BonsaiProof.Compression.Lite.Disclosure

open BonsaiSpec.Scheme BonsaiSpec.Lite BonsaiSpec.Security.Compression
  BonsaiSpec.Security.Notions BonsaiSpec.Security.Lite SchemeGame
  Scheme.ProfileExtraction ProfileTables ROM ProfileB

variable {α β : Type}

/-- Only paid inputs and potential disclosures are needed. A cache hit
is also a paid input. No hidden words are returned to the adversary. -/
abbrev Log := List (CQ ⊕ (Receipt.Sign.Domain × Mask))

variable (k : profile.Key) (g : Table)

def event (p : Endpoint → Option CQ) (l : Log) :=
  ∃ i x, p i = some x ∧ Sum.inl x ∈ l ∧ ∀ t m, Sum.inr (t,m) ∈ l → ¬ m i

def read (i : Endpoint) : OracleComp gameSpec CQ := do
  let cv ← compressS (seed k.S)
  let u ← compressS (secretInput cv i k.seed)
  return .blake2s (endpointInput cv i (outS u))

theorem read_at (i : Endpoint) :
    simulateQ (tableImpl g) (read k i) = pure (test k g i) := by
  simp only [read,simulateQ_bind,simulateQ_tableImpl_compressS,simulateQ_pure]
  rfl

open Classical in
noncomputable def points := ProfileT.tabulate (read k) Finset.univ.toList

theorem points_at :
    simulateQ (tableImpl g) (points k) = pure (fun i => some (test k g i)) := by
  classical
  rw [points,ProfileT.tabulate_at g _ _ (read_at k g)]
  simp

theorem points_cost : B 0 (points k) := by
  classical
  have hc (i : Endpoint) : B 0 (read k i) := by
    refine free ?_ fun _ => free ?_ fun _ => isQueryBoundP_pure _ _ _
    all_goals exact (isQueryBoundP_query_iff _ _ _).mpr (by simp [isBq])
  unfold points
  apply (show ∀ a : OracleComp gameSpec (Endpoint → Option CQ), B ((Finset.univ : Finset Endpoint).toList.length * 0) a → B 0 a from fun a h => by simpa using h)
  exact ProfileT.tabulate_cost _ hc _

def record : QueryImpl Adv (WriterT Log (OracleComp gameSpec)) :=
  ⟨fun
    | .inl (.inl n) => WriterT.mk ((fun r => (r,[])) <$> (liftM (gameSpec.query (.inl n))))
    | .inl (.inr x) => WriterT.mk ((fun r => (r,[.inl x])) <$> (liftM (gameSpec.query (.inr x))))
    | .inr (ctx,M) => WriterT.mk do
      let r ← profile.sign hashes k ctx M
      let d ← observe hashes k ctx M
      return (r,[.inr ((ctx,M),d)])⟩

def log (a : OracleComp Adv α) := (simulateQ (record k) a).run

noncomputable def check (A : Adversary) : OracleComp gameSpec Prop := do
  let z ← log k (inspectOutput scheme A k.public)
  let p ← points k
  return event p z.2

def rate := signCost profile + cost

theorem log_cost {A : Adversary} {q n : ℕ} (ha : scheme.QueryBound A q n) :
    B (q + n * rate) (log k (inspectOutput scheme A k.public)) := by
  let c := raw.writerT Log
  let a := inspectOutput scheme A k.public
  have h1 := profile_checked_bound profile A k.public _ (fun t ht => by
    rcases t with (i | x) | x <;> simp [isCompQuery, isSignQuery] at *) (ha.sign k.public)
  have h2 := profile_checked_bound profile A k.public _ (fun t ht => by
    rcases t with (i | x) | x <;> simp [isCompQuery, isLongSignQuery] at *) (ha.signLength k.public)
  have h3 := ha.comp k.public
  erw [checked_eq_inspect, isQueryBoundP_map_iff] at h1 h2 h3
  have hd : ∀ t, isCompQuery t = true → c.B 1 (record k t) := by
    rintro ((i|x)|u) ht <;> cases ht
    change B 1 ((fun r => (r,([.inl x] : Log))) <$> (liftM (gameSpec.query (.inr x))))
    rw [B,isQueryBoundP_map_iff]
    exact (isQueryBoundP_query_iff _ _ _).mpr fun _ => Nat.one_pos
  have hs : ∀ t, isSignQuery t = true → ¬ isLongSignQuery t = true →
      c.B rate (record k t) := by
    rintro ((i|x)|⟨ctx,M⟩) ht hl <;> try cases ht
    have hm : ∀ m, messageWithContext ctx M = some m → m.size < 2 ^ 64 := by
      intro m e
      simp [isLongSignQuery, e, signLengthBound] at hl
      exact Nat.lt_of_not_ge (of_decide_eq_false hl)
    change B rate (record k (.inr (ctx,M))).run
    simp only [record,WriterT.run_mk]
    exact ProfileB.seq (ProfileB.sign profile k ctx M hm) fun _ =>
      ProfileB.finish (observe_cost k ctx M hm) fun _ => isQueryBoundP_pure _ _ _
  have ho : ∀ t, ¬ isCompQuery t = true → ¬ isSignQuery t = true → c.B 0 (record k t) := by
    rintro ((i|x)|⟨ctx,M⟩) hc ht
    · change B 0 ((fun r => (r,([] : Log))) <$> (liftM (gameSpec.query (.inl i))))
      rw [B,isQueryBoundP_map_iff]
      exact (isQueryBoundP_query_iff _ _ _).mpr (by simp [isBq])
    · exact (hc rfl).elim
    · simp [isSignQuery] at ht
      have he : messageWithContext ctx M = none := by simp [messageWithContext, ht.not_ge]
      change B 0 (record k (.inr (ctx,M))).run
      simp only [record,WriterT.run_mk,Profile.sign,observe,he,pure_bind]
      exact isQueryBoundP_pure _ _ _
  have h := c.simulateQ_bind₂ (record k)
    (isCompQuery · = true) (isSignQuery · = true) (isLongSignQuery · = true) _
    hd hs ho (fun t ht => by rcases t with (i | x) | x <;> simp [isCompQuery, isSignQuery] at *)
    a pure pure (fun x _ _ => c.ret x _) (N := q) (by rw [bind_pure]; exact h3) h1 h2
  rw [bind_pure] at h
  exact h

theorem check_cost {A : Adversary} {q n : ℕ} (ha : scheme.QueryBound A q n) :
    B (q + n * rate) (check k A) :=
  ProfileB.finish (log_cost k ha) fun _ => free (points_cost k) fun _ => isQueryBoundP_pure _ _ _

end BonsaiProof.Compression.Lite.Disclosure
