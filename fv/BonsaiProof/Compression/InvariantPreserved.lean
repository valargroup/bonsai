import BonsaiProof.Compression.Invariant

/-!
# The invariant of the eager game is preserved

- `InvP.Step`, `InvP.invE_of_step`: a step of the table that adds the entries of a list, and the
  invariant after such a step, from the facts about the new entries.
- `InvP.invE_hash`, `InvP.invE_stepS`, `InvP.invE_stepB`: the invariant after an honest hash,
  after a BLAKE2s compression and after a BLAKE2b compression of the simulator.
- `preservesInv_invE`: every step of the eager game `sem progE` keeps the invariant `InvE`.
-/

open OracleSpec OracleComp ENNReal

namespace BonsaiProof.Compression.InvP

open BonsaiSpec BonsaiSpec.Scheme BonsaiSpec.Concrete.Blake2 BonsaiSpec.Security
  BonsaiSpec.Security.Compression BonsaiProof.ROM

/-- A step of a table: it only grows, it has every entry of `T`, and an entry it has that the old
table lacks is one of `T`. -/
def Step (c c' : tapeSpec.QueryCache) (T : List TapePt) : Prop :=
  c ≤ c' ∧ (∀ t ∈ T, c' t ≠ none) ∧ ∀ t, c' t ≠ none → c t ≠ none ∨ t ∈ T

/-- After a step, an entry is absent exactly when it was absent and is not one of the added
entries. -/
theorem Step.eq_none_iff {c c' : tapeSpec.QueryCache} {T : List TapePt} (h : Step c c' T)
    (t : TapePt) : c' t = none ↔ c t = none ∧ t ∉ T := by
  constructor
  · intro ht
    refine ⟨?_, fun hT => h.2.1 t hT ht⟩
    cases hc : c t with
    | none => rfl
    | some v => exact absurd (h.1 hc) (by simp [ht])
  · rintro ⟨hc, hT⟩
    by_contra hne
    rcases h.2.2 t hne with h' | h'
    · exact h' hc
    · exact hT h'

/-- Two steps in a row add the entries of both. -/
theorem Step.trans {c₁ c₂ c₃ : tapeSpec.QueryCache} {T₁ T₂ : List TapePt} (h₁ : Step c₁ c₂ T₁)
    (h₂ : Step c₂ c₃ T₂) : Step c₁ c₃ (T₁ ++ T₂) := by
  refine ⟨h₁.1.trans h₂.1, fun t ht => ?_, fun t ht => ?_⟩
  · rcases List.mem_append.1 ht with ht | ht
    · obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 (h₁.2.1 t ht)
      rw [h₂.1 hv]
      exact Option.some_ne_none v
    · exact h₂.2.1 t ht
  · rcases h₂.2.2 t ht with h | h
    · rcases h₁.2.2 t h with h' | h'
      · exact Or.inl h'
      · exact Or.inr (List.mem_append_left _ h')
    · exact Or.inr (List.mem_append_right _ h)

/-- One query to the lazily sampled table records its answer and changes no other entry. -/
theorem eq_of_mem_query {t : TapePt} {c : tapeSpec.QueryCache}
    {z : tapeSpec.Range t × tapeSpec.QueryCache}
    (hz : z ∈ support ((simulateQ tapeSpec.randomOracle
      (liftM (tapeSpec.query t) : OracleComp tapeSpec _)).run c)) :
    z.2 = c.cacheQuery t z.1 := by
  rw [simulateQ_spec_query] at hz
  exact QueryImpl.withCaching_run_eq_cacheQuery _ hz

/-- One query to the lazily sampled table is a step that adds its entry, with the answer. -/
theorem step_query {t : TapePt} {c : tapeSpec.QueryCache}
    {z : tapeSpec.Range t × tapeSpec.QueryCache}
    (hz : z ∈ support ((simulateQ tapeSpec.randomOracle
      (liftM (tapeSpec.query t) : OracleComp tapeSpec _)).run c)) :
    Step c z.2 [t] ∧ z.2 t = some z.1 := by
  have h := eq_of_mem_query hz
  rw [simulateQ_spec_query] at hz
  refine ⟨⟨QueryImpl.withCaching_cache_le _ _ _ _ hz, ?_, fun t' ht' => ?_⟩,
    QueryImpl.withCaching_run_caches _ _ _ _ hz⟩
  · simp [h]
  · by_cases e : t' = t
    · exact Or.inr (by simp [e])
    · rw [h, QueryCache.cacheQuery_of_ne _ _ e] at ht'
      exact Or.inl ht'

/-- The queries to the lazily sampled table at the entries of a list are a step that adds them.
-/
theorem step_queryAll {l : List TapePt} {c : tapeSpec.QueryCache}
    {w : Unit × tapeSpec.QueryCache}
    (hw : w ∈ support ((simulateQ tapeSpec.randomOracle (tapeSpec.queryAll l)).run c)) :
    Step c w.2 l := by
  obtain ⟨hle, hiff⟩ := QueryImpl.withCaching_queryAll_le_and_isSome_iff _ hw
  refine ⟨hle, fun t ht => ?_, fun t ht => ?_⟩
  · rw [← Option.isSome_iff_ne_none, hiff]
    exact Or.inr ht
  · rw [← Option.isSome_iff_ne_none] at ht ⊢
    exact (hiff t).1 ht



/-- The invariant after a step of the table with the entries `T`, given the facts about the new
entries. -/
theorem invE_of_step {core core' : SimCore} {l l' : List TapePt}
    {c c' : tapeSpec.QueryCache} {T : List TapePt} (hs : InvE ((core, l), c)) (hT : Step c c' T)
    (hchains : ∀ h ch, core'.chains h = some ch → core.chains h = some ch ∨ IsCV c' ch h)
    (hmid : ∀ ch, midPt ch ∈ T →
      ch.1 ∈ startsB ∧ ch.2 ≠ [] ∧ ∃ u, IsCV c' (ch.1, ch.2.dropLast) u)
    (hfin : ∀ p, (∀ person m, p ≠ .blake2s person m) → GoodPt p → .inl p ∈ T →
      ∃ u, IsCV c' (chainOf p) u)
    (hchainsS : ∀ h ch, core'.chainsS h = some ch → core.chainsS h = some ch ∨ IsCVs c' ch h)
    (hfinS : ∀ person msg b m₂, (.inl (.blake2s person msg) : TapePt) ∈ T → person ∈ startsS →
      (blocks #[] msg : List (Vector UInt32 16)) = [b, m₂] → ∃ u, IsCVs c' (person, b) u)
    (hpair : ∀ person msg, GoodPt (.blake2s person msg) →
      ((.inl (.blake2s person msg) : TapePt) ∈ T ↔ tailPt (person, msg) ∈ T)) :
    InvE ((core', l'), c') where
  chains h ch hc := by
    rcases hchains h ch hc with h' | h'
    · exact isCV_mono hT.1 (hs.chains h ch h')
    · exact h'
  mid ch v hc := by
    rcases hT.2.2 (midPt ch) (by rw [show c' (midPt ch) = some v from hc]; simp) with h' | h'
    · obtain ⟨v', hv'⟩ := Option.ne_none_iff_exists'.1 h'
      obtain ⟨hst, hne, u, hu⟩ := hs.mid ch v' hv'
      exact ⟨hst, hne, u, isCV_mono hT.1 hu⟩
    · exact hmid ch h'
  fin p hp hg hc := by
    rcases hT.2.2 _ hc with h' | h'
    · obtain ⟨u, hu⟩ := hs.fin p hp hg h'
      exact ⟨u, isCV_mono hT.1 hu⟩
    · exact hfin p hp hg h'
  chainsS h ch hc := by
    rcases hchainsS h ch hc with h' | h'
    · exact isCVs_mono hT.1 (hs.chainsS h ch h')
    · exact h'
  finS person msg b m₂ hc hps hbl := by
    rcases hT.2.2 _ hc with h' | h'
    · obtain ⟨u, hu⟩ := hs.finS person msg b m₂ h' hps hbl
      exact ⟨u, isCVs_mono hT.1 hu⟩
    · exact hfinS person msg b m₂ h' hps hbl
  pair person msg hg := by
    rw [hT.eq_none_iff, hT.eq_none_iff, hs.pair person msg hg, hpair person msg hg]

/-! ## The entries of an honest hash -/

/-- The entries of `midPts kk d`: the chains of the nonempty proper prefixes of `d`. -/
theorem mem_midPts {kk : StartB} {d : List (Vector UInt64 16)} {t : TapePt} :
    t ∈ midPts kk d ↔ ∃ i < d.length - 1, t = midPt (kk, d.take (i + 1)) := by
  simp [midPts, eq_comm]

/-- A table that has every entry of `midPts kk d` has the chaining value of the prefix of each of
its chains. -/
theorem mid_of_midPts {c : tapeSpec.QueryCache} {kk : StartB} (hkk : kk ∈ startsB)
    {d : List (Vector UInt64 16)} (hall : ∀ t ∈ midPts kk d, c t ≠ none) {ch : ChainPt}
    (h : midPt ch ∈ midPts kk d) :
    ch.1 ∈ startsB ∧ ch.2 ≠ [] ∧ ∃ u, IsCV c (ch.1, ch.2.dropLast) u := by
  obtain ⟨i, hi, he⟩ := mem_midPts.1 h
  obtain rfl : ch = (kk, d.take (i + 1)) := by simpa using he
  refine ⟨hkk, ?_, ?_⟩
  · simp only [ne_eq, List.take_eq_nil_iff, not_or]
    exact ⟨by omega, by rintro rfl; simp at hi⟩
  · rw [List.dropLast_take (by omega)]
    rcases i with _ | j
    · exact ⟨initB kk, Or.inl ⟨by simp, hkk, rfl⟩⟩
    · obtain ⟨u, hu⟩ := Option.ne_none_iff_exists'.1
        (hall _ (mem_midPts.2 ⟨j, by omega, rfl⟩))
      exact ⟨u, Or.inr hu⟩

/-- A table that has every entry of `midPts kk d` has the chaining value of the chain of `d`
without its last block. -/
theorem fin_of_midPts {c : tapeSpec.QueryCache} {kk : StartB} (hkk : kk ∈ startsB)
    {d : List (Vector UInt64 16)} (hall : ∀ t ∈ midPts kk d, c t ≠ none) (hd : d ≠ []) :
    ∃ u, IsCV c (kk, d.dropLast) u := by
  have hl : 0 < d.length := List.length_pos_iff.2 hd
  rw [List.dropLast_eq_take]
  rcases hn : d.length - 1 with _ | j
  · exact ⟨initB kk, Or.inl ⟨by simp, hkk, rfl⟩⟩
  · obtain ⟨u, hu⟩ := Option.ne_none_iff_exists'.1
      (hall _ (mem_midPts.2 ⟨j, by omega, rfl⟩))
    exact ⟨u, Or.inr hu⟩

/-- The entries of an honest BLAKE2b hash at a good point are the chaining values inside its
chain, from a start of the scheme. -/
theorem pts_b {p : Point} (hp : ∀ person m, p ≠ .blake2s person m) (hg : GoodPt p) :
    pts p = midPts (startOf p) (blocks (keyMsg p).1 (keyMsg p).2) ∧ startOf p ∈ startsB := by
  cases p with
  | blake2s person m => exact absurd rfl (hp person m)
  | blake2b person msg =>
    exact ⟨by simp [pts, startOf, keyMsg, show (0, person) ∈ startsB from hg], hg⟩
  | blake2bKey40 key person msg =>
    exact ⟨by simp [pts, startOf, keyMsg, show (40, person) ∈ startsB from hg], hg⟩
  | blake2bKey20 key person msg =>
    exact ⟨by simp [pts, startOf, keyMsg, show (20, person) ∈ startsB from hg], hg⟩

/-- An entry of an honest BLAKE2s hash: the point is good, and the entry is the own answer at the
compression of its first block or its last 12 digest bytes. -/
theorem pts_s {person : Vector UInt8 8} {msg : Bytes} {t : TapePt}
    (ht : t ∈ pts (.blake2s person msg)) : person ∈ startsS ∧ ∃ b m₂,
      (blocks #[] msg : List (Vector UInt32 16)) = [b, m₂] ∧
      (t = ownPt (.blake2s (firstQ (person, b))) ∨ t = tailPt (person, msg)) := by
  rw [pts.eq_1] at ht
  split_ifs at ht with hps
  · split at ht
    · rename_i b m₂ hb
      exact ⟨hps, b, m₂, hb, by simpa using ht⟩
    · simp at ht
  · simp at ht

/-- The entries of an honest hash at a good BLAKE2s point. -/
theorem pts_s_good {person : Vector UInt8 8} {msg : Bytes} {b m₂ : Vector UInt32 16}
    (hps : person ∈ startsS) (hbl : (blocks #[] msg : List (Vector UInt32 16)) = [b, m₂]) :
    pts (.blake2s person msg) =
      [ownPt (.blake2s (firstQ (person, b))), tailPt (person, msg)] := by
  simp [pts, hps, hbl]

/-- The entries of an honest hash contain no hash entry. -/
theorem inl_not_mem_pts (p q : Point) : (.inl q : TapePt) ∉ pts p := by
  intro h
  by_cases hg : GoodPt p
  · by_cases hp : ∀ person m, p ≠ .blake2s person m
    · rw [(pts_b hp hg).1, mem_midPts] at h
      simp at h
    · push Not at hp
      obtain ⟨person, m, rfl⟩ := hp
      obtain ⟨-, _, _, _, h | h⟩ := pts_s h <;> simp at h
  · rw [pts_of_not_good hg] at h
    simp at h

/-- The entries of an honest hash that are chaining values of BLAKE2b are those of a good
BLAKE2b point. -/
theorem mid_mem_pts {p : Point} {ch : ChainPt} (h : midPt ch ∈ pts p) :
    (∀ person m, p ≠ .blake2s person m) ∧ GoodPt p := by
  by_cases hg : GoodPt p
  · refine ⟨fun person m hpm => ?_, hg⟩
    subst hpm
    obtain ⟨-, _, _, _, h | h⟩ := pts_s h <;> simp at h
  · rw [pts_of_not_good hg] at h
    simp at h

/-! ## The cases of a step -/

/-- A computation over the table lifted to a step of the simulator keeps its core. -/
theorem mem_lift {α : Type} {oa : OracleComp tapeSpec α} {core : SimCore}
    {c : tapeSpec.QueryCache} {w : (α × SimCore) × tapeSpec.QueryCache}
    (hw : w ∈ support ((simulateQ tapeSpec.randomOracle
      ((liftM oa : StateT SimCore (OracleComp tapeSpec) α).run core)).run c)) :
    ∃ r ∈ support ((simulateQ tapeSpec.randomOracle oa).run c), w = ((r.1, core), r.2) := by
  simp only [liftM, monadLift, MonadLift.monadLift, StateT.run_lift, simulateQ_bind,
    simulateQ_pure, StateT.run_bind, StateT.run_pure, support_bind, support_pure,
    Set.mem_iUnion, Set.mem_singleton_iff, exists_prop] at hw
  exact hw

/-- The invariant after an honest hash. -/
theorem invE_hash {core : SimCore} {l : List TapePt} {c : tapeSpec.QueryCache}
    (hs : InvE ((core, l), c)) (p : Point) {w : Unit × tapeSpec.QueryCache}
    (hw : w ∈ support ((simulateQ tapeSpec.randomOracle (tapeSpec.queryAll (pts p))).run c))
    {r : p.Out × tapeSpec.QueryCache}
    (hr : r ∈ support ((simulateQ tapeSpec.randomOracle (tFin p)).run w.2)) :
    InvE ((core, l), r.2) := by
  have hT := (step_queryAll hw).trans (step_query (t := .inl p) hr).1
  have hall : ∀ t ∈ pts p, r.2 t ≠ none := fun t ht => hT.2.1 t (List.mem_append_left _ ht)
  refine invE_of_step hs hT (fun _ _ hc => Or.inl hc) ?_ ?_ (fun _ _ hc => Or.inl hc) ?_ ?_
  · intro ch hch
    rcases List.mem_append.1 hch with h | h
    · obtain ⟨hp, hg⟩ := mid_mem_pts h
      obtain ⟨hpts, hkk⟩ := pts_b hp hg
      rw [hpts] at h hall
      exact mid_of_midPts hkk hall h
    · simp at h
  · intro p' hp' hg' hin
    rcases List.mem_append.1 hin with h | h
    · exact absurd h (inl_not_mem_pts _ _)
    · obtain rfl : p' = p := by simpa using h
      obtain ⟨hpts, hkk⟩ := pts_b hp' hg'
      rw [hpts] at hall
      exact fin_of_midPts hkk hall (blocks_ne_nil _ _)
  · intro person msg b m₂ hin hps hbl
    rcases List.mem_append.1 hin with h | h
    · exact absurd h (inl_not_mem_pts _ _)
    · obtain rfl : Point.blake2s person msg = p := by simpa using h
      have hmem : ownPt (.blake2s (firstQ (person, b))) ∈ pts (.blake2s person msg) := by
        rw [pts_s_good hps hbl]
        simp
      obtain ⟨u, hu⟩ := Option.ne_none_iff_exists'.1 (hall _ hmem)
      exact ⟨u, hps, hu⟩
  · intro person msg hg
    obtain ⟨hps, b, m₂, hbl⟩ := hg
    simp only [List.mem_append, List.mem_singleton, inl_not_mem_pts, false_or]
    constructor
    · intro hp
      obtain rfl : p = .blake2s person msg := by simpa [eq_comm] using hp
      left
      rw [pts_s_good hps hbl]
      simp
    · rintro (h' | h')
      · by_cases hp : ∀ person m, p ≠ .blake2s person m
        · by_cases hg : GoodPt p
          · rw [(pts_b hp hg).1, mem_midPts] at h'
            simp at h'
          · rw [pts_of_not_good hg] at h'
            simp at h'
        · push Not at hp
          obtain ⟨person', msg', rfl⟩ := hp
          obtain ⟨-, _, _, _, h | h⟩ := pts_s h'
          · simp at h
          · simp only [Sum.inr.injEq, Prod.mk.injEq] at h
            rw [h.1, h.2]
      · simp at h'

/-- The invariant after an own answer, with a core that knows one more chain of BLAKE2s of the
new table at most. -/
theorem invE_own {core core' : SimCore} {l : List TapePt} {c : tapeSpec.QueryCache}
    (hs : InvE ((core, l), c)) (q : Security.Compression.Query)
    {r : q.Out × tapeSpec.QueryCache}
    (hr : r ∈ support ((simulateQ tapeSpec.randomOracle (tOwn q)).run c))
    (hchains : core'.chains = core.chains)
    (hchainsS : ∀ h ch, core'.chainsS h = some ch → core.chainsS h = some ch ∨ IsCVs r.2 ch h) :
    InvE ((core', l), r.2) := by
  have hT := (step_query (t := ownPt q) hr).1
  refine invE_of_step hs hT (fun _ _ hc => Or.inl (hchains ▸ hc)) (fun _ h => by simp at h)
    (fun _ _ _ h => by simp at h) hchainsS (fun _ _ _ _ h => by simp at h) ?_
  intro person msg _
  simp

/-- The invariant after a rerouted BLAKE2s compression. -/
theorem invE_reroute {core : SimCore} {l : List TapePt} {c : tapeSpec.QueryCache}
    (hs : InvE ((core, l), c)) {x : Input UInt32} {ch : ChainS}
    (hch : core.chainsS x.h = some ch) {k msg' : Bytes}
    (hdec : decodeFinal 0 [ch.2] x.m x.t = some (k, msg'))
    {r : Vector UInt32 8 × tapeSpec.QueryCache}
    (hr : r ∈ support ((simulateQ tapeSpec.randomOracle (finS (ch.1, msg'))).run c)) :
    InvE ((core, l), r.2) := by
  simp only [finS, simulateQ_bind, simulateQ_pure, StateT.run_bind, StateT.run_pure,
    support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff, exists_prop] at hr
  obtain ⟨r₁, hr₁, r₂, hr₂, rfl⟩ := hr
  have hT := (step_query (t := tailPt (ch.1, msg')) hr₁).1.trans
    (step_query (t := .inl (.blake2s ch.1 msg')) hr₂).1
  obtain ⟨hk, hbl, -⟩ := decodeFinal_sound hdec
  obtain rfl : k = #[] := Array.eq_empty_of_size_eq_zero hk
  simp only [List.cons_append, List.nil_append] at hbl
  refine invE_of_step hs hT (fun _ _ hc => Or.inl hc) (fun _ h => by simp at h) ?_
    (fun _ _ hc => Or.inl hc) ?_ ?_
  · intro p hp _ h
    simp only [List.cons_append, List.nil_append, List.mem_cons, Sum.inl.injEq,
      List.not_mem_nil, or_false, reduceCtorEq, false_or] at h
    exact absurd h (hp ch.1 msg')
  · intro person msg b m₂ hin _ hb
    simp only [List.cons_append, List.nil_append, List.mem_cons, Sum.inl.injEq,
      Point.blake2s.injEq, List.not_mem_nil, or_false, reduceCtorEq, false_or] at hin
    obtain ⟨rfl, rfl⟩ := hin
    rw [hbl, List.cons.injEq] at hb
    rw [← hb.1]
    exact ⟨x.h, isCVs_mono hT.1 (hs.chainsS _ _ hch)⟩
  · intro person msg _
    simp only [List.cons_append, List.nil_append, List.mem_cons, Sum.inl.injEq,
      Point.blake2s.injEq, List.not_mem_nil, or_false, reduceCtorEq, false_or, Sum.inr.injEq,
      Prod.mk.injEq]

/-- The start of BLAKE2s that `startS?` finds is a start of the scheme with the given initial
chaining value. -/
theorem startS?_eq_some {h : Vector UInt32 8} {p : StartS} (hp : startS? h = some p) :
    p ∈ startsS ∧ h = initS p :=
  ⟨List.mem_of_find?_eq_some hp, by simpa using List.find?_some hp⟩

/-- The invariant after a BLAKE2s compression of the simulator. -/
theorem invE_stepS {core : SimCore} {l : List TapePt} {c : tapeSpec.QueryCache}
    (hs : InvE ((core, l), c)) (x : Input UInt32)
    {w : (Vector UInt32 8 × SimCore) × tapeSpec.QueryCache}
    (hw : w ∈ support ((simulateQ tapeSpec.randomOracle ((stepS x).run core)).run c)) :
    InvE ((w.1.2, l), w.2) := by
  unfold stepS at hw
  simp only [StateT.run_bind, StateT.run_get, pure_bind] at hw
  split_ifs at hw with hf
  · split at hw
    · rename_i ch hch
      split at hw
      · rename_i k msg' hdec
        obtain ⟨r, hr, rfl⟩ := mem_lift hw
        exact invE_reroute hs hch hdec hr
      · obtain ⟨r, hr, rfl⟩ := mem_lift hw
        exact invE_own hs _ hr rfl (fun _ _ hc => Or.inl hc)
    · obtain ⟨r, hr, rfl⟩ := mem_lift hw
      exact invE_own hs _ hr rfl (fun _ _ hc => Or.inl hc)
  · simp only [StateT.run_bind, simulateQ_bind, support_bind, Set.mem_iUnion,
      exists_prop] at hw
    obtain ⟨i₁, hi₁, hw⟩ := hw
    obtain ⟨r, hr, rfl⟩ := mem_lift hi₁
    have hv : r.2 (ownPt (.blake2s x)) = some r.1 := (step_query (t := ownPt (.blake2s x)) hr).2
    dsimp only at hw
    split at hw
    · rename_i p hp
      obtain ⟨hps, hh⟩ := startS?_eq_some hp
      split_ifs at hw with ht
      · simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, simulateQ_pure, pure_bind,
          support_pure, Set.mem_singleton_iff] at hw
        subst hw
        refine invE_own hs _ hr rfl fun h ch hc => ?_
        by_cases e : h = r.1
        · subst e
          simp only [Function.update_self, Option.some.injEq] at hc
          subst hc
          right
          have hx : firstQ (p, x.m) = x := by
            cases x
            simp only [firstQ] at hh ht hf ⊢
            simp [hh, ht.1, hf]
          exact ⟨hps, by rw [hx]; exact hv⟩
        · dsimp only at hc
          rw [Function.update_of_ne e] at hc
          exact Or.inl hc
      · simp only [StateT.run_pure, simulateQ_pure, support_pure,
          Set.mem_singleton_iff] at hw
        subst hw
        exact invE_own hs _ hr rfl (fun _ _ hc => Or.inl hc)
    · simp only [StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hw
      subst hw
      exact invE_own hs _ hr rfl (fun _ _ hc => Or.inl hc)

/-- The start of a chain of the table under the invariant is a start of the scheme. -/
theorem isCV_start {s : GState} (hs : InvE s) {ch : ChainPt} {v : Vector UInt64 8}
    (h : IsCV s.2 ch v) : ch.1 ∈ startsB := by
  rcases h with ⟨-, h, -⟩ | h
  · exact h
  · exact (hs.mid ch v h).1

/-- The invariant after a rerouted BLAKE2b compression. -/
theorem invE_finB {core : SimCore} {l : List TapePt} {c : tapeSpec.QueryCache}
    (hs : InvE ((core, l), c)) {x : Input UInt64} {kk : StartB} {P : List (Vector UInt64 16)}
    (hch : core.chains x.h = some (kk, P)) {p : Point}
    (hp : ((decodeFinal kk.1 P x.m x.t).bind fun km => pointB kk.2 km.1 km.2) = some p)
    {r : Vector UInt64 8 × tapeSpec.QueryCache}
    (hr : r ∈ support ((simulateQ tapeSpec.randomOracle (finB p)).run c)) :
    InvE ((core, l), r.2) := by
  simp only [finB, simulateQ_map, StateT.run_map, support_map, Set.mem_image] at hr
  obtain ⟨r', hr', rfl⟩ := hr
  have hT := (step_query (t := .inl p) hr').1
  obtain ⟨km, hkm, hpb⟩ := Option.bind_eq_some_iff.1 hp
  obtain ⟨hkey, hbl, -⟩ := decodeFinal_sound hkm
  obtain ⟨hkp, hpb', hst⟩ := pointB_eq_some hpb
  refine invE_of_step hs hT (fun _ _ hc => Or.inl hc) (fun _ h => by simp at h) ?_
    (fun _ _ hc => Or.inl hc) ?_ ?_
  · intro p' _ _ h
    obtain rfl : p' = p := by simpa using h
    have hcp : chainOf p' = (kk, P) := by
      simp only [chainOf, hkp, hst, hkey, hbl, List.dropLast_concat]
    rw [hcp]
    exact ⟨x.h, isCV_mono hT.1 (hs.chains _ _ hch)⟩
  · intro person msg _ _ h _ _
    simp only [List.mem_singleton, Sum.inl.injEq] at h
    exact absurd h.symm (hpb' person msg)
  · intro person msg _
    simp only [List.mem_singleton, Sum.inl.injEq, reduceCtorEq, iff_false]
    exact fun e => hpb' person msg e.symm

/-- The invariant after a BLAKE2b compression that extends a known chain. -/
theorem invE_mid {core core' : SimCore} {l : List TapePt} {c : tapeSpec.QueryCache}
    (hs : InvE ((core, l), c)) {x : Input UInt64} {kk : StartB} {P : List (Vector UInt64 16)}
    (hch : core.chains x.h = some (kk, P)) {r : Vector UInt64 8 × tapeSpec.QueryCache}
    (hr : r ∈ support ((simulateQ tapeSpec.randomOracle (tMid (kk, P ++ [x.m]))).run c))
    (hcore : core' = core ∨ core' =
      { chainsS := core.chainsS,
        chains := Function.update core.chains r.1 (some (kk, P ++ [x.m])) }) :
    InvE ((core', l), r.2) := by
  obtain ⟨hT, hv⟩ := step_query (t := midPt (kk, P ++ [x.m])) hr
  have hS : core'.chainsS = core.chainsS := by rcases hcore with rfl | rfl <;> rfl
  refine invE_of_step hs hT ?_ ?_ (fun _ _ _ h => by simp at h)
    (fun _ _ hc => Or.inl (hS ▸ hc)) (fun _ _ _ _ h => by simp at h) ?_
  · intro h ch hc
    rcases hcore with rfl | rfl
    · exact Or.inl hc
    · by_cases e : h = r.1
      · subst e
        simp only [Function.update_self, Option.some.injEq] at hc
        subst hc
        exact Or.inr (Or.inr hv)
      · dsimp only at hc
        rw [Function.update_of_ne e] at hc
        exact Or.inl hc
  · intro ch h
    obtain rfl : ch = (kk, P ++ [x.m]) := by simpa using h
    exact ⟨(isCV_start hs (hs.chains _ _ hch) : kk ∈ startsB), by simp, x.h,
      by simpa using isCV_mono hT.1 (hs.chains _ _ hch)⟩
  · intro _ _ _
    simp

/-- The invariant after a BLAKE2b compression of the simulator. -/
theorem invE_stepB {core : SimCore} {l : List TapePt} {c : tapeSpec.QueryCache}
    (hs : InvE ((core, l), c)) (x : Input UInt64)
    {w : (Vector UInt64 8 × SimCore) × tapeSpec.QueryCache}
    (hw : w ∈ support ((simulateQ tapeSpec.randomOracle ((stepB x).run core)).run c)) :
    InvE ((w.1.2, l), w.2) := by
  unfold stepB at hw
  simp only [StateT.run_bind, StateT.run_get, pure_bind] at hw
  split at hw
  · obtain ⟨r, hr, rfl⟩ := mem_lift hw
    exact invE_own hs _ hr rfl (fun _ _ hc => Or.inl hc)
  · rename_i kk P hch
    split_ifs at hw with h1 h2
    · split at hw
      · rename_i p hp
        obtain ⟨r, hr, rfl⟩ := mem_lift hw
        exact invE_finB hs hch hp hr
      · obtain ⟨r, hr, rfl⟩ := mem_lift hw
        exact invE_own hs _ hr rfl (fun _ _ hc => Or.inl hc)
    · simp only [StateT.run_bind, simulateQ_bind, support_bind, Set.mem_iUnion,
        exists_prop] at hw
      obtain ⟨i₁, hi₁, hw⟩ := hw
      obtain ⟨r, hr, rfl⟩ := mem_lift hi₁
      dsimp only at hw
      split_ifs at hw
      · simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, simulateQ_pure, pure_bind,
          support_pure, Set.mem_singleton_iff] at hw
        subst hw
        exact invE_mid hs hch hr (Or.inr rfl)
      · simp only [StateT.run_pure, simulateQ_pure, support_pure,
          Set.mem_singleton_iff] at hw
        subst hw
        exact invE_mid hs hch hr (Or.inl rfl)
    · obtain ⟨r, hr, rfl⟩ := mem_lift hw
      exact invE_own hs _ hr rfl (fun _ _ hc => Or.inl hc)

end BonsaiProof.Compression.InvP

namespace BonsaiProof.Compression

open BonsaiSpec BonsaiSpec.Scheme BonsaiSpec.Security InvP

/-- **The invariant of the eager game is preserved** by every step of `sem progE`. -/
theorem preservesInv_invE : QueryImpl.PreservesInv (sem progE) InvE := by
  intro t s hs z hz
  obtain ⟨⟨core, l⟩, c⟩ := s
  rcases t with n | (p | (x | x))
  · rw [sem_inl_run] at hz
    simp only [support_bind, Set.mem_iUnion, support_pure, Set.mem_singleton_iff] at hz
    obtain ⟨_, _, rfl⟩ := hz
    exact hs
  · rw [sem_inr_run] at hz
    simp only [progE, StateT.run_mk, simulateQ_bind, simulateQ_pure, StateT.run_bind,
      StateT.run_pure, support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff,
      exists_prop] at hz
    obtain ⟨_, ⟨w, hw, r, hr, rfl⟩, rfl⟩ := hz
    exact invE_hash hs p hw hr
  · rw [sem_inr_run] at hz
    simp only [progE, StateT.run_mk, simulateQ_bind, simulateQ_pure, StateT.run_bind,
      StateT.run_pure, support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff,
      exists_prop] at hz
    obtain ⟨_, ⟨w, hw, rfl⟩, rfl⟩ := hz
    exact invE_stepS hs x hw
  · rw [sem_inr_run] at hz
    simp only [progE, StateT.run_mk, simulateQ_bind, simulateQ_pure, StateT.run_bind,
      StateT.run_pure, support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff,
      exists_prop] at hz
    obtain ⟨_, ⟨w, hw, rfl⟩, rfl⟩ := hz
    exact invE_stepB hs x hw

end BonsaiProof.Compression
