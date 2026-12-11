import BonsaiProof.ROM.HonestCollision

/-!
# Fresh samples that hit a designated target

A generic lemma about a collision at a designated honest target, with several honest points per
tweak, independent of Bonsai. It bounds the
class of the digit hash: the honest signer evaluates many counters under one digit-hash address,
so the honest points are not unique per tweak and `prEvent_honestCollision_le` does not
apply. Among the honest points of one address, one is designated: the accepted counter.

**Setting.** The random oracle with owners of `BonsaiProof/ROM/HonestCollision.lean`
(`ownedRomImpl`). A run starts from a state `s₀`.

**Statement** (`prEvent_freshHit_le`). Fix a predicate `hit t u` on points and answers that a
uniform answer at any point satisfies with probability at most `ε`. Run a computation that makes
at most `q` hash queries with non-honest owners from `s₀`. The probability that, at the end, some
point that was sampled during the run by a query with a non-honest owner has an answer that
satisfies `hit` is at most `q * ε` (`FreshHit`). The number of honest queries does not enter.

**Targets** (`prEvent_targetHit_le`). With a tweak function `tw` on points, a tag function `tag`
on answers whose values have probability at most `ε` each, and a function `tgt` that gives at
most one target tag per tweak: the probability that a non-honest query samples, during the run, an
answer whose tag is the target of the tweak of its point is at most `q * ε` (`TargetHit`).

**Two phases** (`prEvent_bind_targetHit_le`). For a computation `oa >>= ob` whose second part
makes at most `q` non-honest hash queries, the targets may be a function of the result of `oa`
and of the state that `oa` reaches. An event of the final state that implies `TargetHit` for
these targets has probability at most `q * ε`.

**What makes the union bound sound.** The predicate, and so the targets, are fixed before the
samples that are counted: `hit` and `tgt` do not depend on the run from `s₀`, and only points that
are not cached in `s₀` count. This is the one-directional statement. An application designates
the targets at a state that already holds them, as the instrumented experiment does when the
phase `pre` evaluates the honest structure before the adversary runs. No uniqueness of honest
points per tweak is needed, because `tgt` is a function of the tweak.

The statement with both orders of sampling (a target that an honest query samples after the
non-honest point of its tweak) is not proven here. It is not a union bound over single samples:
an honest sample at a tweak without a target collides with one of `k` earlier non-honest answers
with probability `k * ε` each time, and the honest signer samples many points per tweak. Its
bound `q * ε` holds on average only, by the uniformity of the first qualifying answer of a
rejection sampling, and needs a potential whose steps are bounded in expectation; VCVio's
`OracleComp.expected_credit_of_increments` takes steps bounded on every outcome.

**Use.** `BonsaiProof/ROM/DigitTarget.lean` applies the two-phase form to the digit hash, through
`prEvent_directRun_targetHit_le` of `BonsaiProof/ROM/DirectRun.lean`: the first phase is the
experiment up to the end of the honest phase before the adversary, and the target of a digit-hash
address is the digit hash of the accepted counter, read from the cache at that point.
`BonsaiProof/ROM/SiblingPreimage.lean` applies it to H at the addresses of the derived siblings of
a regular key.

**Proof.** A potential argument (`Credit` of `BonsaiProof/ROM/HonestCollision.lean`).
`credit_freshHit` is the potential: for a class `cls` of points that contains every point at which a
hit is possible, `ε` times the number of non-honest entries at class points sampled since `s₀`
(`freshClassCount`). `prEvent_freshHit_le` takes the class of all points, and bounds the count by
the number of non-honest entries sampled since `s₀` (`freshOtherCount`).
`BonsaiProof/ROM/JointPotential.lean` adds the potential of a proper class to the potential of
another event.

**Constant.** `1 * q * ε`.
-/

open OracleSpec OracleComp ENNReal

namespace BonsaiProof.ROM

/-! ## Points sampled during a run -/

section Fresh

variable {ι Ω : Type} {spec : OracleSpec ι} [DecidableEq ι] [∀ t, SampleableType (spec.Range t)]

/-- A run extends the cache and logs only points that were not cached at its start: every entry
of the final log is an entry of the initial log or names a point that the initial cache does not
hold. -/
theorem mem_log_of_mem_support_run {α : Type} (oa : OracleComp (unifSpec + ownedSpec Ω spec) α)
    {s : OwnedCache Ω spec} {z : α × OwnedCache Ω spec}
    (hz : z ∈ support ((simulateQ (ownedRomImpl Ω spec) oa).run s)) :
    ∀ e ∈ z.2.log, e ∈ s.log ∨ s.cache e.2 = none :=
  (OracleComp.simulateQ_run_preservesInv (ownedRomImpl Ω spec)
    (fun s' => s.cache ≤ s'.cache ∧ ∀ e ∈ s'.log, e ∈ s.log ∨ s.cache e.2 = none)
    (fun t s' hs' z hz => by
      rcases step_cases t s' hz with h | ⟨o, x, u, -, hx, h⟩ <;> rw [h]
      · exact hs'
      · refine ⟨hs'.1.trans (QueryCache.le_cacheQuery _ hx), fun e he => ?_⟩
        rcases List.mem_cons.mp he with rfl | he
        · refine .inr ?_
          cases hsx : s.cache x with
          | none => rfl
          | some v => rw [hs'.1 hsx] at hx; cases hx
        · exact hs'.2 e he) oa s ⟨le_rfl, fun e he => .inl he⟩ z hz).2

end Fresh

/-! ## Fresh hits -/

section FreshHit

variable {ι Ω : Type} {spec : OracleSpec ι} (honest : Ω → Bool)

/-- **A fresh hit.** In the state `s`, some point that the cache of `s₀` does not hold is logged
with a non-honest owner, and its answer satisfies `hit`. When `s` is reached from `s₀`, the point
was sampled after `s₀` by a query with a non-honest owner. -/
def FreshHit (s₀ : OwnedCache Ω spec) (hit : (t : ι) → spec.Range t → Prop)
    (s : OwnedCache Ω spec) : Prop :=
  ∃ e ∈ s.log, honest e.1 = false ∧ s₀.cache e.2 = none ∧ ∃ u, s.cache e.2 = some u ∧ hit e.2 u

/-- The number of entries with non-honest owners at points that the cache of `s₀` does not
hold. -/
def freshOtherCount (s₀ s : OwnedCache Ω spec) : ℕ :=
  s.log.countP fun e => !honest e.1 && (s₀.cache e.2).isNone

/-- The number of entries with non-honest owners at points of the class `cls` that the cache of
`s₀` does not hold. -/
def freshClassCount (cls : ι → Bool) (s₀ s : OwnedCache Ω spec) : ℕ :=
  s.log.countP fun e => !honest e.1 && (s₀.cache e.2).isNone && cls e.2

/-- The bad event of the potential argument: the log names a point that is not cached, or there
is a fresh hit. -/
def FreshBad (s₀ : OwnedCache Ω spec) (hit : (t : ι) → spec.Range t → Prop)
    (s : OwnedCache Ω spec) : Prop :=
  ¬ s.Logged ∨ FreshHit honest s₀ hit s

variable {honest} {cls : ι → Bool} {s₀ s : OwnedCache Ω spec}
  {hit : (t : ι) → spec.Range t → Prop}

/-- A state whose logged points are cached has no entry at a point that its own cache does not
hold. -/
theorem freshOtherCount_self (hs₀ : s₀.Logged) : freshOtherCount honest s₀ s₀ = 0 := by
  refine List.countP_eq_zero.mpr fun e he => ?_
  obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp (hs₀ e he)
  simp [hu]

variable (honest cls) in
/-- The fresh samples of non-honest owners at class points are among the samples of non-honest
owners at class points. -/
theorem freshClassCount_le (s₀ s : OwnedCache Ω spec) :
    freshClassCount honest cls s₀ s ≤ s.log.countP fun e => !honest e.1 && cls e.2 :=
  List.countP_mono_left fun e _ h => by
    simp only [Bool.and_eq_true] at h ⊢
    exact ⟨h.1.1, h.2⟩

variable (honest cls) in
/-- The fresh samples of non-honest owners at class points are among the fresh samples of
non-honest owners. -/
theorem freshClassCount_le_freshOtherCount (s₀ s : OwnedCache Ω spec) :
    freshClassCount honest cls s₀ s ≤ freshOtherCount honest s₀ s :=
  List.countP_mono_left fun e _ h => by
    simp only [Bool.and_eq_true] at h ⊢
    exact h.1

/-- A state whose logged points are cached has no entry at a class point that its own cache does
not hold. -/
theorem freshClassCount_self (hs₀ : s₀.Logged) : freshClassCount honest cls s₀ s₀ = 0 :=
  Nat.eq_zero_of_le_zero
    ((freshClassCount_le_freshOtherCount honest cls s₀ s₀).trans_eq (freshOtherCount_self hs₀))

theorem not_freshBad_self (hs₀ : s₀.Logged) : ¬ FreshBad honest s₀ hit s₀ := by
  rintro (h | ⟨e, he, -, hnone, -⟩)
  · exact h hs₀
  · simpa [hnone] using hs₀ e he

variable [DecidableEq ι] {o : Ω} {x : ι}

variable (honest s₀) in
theorem freshOtherCount_record (u : spec.Range x) :
    freshOtherCount honest s₀ (s.record o x u) =
      freshOtherCount honest s₀ s + if (!honest o && (s₀.cache x).isNone) = true then 1 else 0 := by
  change List.countP _ ((o, x) :: s.log) = _
  rw [List.countP_cons, freshOtherCount]

variable (honest cls s₀) in
theorem freshClassCount_record (u : spec.Range x) :
    freshClassCount honest cls s₀ (s.record o x u) =
      freshClassCount honest cls s₀ s +
        if (!honest o && (s₀.cache x).isNone && cls x) = true then 1 else 0 := by
  change List.countP _ ((o, x) :: s.log) = _
  rw [List.countP_cons, freshClassCount]

/-- A fresh hit after one fresh sample, from a state without one, is at the new entry. -/
theorem freshHit_record (hs : s.Logged) (hx : s.cache x = none)
    (hclean : ¬ FreshHit honest s₀ hit s) {u : spec.Range x}
    (h : FreshHit honest s₀ hit (s.record o x u)) :
    honest o = false ∧ s₀.cache x = none ∧ hit x u := by
  obtain ⟨e, he, hn, hnone, v, hv, hhit⟩ := h
  rcases List.mem_cons.mp he with rfl | he
  · have huv : v = u := by simpa [OwnedCache.record] using hv.symm
    exact ⟨hn, hnone, huv ▸ hhit⟩
  · rw [record_cache_of_mem hs hx u he] at hv
    exact absurd ⟨e, he, hn, hnone, v, hv, hhit⟩ hclean

variable [∀ t, SampleableType (spec.Range t)] {ε : ℝ≥0∞}

/-- **The potential of fresh hits, charged at class points.** Let a uniform answer at any point
satisfy `hit` with probability at most `ε`, and let `hit` hold only at points of the class `cls`.
Then `ε` times the number of fresh samples of non-honest owners at class points is a potential
for a fresh hit. -/
theorem credit_freshHit
    (hε : ∀ t, Pr{let u ← ($ᵗ spec.Range t : ProbComp (spec.Range t))}[hit t u] ≤ ε)
    (hcls : ∀ t u, hit t u → cls t = true) (s₀ : OwnedCache Ω spec) :
    Credit (ownedRomImpl Ω spec) (FreshBad honest s₀ hit)
      (fun s => ε * freshClassCount honest cls s₀ s) where
  mono t s z hz := by
    rcases step_cases t s hz with h | ⟨o, x, u, -, -, h⟩
    · rw [h]
    · rw [h, freshClassCount_record]
      exact mul_le_mul_right (Nat.cast_le.mpr (Nat.le_add_right _ _)) ε
  step t s hs := by
    have hlog : s.Logged := by_contra fun h => hs (.inl h)
    have hclean : ¬ FreshHit honest s₀ hit s := fun h => hs (.inr h)
    have hsame : (∀ z ∈ support ((ownedRomImpl Ω spec t).run s), z.2 = s) →
        ∃ w, Pr{let z ← (ownedRomImpl Ω spec t).run s}[FreshBad honest s₀ hit z.2] ≤ w ∧
          ∀ z ∈ support ((ownedRomImpl Ω spec t).run s),
            w + ε * freshClassCount honest cls s₀ s ≤
              ε * freshClassCount honest cls s₀ z.2 := fun h =>
      ⟨0, (prEvent_eq_zero_of_forall_mem_support _ _ fun z hz => by rw [h z hz]; exact hs).le,
        fun z hz => by rw [h z hz, zero_add]⟩
    rcases t with n | ⟨o, x⟩
    · refine hsame fun z hz => ?_
      rw [ownedRomImpl_run_inl, support_map] at hz
      obtain ⟨_, -, rfl⟩ := hz
      rfl
    cases hx : s.cache x with
    | some u =>
      refine hsame fun z hz => ?_
      rw [ownedRomImpl_run_of_some o hx, support_pure, Set.mem_singleton_iff] at hz
      rw [hz]
    | none =>
      rw [ownedRomImpl_run_of_none o hx]
      simp only [prEvent_map, support_map, Set.mem_image, forall_exists_index, and_imp,
        forall_apply_eq_imp_iff₂]
      have hbad : ∀ u, FreshBad honest s₀ hit (s.record o x u) →
          honest o = false ∧ s₀.cache x = none ∧ hit x u := fun u h =>
        freshHit_record hlog hx hclean (h.resolve_left (not_not_intro (logged_record hlog u)))
      by_cases hc : (!honest o && (s₀.cache x).isNone && cls x) = true
      · refine ⟨ε, (prEvent_mono_of_support _ _ _ fun u _ h => (hbad u h).2.2).trans (hε x),
          fun u _ => ?_⟩
        rw [freshClassCount_record, ite_eq_left hc, Nat.cast_add, Nat.cast_one, mul_add, mul_one,
          add_comm]
      · refine ⟨0, (prEvent_eq_zero_of_forall_mem_support _ _ fun u _ h => hc ?_).le,
          fun u _ => ?_⟩
        · obtain ⟨ho, hnone, hh⟩ := hbad u h
          simp [ho, hnone, hcls x u hh]
        · rw [freshClassCount_record, ite_eq_right hc, zero_add, add_zero]

variable (honest) in
/-- **Counting.** A run that makes at most `q` hash queries with non-honest owners adds at most
`q` entries with non-honest owners. -/
theorem freshOtherCount_le_of_mem_support_run {α : Type}
    {oa : OracleComp (unifSpec + ownedSpec Ω spec) α} {q : ℕ}
    (hq : IsQueryBoundP oa (IsOtherQuery honest) q) (s₀ s : OwnedCache Ω spec)
    {z : α × OwnedCache Ω spec} (hz : z ∈ support ((simulateQ (ownedRomImpl Ω spec) oa).run s)) :
    freshOtherCount honest s₀ z.2 ≤ freshOtherCount honest s₀ s + q := by
  refine IsQueryBoundP.cost_le_of_mem_support_run_simulateQ (freshOtherCount honest s₀)
    (fun t _ s z hz => ?_) (fun t ht s z hz => ?_) hq s z hz
  · rcases step_cases t s hz with h | ⟨o, x, u, -, -, h⟩
    · rw [h]; exact Nat.le_succ _
    · rw [h, freshOtherCount_record]
      split <;> omega
  · rcases step_cases t s hz with h | ⟨o, x, u, rfl, -, h⟩
    · rw [h]
    · have ho : honest o = true := by simpa [IsOtherQuery] using ht
      rw [h, freshOtherCount_record, ho]
      rfl

/-- **Fresh hits.** Let a uniform answer at any point satisfy `hit` with probability at most `ε`.
Run a computation that makes at most `q` hash queries with non-honest owners, from a state `s₀`
whose logged points are cached. The probability that at the end some point sampled during the run
by a query with a non-honest owner has an answer that satisfies `hit` is at most `q * ε`. The
predicate `hit` is fixed before the run; it may depend on `s₀`. -/
theorem prEvent_freshHit_le
    (hε : ∀ t, Pr{let u ← ($ᵗ spec.Range t : ProbComp (spec.Range t))}[hit t u] ≤ ε)
    {α : Type} (oa : OracleComp (unifSpec + ownedSpec Ω spec) α) {q : ℕ}
    (hq : IsQueryBoundP oa (IsOtherQuery honest) q) (hs₀ : s₀.Logged) :
    Pr{let z ← (simulateQ (ownedRomImpl Ω spec) oa).run s₀}[FreshHit honest s₀ hit z.2] ≤
      q * ε := by
  calc _ ≤ Pr{let z ← (simulateQ (ownedRomImpl Ω spec) oa).run s₀}[
        FreshBad honest s₀ hit z.2] := prEvent_mono_of_support _ _ _ fun z _ h => .inr h
    _ ≤ ∑' z, Pr{let u ← (simulateQ (ownedRomImpl Ω spec) oa).run s₀}[u = z] *
          (ε * freshClassCount honest (fun _ => true) s₀ z.2) :=
        (credit_freshHit hε (fun _ _ _ => rfl) s₀).prEvent_le oa s₀ (not_freshBad_self hs₀)
    _ ≤ q * ε := tsum_prEvent_mul_le_of_forall_mem_support _ fun z hz => by
        rw [mul_comm]
        refine mul_le_mul_left (Nat.cast_le.mpr ?_) ε
        have h := freshOtherCount_le_of_mem_support_run honest hq s₀ s₀ hz
        rw [freshOtherCount_self hs₀, zero_add] at h
        exact (freshClassCount_le_freshOtherCount honest _ s₀ z.2).trans h

end FreshHit

/-! ## Designated targets -/

section Target

variable {ι Ω W T : Type} {spec : OracleSpec ι} (honest : Ω → Bool) (tw : ι → Option W)
  (tag : (t : ι) → spec.Range t → T)

/-- **A hit of a designated target.** `tgt` gives at most one target tag for each tweak. In the
state `s`, some point with a tweak that the cache of `s₀` does not hold is logged with a
non-honest owner, and the tag of its answer is the target of its tweak. -/
def TargetHit (tgt : W → Option T) (s₀ s : OwnedCache Ω spec) : Prop :=
  FreshHit honest s₀ (fun t u => ∃ w, tw t = some w ∧ tgt w = some (tag t u)) s

variable {honest tw tag} [DecidableEq ι] [∀ t, SampleableType (spec.Range t)] {ε : ℝ≥0∞}

omit [DecidableEq ι] in
/-- The tag of a uniform answer is the target of the tweak of its point with probability at most
`ε`. -/
theorem prEvent_target_le
    (hunif : ∀ t, (tw t).isSome = true → ∀ v : T,
      Pr{let u ← ($ᵗ spec.Range t : ProbComp (spec.Range t))}[tag t u = v] ≤ ε)
    (tgt : W → Option T) (t : ι) :
    Pr{let u ← ($ᵗ spec.Range t : ProbComp (spec.Range t))}[
      ∃ w, tw t = some w ∧ tgt w = some (tag t u)] ≤ ε := by
  cases htw : tw t with
  | none => simp
  | some w =>
    cases htgt : tgt w with
    | none => simp [htgt]
    | some v =>
      refine (prEvent_mono_of_support _ _ (fun u => tag t u = v) fun u _ h => ?_).trans
        (hunif t (by simp [htw]) v)
      obtain ⟨w', hw', h⟩ := h
      obtain rfl : w = w' := Option.some.inj hw'
      rw [htgt] at h
      exact (Option.some.inj h).symm

/-- **Designated targets.** Let the tag of a fresh answer take each value with probability at most
`ε`, at every point that has a tweak, and let `tgt` give at most one target tag for each tweak.
Run a computation that makes at most `q` hash queries with non-honest owners, from a state `s₀`
whose logged points are cached. The probability that a query with a non-honest owner samples,
during the run, an answer whose tag is the target of the tweak of its point is at most `q * ε`.
The targets are fixed before the run; they may depend on `s₀`. -/
theorem prEvent_targetHit_le
    (hunif : ∀ t, (tw t).isSome = true → ∀ v : T,
      Pr{let u ← ($ᵗ spec.Range t : ProbComp (spec.Range t))}[tag t u = v] ≤ ε)
    (tgt : W → Option T) {α : Type} (oa : OracleComp (unifSpec + ownedSpec Ω spec) α) {q : ℕ}
    (hq : IsQueryBoundP oa (IsOtherQuery honest) q) {s₀ : OwnedCache Ω spec} (hs₀ : s₀.Logged) :
    Pr{let z ← (simulateQ (ownedRomImpl Ω spec) oa).run s₀}[
      TargetHit honest tw tag tgt s₀ z.2] ≤ q * ε :=
  prEvent_freshHit_le (prEvent_target_le hunif tgt) oa hq hs₀

/-- **Targets designated after a first phase.** Run `oa` and then `ob` on its result, from a
state `s₀` whose logged points are cached, where `ob` makes at most `q` hash queries with
non-honest owners. Let the targets `tgt x s₁` be a function of the result `x` of `oa` and of the
state `s₁` that `oa` reaches. If the event `E` of the final result and state implies a hit of
these targets by a point sampled after `s₁`, then `E` has probability at most `q * ε`. -/
theorem prEvent_bind_targetHit_le
    (hunif : ∀ t, (tw t).isSome = true → ∀ v : T,
      Pr{let u ← ($ᵗ spec.Range t : ProbComp (spec.Range t))}[tag t u = v] ≤ ε)
    {α β : Type} (oa : OracleComp (unifSpec + ownedSpec Ω spec) α)
    (ob : α → OracleComp (unifSpec + ownedSpec Ω spec) β) {q : ℕ}
    (hq : ∀ x, IsQueryBoundP (ob x) (IsOtherQuery honest) q) {s₀ : OwnedCache Ω spec}
    (hs₀ : s₀.Logged) (tgt : α → OwnedCache Ω spec → W → Option T)
    (E : β × OwnedCache Ω spec → Prop)
    (hE : ∀ y ∈ support ((simulateQ (ownedRomImpl Ω spec) oa).run s₀),
      ∀ z ∈ support ((simulateQ (ownedRomImpl Ω spec) (ob y.1)).run y.2),
        E z → TargetHit honest tw tag (tgt y.1 y.2) y.2 z.2) :
    Pr{let z ← (simulateQ (ownedRomImpl Ω spec) (oa >>= ob)).run s₀}[E z] ≤ q * ε := by
  rw [simulateQ_bind, StateT.run_bind]
  refine prEvent_bind_le_of_forall_le_of_support _ _ _ fun y hy => ?_
  exact (prEvent_mono_of_support _ _ _ fun z hz h => hE y hy z hz h).trans
    (prEvent_targetHit_le hunif (tgt y.1 y.2) (ob y.1) (hq y.1)
      (logged_of_mem_support_run oa hs₀ hy))

end Target

end BonsaiProof.ROM
