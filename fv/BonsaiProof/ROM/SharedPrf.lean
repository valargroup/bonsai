import BonsaiProof.ROM.SharedRegular
import BonsaiProof.ROM.PrfCost

/-!
# Shared budget: the query keyed by SK.prf

The target hits and the guessed or accepted randomizers of `BonsaiProof/ROM/SharedBudget.lean` and
`BonsaiProof/ROM/SharedRegular.lean`, and the event that a hash query of the adversary or of the
final verification is keyed by SK.prf, bounded together: every such query is charged once.

**Headlines.** For an adversary of cost at most `q`, in the run of the direct finish with a query
log (`directRunQ`):

- `prEvent_targetWin_or_guess_or_prf_le`, custody keys: the probability that the adversary's
  output shows a collision of F, H or T, a digit-hash collision or the preimage of a derived
  sibling, or that a randomizer is guessed, or that a logged query is keyed by SK.prf, is at most
  `q / 2^160 + q / 2^320`.
- `prEvent_targetWin_or_badAt_or_prf_le`, regular keys, `q + 2^32 < 2^160`: the same with the
  accepted randomizers (`Coverage.BadAt`) in place of the guessed ones, with the bound
  `q / (2^160 - (q + 2^32)) + q / 2^320`.

`BonsaiProof/ROM/SharedAssembly.lean` has `q / 2^160`, respectively
`q / (2^160 - (q + 2^32))`, for the events without the query keyed by SK.prf and
`q / 2^160 + q / 2^320` for that query.

A query keyed by SK.prf is a point of BLAKE2b with the 20-byte key SK.prf, under any
personalization: the randomizer PRF and the derivation of a sibling use the same key with two
personalizations, and the event counts both and every other input.

**Proof.** The probability of a query keyed by SK.prf comes from the sampling of SK.prf, not from
an answer of the random oracle, so it is no increment of a potential of the run. It is bounded in
the oblivious run for SK.prf, where the key is independent of the query log
(`BonsaiProof/ROM/PrfCost.lean`). The potentials of the run are moved there:

1. *Stopping.* The run is stopped at the first query keyed by `K` or by SK.prf (`stopAt`,
   `BonsaiProof/ROM/Stopped.lean`). An event of the run without such a query is an event of the
   stopped run (`prEvent_and_not_le_stopAt`), and a potential of the random oracle is a potential
   of the stopped one (`Credit.extendState`, `Credit.stopAt`).
2. *Counting on the query log.* At the end of the stopped run, the charged samples of a potential
   are entries of the query log at unkeyed points before the stopping query (`stopAt_count_inv`,
   `stopped_facts`). A point with a target, a point of the first digest stage and a point of the
   digest D are unkeyed (`unkeyed_of_jointTarget`, `unkeyed_of_iArgs`, `unkeyed_of_isRole_D`).
   The pairs of a guessed randomizer of a custody key are counted with the invariants of a run
   that the stopped run begins (`exists_run_of_stopAt`, `custody_count_le`).
3. *Unstopping.* The number of entries of a class before the stopping query has the same law in
   the stopped run and in the run (`map_run_stopAt_evalDistEq`,
   `prEvent_suffixQ_and_not_stop_le`).
4. *The cost of the log.* With 1 for a stopping query keyed by SK.prf, the bound is the
   expectation of `prfCost` (`prEvent_or_key20_and_not_key40_le`), which
   `tsum_prfCost_directRunL_le` bounds by `q` times the rate. The query keyed by `K` costs
   `q / 2^320` (`prEvent_keyQueried_le`; `prEvent_directRunQ_or_prf_le`).

**Regular keys.** The bound of the accepted randomizers (`Coverage.prEvent_badAt_le_tsum`) is no
potential of the handler: it holds for every computation in the place of the adversary. It is
applied to the stopped adversary `stopComp`, the adversary until its first query keyed by `K` or
by SK.prf. An event of the adversary's stage without such a query is an event of the stage of the
stopped adversary (`prEvent_advRunQ_and_not_stop_le`), and the query log of the stopped adversary
has the law of the query log of the adversary before the stopping query
(`map_advRunQ_stopComp_evalDistEq`). `prEvent_suffixQ_badAt_and_not_stop_le` is the bound, and
`prEvent_suffixQ_regular_le` adds the target hits: the two classes of charged entries, unkeyed
points that are not message-dependent and points of the digest D, are disjoint.
-/

open OracleSpec OracleComp ENNReal

namespace BonsaiProof.ROM

open BonsaiSpec.Scheme BonsaiSpec.Security.Oracle BonsaiSpec.Security.Games BonsaiProof.Scheme
  BonsaiProof.StandardModel BonsaiProof.ROM.Coverage

attribute [local irreducible] allPositions

/-! ## Credits under a passive extension and under stopping -/

section Credit

variable {ι σ : Type} {spec : OracleSpec ι} {so : QueryImpl spec (StateT σ ProbComp)}
  {P : σ → Prop} {Φ : σ → ℝ≥0∞}

/-- A potential of a handler is a potential of the handler with a passive auxiliary state. -/
theorem Credit.extendState {Q : Type} (h : Credit so P Φ)
    (aux : (t : spec.Domain) → σ → spec.Range t → σ → Q → Q) :
    Credit (so.extendState aux) (fun st => P st.1) (fun st => Φ st.1) where
  mono t st z hz := by
    rw [QueryImpl.mem_support_extendState_run_iff] at hz
    exact h.mono t st.1 (z.1, z.2.1) hz.1
  step t st hst := by
    obtain ⟨w, hw, hΦ⟩ := h.step t st.1 hst
    refine ⟨w, ?_, fun z hz => ?_⟩
    · simp only [QueryImpl.extendState_apply, prEvent_norm]
      exact hw
    · rw [QueryImpl.mem_support_extendState_run_iff] at hz
      exact hΦ (z.1, z.2.1) hz.1

/-- A potential of a handler is a potential of the stopped handler. -/
theorem Credit.stopAt [∀ t, Inhabited (spec.Range t)] (h : Credit so P Φ) (B : σ → Prop) :
    Credit (stopAt so B) P Φ where
  mono t s z hz := by
    by_cases hs : B s
    · rw [stopAt_run_of so B hs, support_pure, Set.mem_singleton_iff] at hz
      rw [hz]
    · rw [stopAt_run_of_not so B hs] at hz
      exact h.mono t s z hz
  step t s hP := by
    by_cases hs : B s
    · refine ⟨0, ?_, fun z hz => ?_⟩
      · rw [stopAt_run_of so B hs]
        exact (prEvent_eq_zero_of_forall_mem_support _ _ fun z hz => by
          rw [support_pure, Set.mem_singleton_iff] at hz
          rw [hz]
          exact hP).le
      · rw [stopAt_run_of so B hs, support_pure, Set.mem_singleton_iff] at hz
        rw [hz, zero_add]
    · rw [stopAt_run_of_not so B hs]
      exact h.step t s hP

end Credit

/-! ## Keyed points have no target and are no points of the first digest stage -/

section Keyed

open BonsaiProof.Scheme.Encodings in
/-- A keyed point decodes to a seed derivation, a derived sibling or a randomizer. -/
theorem role_of_decode_keyed {p : Point} (hp : unkeyed p = false) {c : Call}
    (h : Encodings.decode p = some c) :
    Encodings.role c = .seed ∨ Encodings.role c = .sibling ∨ Encodings.role c = .randomizer := by
  cases p with
  | blake2s person i => cases hp
  | blake2b person i => cases hp
  | blake2bKey40 K person i =>
    simp only [Encodings.decode] at h
    split at h
    · refine Returns.run
        (Q := fun c => role c = .seed ∨ role c = .sibling ∨ role c = .randomizer) ?_ h
      unfold parseSeed
      repeat (first | exact returns_pure (by simp [role]) | refine returns_bind fun _ => ?_)
    · cases h
  | blake2bKey20 prf person i =>
    simp only [Encodings.decode] at h
    split at h
    · refine Returns.run
        (Q := fun c => role c = .seed ∨ role c = .sibling ∨ role c = .randomizer) ?_ h
      unfold parseRandomizer
      repeat (first | exact returns_pure (by simp [role]) | refine returns_bind fun _ => ?_)
    · split at h
      · refine Returns.run
          (Q := fun c => role c = .seed ∨ role c = .sibling ∨ role c = .randomizer) ?_ h
        unfold parseSibling
        repeat (first | exact returns_pure (by simp [role]) | refine returns_bind fun _ => ?_)
      · cases h

/-- A point that decodes to a call that is no seed derivation, derived sibling or randomizer is
unkeyed. -/
theorem unkeyed_of_decode {p : Point} {c : Call} (h : Encodings.decode p = some c)
    (hr : ¬ (Encodings.role c = .seed ∨ Encodings.role c = .sibling ∨
      Encodings.role c = .randomizer)) : unkeyed p = true := by
  cases hu : unkeyed p with
  | true => rfl
  | false => exact absurd (role_of_decode_keyed hu h) hr

variable {S : Node} {p : Point}

/-- A point of a call of F, H or T is unkeyed. -/
theorem unkeyed_of_callTweak (h : (callTweak S p).isSome = true) : unkeyed p = true := by
  cases hu : unkeyed p with
  | true => rfl
  | false =>
    cases hdec : Encodings.decode p with
    | none => simp [callTweak, hdec] at h
    | some c =>
      have hr := role_of_decode_keyed hu hdec
      cases c <;> simp_all [callTweak, Encodings.role]

/-- A point of the first digest stage is unkeyed. -/
theorem unkeyed_of_iArgs {a : Node × Bytes} (h : Coverage.iArgs p = some a) :
    unkeyed p = true := by
  cases hu : unkeyed p with
  | true => rfl
  | false =>
    unfold Coverage.iArgs at h
    split at h
    · rename_i hd
      have hr := role_of_decode_keyed hu hd
      simp [Encodings.role] at hr
    · cases h

/-- A point of the digest D is unkeyed. -/
theorem unkeyed_of_isRole_D (h : Coverage.isRole .D p = true) : unkeyed p = true := by
  cases hu : unkeyed p with
  | true => rfl
  | false =>
    have hr := Coverage.pointRole_of_isRole h
    unfold pointRole at hr
    cases hdec : Encodings.decode p with
    | none =>
      rw [hdec] at hr
      cases hr
    | some c =>
      rw [hdec] at hr
      have hc := role_of_decode_keyed hu hdec
      simp only [Option.map_some, Option.some.injEq] at hr
      simp [hr] at hc

/-- A point with a joint target is unkeyed. -/
theorem unkeyed_of_jointTarget {sk : SecretKey} {s₁ : OwnedCache Owner hashSpec} {v : Node}
    (h : Shared.jointTarget sk s₁ p = some v) : unkeyed p = true := by
  cases hd : Digit.digitTweak p with
  | some w =>
    unfold Digit.digitTweak at hd
    split at hd
    · rename_i hdec
      exact unkeyed_of_decode hdec (by simp [Encodings.role])
    · cases hd
  | none =>
    cases hh : Sibling.hTweak p with
    | some w =>
      unfold Sibling.hTweak at hh
      split at hh
      · rename_i hdec
        exact unkeyed_of_decode hdec (by simp [Encodings.role])
      · cases hh
    | none =>
      rw [Shared.jointTarget_of_coll hd (by rw [hh]; rfl)] at h
      refine unkeyed_of_callTweak (S := sk.S) ?_
      unfold Shared.collTarget at h
      cases hc : callTweak sk.S p with
      | none =>
        rw [hc] at h
        cases h
      | some w => rfl

end Keyed

/-! ## The random oracle with owners and a query log, stopped -/

/-- A default answer to every query of the instrumented experiment. -/
instance instInhabitedOwnedGameRange : ∀ t : ownedGameSpec.Domain,
    Inhabited (ownedGameSpec.Range t)
  | .inl n => ⟨(0 : Fin (n + 1))⟩
  | .inr (_, p) => ⟨zeroOut p⟩

/-- The query log holds a point keyed by `K` or by `prf`. -/
def QStop (K : Vector UInt8 40) (prf : Node) (st : OwnedCache Owner hashSpec × List Point) :
    Prop :=
  st.2.any (isStopPt K prf) = true

/-- The number of entries with `p` of a query log before its first entry keyed by `K` or
`prf`. -/
def stoppedCount (K : Vector UInt8 40) (prf : Node) (p : Point → Bool) (l : List Point) : ℕ :=
  (stoppedLog (isStopPt K prf) l).countP p

/-- The number of logged points with `p` and a non-honest owner. -/
def otherAt (p : Point → Bool) (s : OwnedCache Owner hashSpec) : ℕ :=
  s.log.countP fun e => !Owner.honest e.1 && p e.2

/-- The query log after a query: a hash query extends it by `qlogStep`. -/
def qlogOf (t : ownedGameSpec.Domain) (l : List Point) : List Point :=
  match t with
  | .inl _ => l
  | .inr (o, x) => qlogStep o x l

section Steps

variable {K : Vector UInt8 40} {prf : Node}

/-- One step of the random oracle with owners and a query log: a step of the random oracle with
owners, and the log extended by `qlogStep` at a hash query. -/
theorem ownedQlogImpl_run_step (t : ownedGameSpec.Domain)
    (st : OwnedCache Owner hashSpec × List Point)
    {z : ownedGameSpec.Range t × OwnedCache Owner hashSpec × List Point}
    (hz : z ∈ support ((ownedQlogImpl t).run st)) :
    (z.1, z.2.1) ∈ support ((ownedRomImpl Owner hashSpec t).run st.1) ∧
      z.2.2 = qlogOf t st.2 := by
  rw [ownedQlogImpl, QueryImpl.mem_support_extendState_run_iff] at hz
  rcases t with n | ⟨o, x⟩ <;> exact hz

/-- One step only prepends to the query log. -/
theorem qlog_append_of_step (t : ownedGameSpec.Domain)
    (st : OwnedCache Owner hashSpec × List Point)
    {z : ownedGameSpec.Range t × OwnedCache Owner hashSpec × List Point}
    (hz : z ∈ support ((ownedQlogImpl t).run st)) : ∃ ext, z.2.2 = ext ++ st.2 := by
  obtain ⟨-, hl⟩ := ownedQlogImpl_run_step t st hz
  rcases t with n | ⟨o, x⟩
  · exact ⟨[], hl⟩
  · rw [hl, qlogOf, qlogStep]
    split
    · exact ⟨[], rfl⟩
    · exact ⟨[x], rfl⟩

/-- A run only prepends to the query log. -/
theorem qlog_append_of_run {α : Type} (oa : OracleComp ownedGameSpec α)
    (st : OwnedCache Owner hashSpec × List Point) :
    ∀ z ∈ support ((simulateQ ownedQlogImpl oa).run st), ∃ ext, z.2.2 = ext ++ st.2 :=
  OracleComp.simulateQ_run_preservesInv ownedQlogImpl (fun st' => ∃ ext, st'.2 = ext ++ st.2)
    (fun t st' hst' z hz => by
      obtain ⟨ext, he⟩ := hst'
      obtain ⟨ext', he'⟩ := qlog_append_of_step t st' hz
      exact ⟨ext' ++ ext, by rw [he', he, List.append_assoc]⟩) oa st ⟨[], rfl⟩

/-- The result and the state without the query log are a run against the random oracle with
owners. -/
theorem mem_support_run_of_qlog {α : Type} {oa : OracleComp ownedGameSpec α}
    {st : OwnedCache Owner hashSpec × List Point}
    {z : α × OwnedCache Owner hashSpec × List Point}
    (hz : z ∈ support ((simulateQ ownedQlogImpl oa).run st)) :
    (z.1, z.2.1) ∈ support ((simulateQ (ownedRomImpl Owner hashSpec) oa).run st.1) := by
  rw [← map_run_ownedQlogImpl oa st.1 st.2, support_map]
  exact ⟨z, hz, rfl⟩

/-- One step only prepends to the log of owners. -/
theorem log_suffix_of_step (t : ownedGameSpec.Domain)
    (st : OwnedCache Owner hashSpec × List Point)
    {z : ownedGameSpec.Range t × OwnedCache Owner hashSpec × List Point}
    (hz : z ∈ support ((ownedQlogImpl t).run st)) : st.1.log <:+ z.2.1.log := by
  obtain ⟨hz, -⟩ := ownedQlogImpl_run_step t st hz
  rcases step_cases _ _ hz with h | ⟨o, x, u, -, -, h⟩
  · dsimp only at h
    rw [h]
  · dsimp only at h
    rw [h]
    exact List.suffix_cons _ _

/-- A log with a stopping point keeps it, and keeps its number of entries with `p` before it,
when it is extended. -/
theorem qstop_append {l : List Point} (hl : l.any (isStopPt K prf) = true) (p : Point → Bool)
    (ext : List Point) :
    (ext ++ l).any (isStopPt K prf) = true ∧
      stoppedCount K prf p (ext ++ l) = stoppedCount K prf p l := by
  refine ⟨by rw [List.any_append, hl, Bool.or_true], ?_⟩
  unfold stoppedCount
  rw [stoppedLog_append_of_any hl]

/-- The entries with `p` before the first stopping point stay when the log is extended. -/
theorem stoppedCount_le_append (K : Vector UInt8 40) (prf : Node) (p : Point → Bool)
    (l ext : List Point) :
    stoppedCount K prf p l ≤ stoppedCount K prf p (ext ++ l) := by
  cases hl : l.any (isStopPt K prf) with
  | true => exact le_of_eq (qstop_append hl p ext).2.symm
  | false =>
    unfold stoppedCount
    rw [stoppedLog_of_not_any hl]
    have hsuf : l <:+ stoppedLog (isStopPt K prf) (ext ++ l) := by
      induction ext with
      | nil => rw [List.nil_append, stoppedLog_of_not_any hl]
      | cons t ext ih =>
        rw [List.cons_append, stoppedLog_cons]
        split
        · exact ih
        · exact (List.suffix_append ext l).trans (List.suffix_cons _ _)
    exact hsuf.sublist.countP_le

/-- A state with a stopping point in its query log keeps it, and keeps its number of entries
with `p` before it, under one step. -/
theorem qstop_step (p : Point → Bool) (t : ownedGameSpec.Domain)
    (st : OwnedCache Owner hashSpec × List Point) (hst : QStop K prf st)
    {z : ownedGameSpec.Range t × OwnedCache Owner hashSpec × List Point}
    (hz : z ∈ support ((ownedQlogImpl t).run st)) :
    QStop K prf z.2 ∧ stoppedCount K prf p z.2.2 = stoppedCount K prf p st.2 := by
  obtain ⟨ext, he⟩ := qlog_append_of_step t st hz
  unfold QStop
  rw [he]
  exact qstop_append hst p ext

/-- The random oracle with owners and a query log keeps a stopping point in its log. -/
theorem preservesInv_qstop (K : Vector UInt8 40) (prf : Node) :
    QueryImpl.PreservesInv ownedQlogImpl (QStop K prf) :=
  fun t st hst _ hz => (qstop_step unkeyed t st hst hz).1

/-- A stopping point is keyed. -/
theorem unkeyed_of_isStopPt {x : Point} (h : isStopPt K prf x = true) : unkeyed x = false := by
  cases x <;> simp_all [isStopPt, unkeyed]

/-- **One step adds no more logged points of a class with a non-honest owner than entries of
the class to the query log.** -/
theorem otherAt_step (p : Point → Bool) (t : ownedGameSpec.Domain)
    (st : OwnedCache Owner hashSpec × List Point)
    {z : ownedGameSpec.Range t × OwnedCache Owner hashSpec × List Point}
    (hz : z ∈ support ((ownedQlogImpl t).run st)) :
    otherAt p z.2.1 + st.2.countP p ≤ otherAt p st.1 + z.2.2.countP p := by
  obtain ⟨hz1, hz2⟩ := ownedQlogImpl_run_step t st hz
  rw [hz2]
  rcases t with n | ⟨o, x⟩
  · rcases step_cases _ _ hz1 with h | ⟨_, _, _, ht, -, -⟩
    · dsimp only at h
      rw [h, qlogOf]
    · cases ht
  · have hcount : otherAt p z.2.1 ≤
        otherAt p st.1 + if (!Owner.honest o && p x) = true then 1 else 0 := by
      rcases step_cases _ _ hz1 with h | ⟨o', x', u, ht, -, h⟩
      · dsimp only at h
        rw [h]
        exact Nat.le_add_right _ _
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Sum.inr.inj ht)
        dsimp only at h
        rw [h]
        change List.countP _ ((o, x) :: st.1.log) ≤ _
        rw [List.countP_cons]
        exact le_rfl
    rw [qlogOf]
    cases ho : Owner.honest o with
    | true =>
      rw [qlogStep_of_honest ho]
      rw [ho] at hcount
      simp only [Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
        Nat.add_zero] at hcount
      exact Nat.add_le_add_right hcount _
    | false =>
      rw [qlogStep_of_not_honest ho, List.countP_cons]
      rw [ho] at hcount
      simp only [Bool.not_false, Bool.true_and] at hcount
      omega

/-- The logged points of a class with a non-honest owner are entries of the query log. -/
theorem preservesInv_otherAt (p : Point → Bool) :
    QueryImpl.PreservesInv ownedQlogImpl fun st => otherAt p st.1 ≤ st.2.countP p := by
  intro t st hst z hz
  have h := otherAt_step p t st hz
  omega

/-- **The charged samples are entries of the query log before the stopping point.** For a class
`p` without stopping points: under the stopped handler, the number of logged points with `p` and
a non-honest owner stays at most the number of entries with `p` of the query log before its
first stopping point. -/
theorem stopAt_count_inv (K : Vector UInt8 40) (prf : Node) {p : Point → Bool}
    (hp : ∀ x, isStopPt K prf x = true → p x = false) :
    QueryImpl.PreservesInv (stopAt ownedQlogImpl (QStop K prf))
      fun st => otherAt p st.1 ≤ stoppedCount K prf p st.2 := by
  intro t st hst z hz
  by_cases hs : QStop K prf st
  · rw [stopAt_run_of _ _ hs, support_pure, Set.mem_singleton_iff] at hz
    rw [hz]
    exact hst
  rw [stopAt_run_of_not _ _ hs] at hz
  have hstep := otherAt_step p t st hz
  obtain ⟨-, hz2⟩ := ownedQlogImpl_run_step t st hz
  have hl : st.2.any (isStopPt K prf) = false := by
    simpa [QStop] using hs
  unfold stoppedCount at hst ⊢
  rw [stoppedLog_of_not_any hl] at hst
  cases hany : z.2.2.any (isStopPt K prf) with
  | false =>
    rw [stoppedLog_of_not_any hany]
    omega
  | true =>
    rcases t with n | ⟨o, x⟩
    · rw [hz2, qlogOf, hl] at hany
      cases hany
    · rw [hz2, qlogOf] at hany hstep ⊢
      cases ho : Owner.honest o with
      | true =>
        rw [qlogStep_of_honest ho, hl] at hany
        cases hany
      | false =>
        rw [qlogStep_of_not_honest ho] at hany hstep ⊢
        have hx : isStopPt K prf x = true := by
          simpa [hl] using hany
        rw [stoppedLog_cons, ite_eq_left hany, stoppedLog_of_not_any hl]
        rw [List.countP_cons, hp x hx] at hstep
        simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hstep
        omega

end Steps

/-! ## The rest of the run, with a query log -/

section Suffix

variable {mode : Mode} {A : Adversary} {q qs : ℕ}
  {y : (Vector UInt8 40 × Node × SecretKey) × OwnedCache Owner hashSpec}

/-- The run of the direct finish from the adversary on, with the points of the hash queries with
a non-honest owner logged, newest first. -/
def directSuffixQ (A : Adversary)
    (y : (Vector UInt8 40 × Node × SecretKey) × OwnedCache Owner hashSpec) :
    ProbComp (Transcript × OwnedCache Owner hashSpec × List Point) :=
  (simulateQ ownedQlogImpl (instrumentedSuffix A (fun _ => pure ()) y.1)).run (y.2, [])

/-- The transcript and the state without the query log are a run of the rest. -/
theorem mem_support_directSuffix_of_directSuffixQ
    {z : Transcript × OwnedCache Owner hashSpec × List Point}
    (hz : z ∈ support (directSuffixQ A y)) : (z.1, z.2.1) ∈ support (directSuffix A y) :=
  mem_support_run_of_qlog hz

/-- The key material of the transcript is that at the end of the phase before the adversary. -/
theorem key_of_mem_support_directSuffixQ (hy : y ∈ support (directPrefix mode))
    {z : Transcript × OwnedCache Owner hashSpec × List Point}
    (hz : z ∈ support (directSuffixQ A y)) :
    z.1.K = y.1.1 ∧ z.1.S = y.1.2.2.S ∧ z.1.sk = y.1.2.2 := by
  obtain ⟨-, -, hK, hS, hsk, -⟩ :=
    directSuffix_run (mem_support_directSuffix_of_directSuffixQ hz)
  exact ⟨hK, hS.trans (directPrefix_facts hy).S_mode.1.symm, hsk⟩

/-- A computation with at most `n` hash queries of non-honest owners adds at most `n` points to
the query log. -/
theorem length_qlog_le_of_mem_support {α : Type} {oa : OracleComp ownedGameSpec α} {n : ℕ}
    (hq : IsQueryBoundP oa (IsOtherQuery Owner.honest) n)
    (st : OwnedCache Owner hashSpec × List Point) :
    ∀ z ∈ support ((simulateQ ownedQlogImpl oa).run st), z.2.2.length ≤ st.2.length + n := by
  refine IsQueryBoundP.cost_le_of_mem_support_run_simulateQ
    (fun st : OwnedCache Owner hashSpec × List Point => st.2.length)
    (fun t _ s z hz => ?_) (fun t ht s z hz => ?_) hq st
  · rw [(ownedQlogImpl_run_step t s hz).2]
    rcases t with n | ⟨o, x⟩
    · exact Nat.le_succ _
    · simp only [qlogOf, qlogStep]
      split <;> simp
  · rw [(ownedQlogImpl_run_step t s hz).2]
    rcases t with n | ⟨o, x⟩
    · exact le_rfl
    · have ho : o.honest = true := by simpa [IsOtherQuery] using ht
      simp [qlogOf, qlogStep, ho]

/-- A computation without hash queries of non-honest owners leaves the query log. -/
theorem qlog_eq_of_honest {α : Type} {oa : OracleComp ownedGameSpec α}
    (hq : IsQueryBoundP oa (IsOtherQuery Owner.honest) 0)
    (st : OwnedCache Owner hashSpec × List Point) :
    ∀ z ∈ support ((simulateQ ownedQlogImpl oa).run st), z.2.2 = st.2 := by
  intro z hz
  obtain ⟨ext, he⟩ := qlog_append_of_run oa st z hz
  have hlen := length_qlog_le_of_mem_support hq st z hz
  rw [he, List.length_append] at hlen
  rw [he, List.eq_nil_of_length_eq_zero (by omega : ext.length = 0), List.nil_append]

/-- The run with a query log is its part before the adversary followed by the rest. -/
theorem directRunQ_eq_bind (mode : Mode) (A : Adversary) :
    directRunQ mode A =
      (simulateQ ownedQlogImpl (instrumentedPrefix mode directPre)).run (OwnedCache.empty, [])
        >>= fun y' =>
          (simulateQ ownedQlogImpl (instrumentedSuffix A (fun _ => pure ()) y'.1)).run y'.2 := by
  unfold directRunQ directExp
  rw [instrumented_eq_prefix_bind, simulateQ_bind, StateT.run_bind]

/-- At the end of the phase before the adversary the query log is empty, and the key material
and the state are those of `directPrefix`. -/
theorem prefixQ_facts
    {y' : (Vector UInt8 40 × Node × SecretKey) × OwnedCache Owner hashSpec × List Point}
    (hy' : y' ∈ support ((simulateQ ownedQlogImpl (instrumentedPrefix mode directPre)).run
      (OwnedCache.empty, []))) :
    y'.2.2 = [] ∧ (y'.1, y'.2.1) ∈ support (directPrefix mode) := by
  refine ⟨?_, ?_⟩
  · exact qlog_eq_of_honest (isQueryBoundP_instrumentedPrefix mode directPre)
      (OwnedCache.empty, []) y' hy'
  · rw [directPrefix, ← map_run_ownedQlogImpl _ _ [], support_map]
    exact ⟨y', hy', rfl⟩

/-- **An event bounded by an expectation after the phase before the adversary.** A bound of an
event by an expectation that holds on the rest of the run, from every state at the end of the
phase, holds on the run with a query log. -/
theorem prEvent_directRunQ_le_tsum_of_suffix
    {E : Transcript × OwnedCache Owner hashSpec × List Point → Prop}
    {φ : Transcript × OwnedCache Owner hashSpec × List Point → ℝ≥0∞}
    (h : ∀ y ∈ support (directPrefix mode), Pr{let z ← directSuffixQ A y}[E z] ≤
      ∑' z, Pr{let u ← directSuffixQ A y}[u = z] * φ z) :
    Pr{let z ← directRunQ mode A}[E z] ≤ ∑' z, Pr{let u ← directRunQ mode A}[u = z] * φ z := by
  rw [directRunQ_eq_bind]
  refine prEvent_bind_le_tsum_bind _ _ _ _ fun y' hy' => ?_
  obtain ⟨hnil, hy⟩ := prefixQ_facts hy'
  have e : y'.2 = (y'.2.1, []) := by rw [← hnil]
  have := h _ hy
  unfold directSuffixQ at this
  rwa [e]

/-- **An event of the run without a stopping query, bounded by a potential.** Let `Φ` be a
potential of the random oracle with owners for the event `P`, which does not hold at the end of
the phase before the adversary, and let `Φ` be at most `ε` times the number of entries with `p`
of the query log before its first stopping point at the end of every stopped run. Then the
probability that the rest of the run ends with `P` and without a stopping query is at most the
expectation of `ε` times that number at the end of the run. -/
theorem prEvent_suffixQ_and_not_stop_le (K : Vector UInt8 40) (prf : Node) (p : Point → Bool)
    {P : OwnedCache Owner hashSpec → Prop} {Φ : OwnedCache Owner hashSpec → ℝ≥0∞}
    (hc : Credit (ownedRomImpl Owner hashSpec) P Φ) (hP : ¬ P y.2) {ε : ℝ≥0∞}
    (hΦ : ∀ z' ∈ support ((simulateQ (stopAt ownedQlogImpl (QStop K prf))
        (instrumentedSuffix A (fun _ => pure ()) y.1)).run (y.2, [])),
      Φ z'.2.1 ≤ ε * (stoppedCount K prf p z'.2.2 : ℕ)) :
    Pr{let z ← directSuffixQ A y}[P z.2.1 ∧ ¬ QStop K prf z.2] ≤
      ∑' z, Pr{let u ← directSuffixQ A y}[u = z] * (ε * (stoppedCount K prf p z.2.2 : ℕ)) := by
  have hc' : Credit (stopAt ownedQlogImpl (QStop K prf)) (fun st => P st.1)
      (fun st => Φ st.1) := (hc.extendState _).stopAt _
  calc Pr{let z ← directSuffixQ A y}[P z.2.1 ∧ ¬ QStop K prf z.2]
      ≤ Pr{let z ← (simulateQ (stopAt ownedQlogImpl (QStop K prf))
          (instrumentedSuffix A (fun _ => pure ()) y.1)).run (y.2, [])}[P z.2.1] :=
        prEvent_and_not_le_stopAt ownedQlogImpl (QStop K prf) (preservesInv_qstop K prf) _ _
          fun z => P z.2.1
    _ ≤ ∑' z, Pr{let u ← (simulateQ (stopAt ownedQlogImpl (QStop K prf))
          (instrumentedSuffix A (fun _ => pure ()) y.1)).run (y.2, [])}[u = z] * Φ z.2.1 :=
        hc'.prEvent_le _ (y.2, []) hP
    _ ≤ ∑' z, Pr{let u ← (simulateQ (stopAt ownedQlogImpl (QStop K prf))
          (instrumentedSuffix A (fun _ => pure ()) y.1)).run (y.2, [])}[u = z] *
            (ε * (stoppedCount K prf p z.2.2 : ℕ)) :=
        tsum_prEvent_mul_le_tsum_of_support _ hΦ
    _ = _ := tsum_prEvent_mul_congr_of_evalDistEq
        (map_run_stopAt_evalDistEq ownedQlogImpl (QStop K prf)
          (fun st => stoppedCount K prf p st.2)
          (fun t s hs z hz => qstop_step p t s hs hz) _ _) fun n => ε * (n : ℕ)

/-- **The end of a stopped run.** At the end of a stopped run from a state at the end of the
phase before the adversary, for a class `p` without stopping points: the logged points with `p`
and a non-honest owner are at most the entries with `p` of the query log before its first
stopping point, and the log of owners is the older part of the log of owners at the end of some
run. -/
theorem stopped_facts (K : Vector UInt8 40) (prf : Node) {p : Point → Bool}
    (hp : ∀ x, isStopPt K prf x = true → p x = false) (hy : y ∈ support (directPrefix mode))
    {z' : Transcript × OwnedCache Owner hashSpec × List Point}
    (hz' : z' ∈ support ((simulateQ (stopAt ownedQlogImpl (QStop K prf))
      (instrumentedSuffix A (fun _ => pure ()) y.1)).run (y.2, []))) :
    otherAt p z'.2.1 ≤ stoppedCount K prf p z'.2.2 ∧
      ∃ z ∈ support (directSuffixQ A y), z'.2.1.log <:+ z.2.1.log := by
  refine ⟨?_, ?_⟩
  · refine OracleComp.simulateQ_run_preservesInv _ _ (stopAt_count_inv K prf hp) _ (y.2, []) ?_
      z' hz'
    have h0 : otherAt p y.2 = 0 := Nat.le_zero.mp (le_trans
      (List.countP_mono_left fun e _ h => by
        simp only [Bool.and_eq_true] at h
        exact h.1) (le_of_eq (directPrefix_facts hy).count))
    rw [h0]
    exact Nat.zero_le _
  · exact exists_run_of_stopAt ownedQlogImpl (QStop K prf)
      (fun st' st => st'.1.log <:+ st.1.log) (fun _ => List.suffix_refl _)
      (fun _ _ _ h₁ h₂ => h₁.trans h₂) (fun t s z hz => log_suffix_of_step t s hz) _ _ z' hz'

/-- **From the potentials of the run to the cost of the query log.** If an event without a
stopping query is bounded by the expectation of `ε` times the number of unkeyed entries of the
query log before its first stopping point, then the event or a query keyed by `prf`, without a
query keyed by `K`, is bounded by the expected cost of the query log. -/
theorem prEvent_or_key20_and_not_key40_le (K : Vector UInt8 40) (prf : Node) {ε : ℝ≥0∞}
    (X : ProbComp (Transcript × OwnedCache Owner hashSpec × List Point))
    {E : Transcript × OwnedCache Owner hashSpec × List Point → Prop}
    (h : Pr{let z ← X}[E z ∧ ¬ QStop K prf z.2] ≤
      ∑' z, Pr{let u ← X}[u = z] * (ε * (stoppedCount K prf unkeyed z.2.2 : ℕ))) :
    Pr{let z ← X}[(E z ∨ SecretQueried key20Class prf z.2.2) ∧
        ¬ SecretQueried key40Class K z.2.2] ≤
      ∑' z, Pr{let u ← X}[u = z] * prfCost ε K prf z.2.2 := by
  classical
  calc _ ≤ Pr{let z ← X}[(E z ∧ ¬ QStop K prf z.2) ∨
          firstStop (isStopPt K prf) isKey20 z.2.2 = true] := by
        refine prEvent_mono _ _ _ fun z hz => ?_
        obtain ⟨hE, h40⟩ := hz
        by_cases h20 : SecretQueried key20Class prf z.2.2
        · exact .inr (firstStop_of_secretQueried h20 h40)
        · refine .inl ⟨hE.resolve_right h20, fun hstop => ?_⟩
          rcases (any_isStopPt_iff K prf z.2.2).mp hstop with h | h
          · exact h40 h
          · exact h20 h
    _ ≤ _ := (prEvent_or_le _ _ _).trans (add_le_add h (le_of_eq (prEvent_eq_tsum_indicator X _)))
    _ = _ := by
        rw [← tsum_add]
        exact tsum_congr fun z => (mul_add _ _ _).symm

/-- **From the rest of the run to the run.** Let `E` be an event of the run with a query log
such that, from every state at the end of the phase before the adversary, the probability of
`E` or a query keyed by SK.prf, without a query keyed by `K`, is at most the expected cost of the
query log with `ε ≥ 2^-160`. Then for an adversary of cost at most `q` the probability of `E` or
a query keyed by SK.prf is at most `q * ε + q / 2^320`. -/
theorem prEvent_directRunQ_or_prf_le (hA : A.QueryBound q qs) (mode : Mode) {ε : ℝ≥0∞}
    (hε : 1 / 2 ^ 160 ≤ ε) {E : Transcript × OwnedCache Owner hashSpec × List Point → Prop}
    (h : ∀ y ∈ support (directPrefix mode), Pr{let z ← directSuffixQ A y}[
        (E z ∨ SecretQueried key20Class y.1.2.2.skPrf z.2.2) ∧
          ¬ SecretQueried key40Class y.1.1 z.2.2] ≤
      ∑' z, Pr{let u ← directSuffixQ A y}[u = z] * prfCost ε y.1.1 y.1.2.2.skPrf z.2.2) :
    Pr{let z ← directRunQ mode A}[
        E z ∨ ∃ person input, Point.blake2bKey20 z.1.sk.skPrf person input ∈ z.2.2] ≤
      q * ε + q / 2 ^ 320 := by
  classical
  have hK := prEvent_keyQueried_le hA mode
  have hcost : ∑' z, Pr{let u ← directRunQ mode A}[u = z] *
      prfCost ε z.1.K z.1.sk.skPrf z.2.2 ≤ q * ε := by
    have h := tsum_prfCost_directRunL_le hA mode hε
    rw [← map_directRunQ_log, tsum_prEvent_map_mul] at h
    exact h
  have hmain : Pr{let z ← directRunQ mode A}[
      (E z ∨ SecretQueried key20Class z.1.sk.skPrf z.2.2) ∧
        ¬ SecretQueried key40Class z.1.K z.2.2] ≤
      ∑' z, Pr{let u ← directRunQ mode A}[u = z] * prfCost ε z.1.K z.1.sk.skPrf z.2.2 := by
    refine prEvent_directRunQ_le_tsum_of_suffix fun y hy => ?_
    refine (prEvent_mono_of_support _ _ _ fun z hz hE => ?_).trans
      ((h y hy).trans (le_of_eq (tsum_congr fun z => ?_)))
    · obtain ⟨hK, -, hsk⟩ := key_of_mem_support_directSuffixQ hy hz
      rw [hK, hsk] at hE
      exact hE
    · by_cases hz : z ∈ support (directSuffixQ A y)
      · obtain ⟨hK, -, hsk⟩ := key_of_mem_support_directSuffixQ hy hz
        rw [hK, hsk]
      · simp [prEvent_eq_zero_of_not_mem_support _ hz]
  refine (prEvent_mono _ _ _ fun z hz => ?_).trans
    ((prEvent_or_le _ _ _).trans (add_le_add (hmain.trans hcost) hK))
  by_cases h40 : SecretQueried key40Class z.1.K z.2.2
  · exact .inr ((secretQueried_key40_iff _ _).mp h40)
  · exact .inl ⟨hz.imp id (secretQueried_key20_iff _ _).mpr, h40⟩

end Suffix

/-! ## Custody keys -/

section Custody

variable {A : Adversary} {q qs : ℕ}
  {y : (Vector UInt8 40 × Node × SecretKey) × OwnedCache Owner hashSpec}

/-- **The charged samples of a custody key are logged unkeyed points.** In the older part `s'`
of the log of owners of a run of a custody key: the fresh samples of non-honest owners at unkeyed
points that are not message-dependent, and the pairs of a randomizer point and an older point of
the first digest stage, are together at most the logged unkeyed points with a non-honest
owner. -/
theorem custody_count_le (hy : y ∈ support (directPrefix .custody))
    {z : Transcript × OwnedCache Owner hashSpec × List Point}
    (hz : z ∈ support (directSuffixQ A y)) {s' : OwnedCache Owner hashSpec}
    (hs' : s'.log <:+ z.2.1.log) :
    freshClassCount Owner.honest (fun t => !isMsgPoint t && unkeyed t) y.2 s' +
      pairCount Coverage.linkG s'.log ≤ otherAt unkeyed s' := by
  have hzs := mem_support_directSuffix_of_directSuffixQ hz
  have hzd := mem_support_directRun hy hzs
  obtain ⟨hs, hinv, hF⟩ := Coverage.run_facts hzd
  rw [sk_of_mem_support_directSuffix hzs] at hinv
  have hpair : pairCount Coverage.linkG s'.log ≤
      s'.log.countP fun e => !Owner.honest e.1 && (isMsgPoint e.2 && unkeyed e.2) := by
    refine pairCount_le_of_unique _ (fun e e' h => ?_) s'.log
      (List.Nodup.sublist hs'.sublist hs.nodup_log) fun e₁ h₁ e₂ h₂ e' hl₁ hl₂ => ?_
    · obtain ⟨-, h2, -, M, R, -, hi⟩ := Coverage.linkG_spec h
      simp [h2, Shared.isMsgPoint_of_iArgs hi, unkeyed_of_iArgs hi]
    · obtain ⟨ho₁, -, -, M₁, R₁, hr₁, hi₁⟩ := Coverage.linkG_spec hl₁
      obtain ⟨ho₂, -, -, M₂, R₂, hr₂, hi₂⟩ := Coverage.linkG_spec hl₂
      obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj (hi₁.symm.trans hi₂))
      exact (Coverage.randPt_of_randMsg (o := e₁.1) (p := e₁.2) hinv hF (hs'.subset h₁) ho₁
        hr₁).trans (Coverage.randPt_of_randMsg (o := e₂.1) (p := e₂.2) hinv hF (hs'.subset h₂)
          ho₂ hr₂).symm
  refine (add_le_add (freshClassCount_le Owner.honest _ y.2 s') hpair).trans
    (countP_add_countP_le s'.log _ _ (fun e => !Owner.honest e.1 && unkeyed e.2)
      (fun e _ h => ?_) (fun e _ h => ?_) fun e _ h h' => ?_)
  · simp only [Bool.and_eq_true] at h ⊢
    exact ⟨h.1, h.2.2⟩
  · simp only [Bool.and_eq_true] at h ⊢
    exact ⟨h.1, h.2.2⟩
  · simp only [Bool.and_eq_true, Bool.not_eq_true'] at h h'
    rw [h.2.1] at h'
    exact absurd h'.2.1 (by simp)

/-- **The rest of the run of a custody key.** From a state at the end of the phase before the
adversary: the probability of a hit of the joint target, a guessed randomizer or a query keyed by
SK.prf, without a query keyed by `K`, is at most the expected cost of the query log. -/
theorem prEvent_suffixQ_custody_le (hy : y ∈ support (directPrefix .custody)) :
    Pr{let z ← directSuffixQ A y}[
        ((FreshHit Owner.honest y.2 (Shared.JointHit y.1.2.2 y.2) z.2.1 ∨
            PairHit Coverage.linkG Coverage.hitG z.2.1) ∨
          SecretQueried key20Class y.1.2.2.skPrf z.2.2) ∧
        ¬ SecretQueried key40Class y.1.1 z.2.2] ≤
      ∑' z, Pr{let u ← directSuffixQ A y}[u = z] *
        prfCost (1 / 2 ^ 160) y.1.1 y.1.2.2.skPrf z.2.2 := by
  have hp := directPrefix_facts hy
  have hcredit := (credit_freshHit (honest := Owner.honest)
    (cls := fun t => !isMsgPoint t && unkeyed t) (ε := 1 / 2 ^ 160)
    (hit := Shared.JointHit y.1.2.2 y.2) (Shared.prEvent_jointHit_le _ _)
    (fun t u h => by simp [h.1, unkeyed_of_jointTarget h.2]) y.2).or
      (credit_pair Coverage.hitG_le)
  have h0 : ¬ (FreshBad Owner.honest y.2 (Shared.JointHit y.1.2.2 y.2) y.2 ∨
      PairBad Coverage.linkG Coverage.hitG y.2) := by
    rintro (h | h | h)
    · exact not_freshBad_self hp.logged h
    · exact h hp.logged
    · exact Shared.not_guess_prefix hy h
  have hstop := prEvent_suffixQ_and_not_stop_le (A := A) y.1.1 y.1.2.2.skPrf unkeyed hcredit h0
    (ε := 1 / 2 ^ 160) fun z' hz' => by
      obtain ⟨hcount, z, hz, hsuf⟩ :=
        stopped_facts y.1.1 y.1.2.2.skPrf (fun _ => unkeyed_of_isStopPt) hy hz'
      rw [← mul_add, ← Nat.cast_add]
      exact mul_le_mul_right (Nat.cast_le.mpr ((custody_count_le hy hz hsuf).trans hcount)) _
  refine (prEvent_mono _ _ _ fun z hz => ?_).trans
    (prEvent_or_key20_and_not_key40_le y.1.1 y.1.2.2.skPrf (directSuffixQ A y) hstop)
  exact ⟨hz.1.imp (Or.imp .inr .inr) id, hz.2⟩

/-- **The target hits, the guessed randomizers and the query keyed by SK.prf of a custody key, on
one budget.** For an adversary of cost at most `q`, in the run of the direct finish of a custody
key with a query log: the probability that the adversary's output shows a collision of F, H or T,
a digit-hash collision or the preimage of a derived sibling, or that a randomizer is guessed, or
that a hash query of the adversary or of the final verification is keyed by SK.prf, is at most
`q / 2^160 + q / 2^320`. The second summand is the loss of the hop for `K`. -/
theorem prEvent_targetWin_or_guess_or_prf_le (hA : A.QueryBound q qs) :
    Pr{let z ← directRunQ .custody A}[
        ((CollisionWin (z.1, z.2.1) ∨ ResidualWin .digitCollision (z.1, z.2.1) ∨
            ResidualWin .siblingPreimage (z.1, z.2.1)) ∨
          PairHit Coverage.linkG Coverage.hitG z.2.1) ∨
        ∃ person input, Point.blake2bKey20 z.1.sk.skPrf person input ∈ z.2.2] ≤
      q / 2 ^ 160 + q / 2 ^ 320 := by
  have h := prEvent_directRunQ_or_prf_le hA .custody (ε := 1 / 2 ^ 160) le_rfl
    (E := fun z => (CollisionWin (z.1, z.2.1) ∨ ResidualWin .digitCollision (z.1, z.2.1) ∨
        ResidualWin .siblingPreimage (z.1, z.2.1)) ∨
      PairHit Coverage.linkG Coverage.hitG z.2.1) fun y hy => by
    refine (prEvent_mono_of_support _ _ _ fun z hz hE => ?_).trans
      (prEvent_suffixQ_custody_le hy)
    exact ⟨hE.1.imp (Or.imp (Shared.freshHit_of_targetWin hy
      (mem_support_directSuffix_of_directSuffixQ hz)) id) id, hE.2⟩
  rwa [mul_one_div] at h

end Custody

/-! ## The adversary's stage with a query log, and a stopped adversary -/

section Stage

variable {α : Type}

/-- The adversary's stage against the random oracle with owners and a query log, from the state
`st`. -/
noncomputable abbrev advRunQ (sk : SecretKey) (oa : OracleComp (gameSpec + signSpec) α)
    (st : OwnedCache Owner hashSpec × List Point) :
    ProbComp ((α × QueryLog signSpec) × OwnedCache Owner hashSpec × List Point) :=
  (simulateQ ownedQlogImpl
    (runWithLoggedOracle (ownedSigningOracle sk) (simulateQ advTagImpl oa))).run st

/-- Dropping the query log gives the adversary's stage against the random oracle with owners. -/
theorem map_advRunQ (sk : SecretKey) (oa : OracleComp (gameSpec + signSpec) α)
    (s : OwnedCache Owner hashSpec) (l : List Point) :
    Prod.map id Prod.fst <$> advRunQ sk oa (s, l) = advRun sk oa s :=
  map_run_ownedQlogImpl _ _ _

theorem advRunQ_pure (sk : SecretKey) (a : α) (st : OwnedCache Owner hashSpec × List Point) :
    advRunQ sk (pure a : OracleComp (gameSpec + signSpec) α) st = pure ((a, []), st) := by
  simp [advRunQ, runWithLoggedOracle_def]

/-- An ambient query of the adversary, then the rest. -/
theorem advRunQ_ambient (sk : SecretKey) (t : gameSpec.Domain) (t' : ownedGameSpec.Domain)
    (cast : ownedGameSpec.Range t' → gameSpec.Range t)
    (ht : advTagImpl (.inl t) = cast <$> liftM ((ownedGameSpec + signSpec).query (.inl t')))
    (k : gameSpec.Range t → OracleComp (gameSpec + signSpec) α)
    (st : OwnedCache Owner hashSpec × List Point) :
    advRunQ sk (liftM ((gameSpec + signSpec).query (.inl t)) >>= k) st =
      (ownedQlogImpl t').run st >>= fun z => advRunQ sk (k (cast z.1)) z.2 := by
  unfold advRunQ
  rw [simulateQ_bind, simulateQ_spec_query, ht, runWithLoggedOracle_def, simulateQ_bind,
    simulateQ_map, simulateQ_spec_query]
  simp [QueryImpl.passthrough_add, runWithLoggedOracle_def]

/-- A signing query of the adversary, then the rest. -/
theorem advRunQ_sign (sk : SecretKey) (query : Bytes × Bytes)
    (k : Except SignError Bytes → OracleComp (gameSpec + signSpec) α)
    (st : OwnedCache Owner hashSpec × List Point) :
    advRunQ sk (liftM ((gameSpec + signSpec).query (.inr query)) >>= k) st =
      (simulateQ ownedQlogImpl (ownedSigningOracle sk query)).run st >>= fun z =>
        (fun z' => ((z'.1.1, ⟨query, z.1⟩ :: z'.1.2), z'.2)) <$> advRunQ sk (k z.1) z.2 := by
  unfold advRunQ
  rw [simulateQ_bind, simulateQ_spec_query,
    show advTagImpl (.inr query) = liftM ((ownedGameSpec + signSpec).query (.inr query)) from rfl,
    runWithLoggedOracle_def, simulateQ_bind, simulateQ_spec_query]
  simp [QueryImpl.passthrough_add, runWithLoggedOracle_def]

/-- A hash query of the adversary at a point with `bad`. -/
def isBadQuery (bad : Point → Bool) : (gameSpec + signSpec).Domain → Bool
  | .inl (.inr p) => bad p
  | _ => false

/-- **The stopped adversary.** The computation `oa` until its first hash query at a point with
`bad`; instead of that query it returns `d`. -/
def stopComp (bad : Point → Bool) (d : α) (oa : OracleComp (gameSpec + signSpec) α) :
    OracleComp (gameSpec + signSpec) α :=
  OracleComp.construct (C := fun _ => OracleComp (gameSpec + signSpec) α) pure
    (fun t _ r => if isBadQuery bad t = true then pure d
      else liftM ((gameSpec + signSpec).query t) >>= r) oa

variable {bad : Point → Bool} {d : α}

theorem stopComp_pure (a : α) :
    stopComp bad d (pure a : OracleComp (gameSpec + signSpec) α) = pure a := rfl

theorem stopComp_query_bind (t : (gameSpec + signSpec).Domain)
    (k : (gameSpec + signSpec).Range t → OracleComp (gameSpec + signSpec) α) :
    stopComp bad d (liftM ((gameSpec + signSpec).query t) >>= k) =
      if isBadQuery bad t = true then pure d
      else liftM ((gameSpec + signSpec).query t) >>= fun u => stopComp bad d (k u) := rfl

/-- The stopped adversary makes no more queries of any kind than the adversary. -/
theorem isQueryBoundP_stopComp {P : (gameSpec + signSpec).Domain → Prop} [DecidablePred P]
    {oa : OracleComp (gameSpec + signSpec) α} {n : ℕ} (h : IsQueryBoundP oa P n) :
    IsQueryBoundP (stopComp bad d oa) P n := by
  induction oa using OracleComp.inductionOn generalizing n with
  | pure a => exact isQueryBoundP_pure _ _ _
  | query_bind t k ih =>
    rw [stopComp_query_bind]
    split
    · exact isQueryBoundP_pure _ _ _
    · rw [isQueryBoundP_query_bind_iff] at h ⊢
      exact ⟨h.1, fun u => ih u (h.2 u)⟩

variable {K : Vector UInt8 40} {prf : Node}

/-- A bad hash query is a query of the adversary at a stopping point. -/
theorem exists_of_isBadQuery {t : (gameSpec + signSpec).Domain}
    (h : isBadQuery (isStopPt K prf) t = true) :
    ∃ p, t = .inl (.inr p) ∧ isStopPt K prf p = true := by
  rcases t with (n | p) | M
  · cases h
  · exact ⟨p, rfl, h⟩
  · cases h

/-- After a query of the adversary at a stopping point, the query log holds a stopping point
before which it has the entries that it had. -/
theorem qstop_of_bad_query (sk : SecretKey) {p : Point} (hp : isStopPt K prf p = true)
    (k : gameSpec.Range (.inr p) → OracleComp (gameSpec + signSpec) α)
    {st : OwnedCache Owner hashSpec × List Point} (hst : st.2.any (isStopPt K prf) = false) :
    ∀ a ∈ support (advRunQ sk (liftM ((gameSpec + signSpec).query (.inl (.inr p))) >>= k) st),
      QStop K prf a.2 ∧ stoppedLog (isStopPt K prf) a.2.2 = st.2 := by
  intro a ha
  rw [advRunQ_ambient sk (.inr p) (.inr (.adversary, p)) id (by simp [advTagImpl])] at ha
  obtain ⟨z, hz, ha⟩ := (mem_support_bind_iff _ _ _).mp ha
  obtain ⟨-, hl⟩ := ownedQlogImpl_run_step _ _ hz
  have hl' : z.2.2 = p :: st.2 := by
    rw [hl, qlogOf, qlogStep_of_not_honest rfl]
  have hany : z.2.2.any (isStopPt K prf) = true := by
    rw [hl']
    simp [hp]
  obtain ⟨ext, he⟩ := qlog_append_of_run _ z.2 a ha
  refine ⟨?_, ?_⟩
  · unfold QStop
    rw [he, List.any_append, hany, Bool.or_true]
  · rw [he, stoppedLog_append_of_any hany, hl', stoppedLog_cons, ite_eq_left (by simp [hp]),
      stoppedLog_of_not_any hst]

/-- **An event of the stage without a stopping query is an event of the stage of the stopped
adversary.** -/
theorem prEvent_advRunQ_and_not_stop_le (sk : SecretKey) (d : α)
    (oa : OracleComp (gameSpec + signSpec) α) (st : OwnedCache Owner hashSpec × List Point)
    (hst : st.2.any (isStopPt K prf) = false)
    (E : (α × QueryLog signSpec) × OwnedCache Owner hashSpec × List Point → Prop) :
    Pr{let a ← advRunQ sk oa st}[E a ∧ ¬ QStop K prf a.2] ≤
      Pr{let a ← advRunQ sk (stopComp (isStopPt K prf) d oa) st}[E a] := by
  induction oa using OracleComp.inductionOn generalizing st E with
  | pure a =>
    rw [stopComp_pure]
    exact prEvent_mono _ _ _ fun _ h => h.1
  | query_bind t k ih =>
    rw [stopComp_query_bind]
    by_cases hb : isBadQuery (isStopPt K prf) t = true
    · obtain ⟨p, rfl, hp⟩ := exists_of_isBadQuery hb
      exact (prEvent_eq_zero_of_forall_mem_support _ _ fun a ha hE =>
        hE.2 (qstop_of_bad_query sk hp k hst a ha).1).le.trans zero_le
    · rw [ite_eq_right hb]
      rcases t with (n | p) | query
      · rw [advRunQ_ambient sk (.inl n) (.inl n) id (by simp [advTagImpl]),
          advRunQ_ambient sk (.inl n) (.inl n) id (by simp [advTagImpl])]
        refine prEvent_bind_le_bind _ _ _ _ _ fun z hz => ih _ _ ?_ _
        rw [(ownedQlogImpl_run_step _ _ hz).2, qlogOf]
        exact hst
      · rw [advRunQ_ambient sk (.inr p) (.inr (.adversary, p)) id (by simp [advTagImpl]),
          advRunQ_ambient sk (.inr p) (.inr (.adversary, p)) id (by simp [advTagImpl])]
        refine prEvent_bind_le_bind _ _ _ _ _ fun z hz => ih _ _ ?_ _
        rw [(ownedQlogImpl_run_step _ _ hz).2, qlogOf, qlogStep_of_not_honest rfl]
        have hp : isStopPt K prf p = false := by simpa [isBadQuery] using hb
        simp [hp, hst]
      · rw [advRunQ_sign, advRunQ_sign]
        refine prEvent_bind_le_bind _ _ _ _ _ fun z hz => ?_
        rw [prEvent_map, prEvent_map]
        refine ih _ _ ?_ _
        rw [qlog_eq_of_honest (isQueryBoundP_tagged_of_honest Owner.honest (o := .sign) rfl
          (signingOracle sk query)) st z hz]
        exact hst

/-- **The query log of the stopped adversary** has the law of the query log of the adversary
before its first stopping point, at the end of the stage. -/
theorem map_advRunQ_stopComp_evalDistEq {β : Type} (sk : SecretKey) (d : α)
    (f : List Point → β) (oa : OracleComp (gameSpec + signSpec) α)
    (st : OwnedCache Owner hashSpec × List Point) (hst : st.2.any (isStopPt K prf) = false) :
    (fun a => f a.2.2) <$> advRunQ sk (stopComp (isStopPt K prf) d oa) st =ᵈ
      (fun a => f (stoppedLog (isStopPt K prf) a.2.2)) <$> advRunQ sk oa st := by
  induction oa using OracleComp.inductionOn generalizing st with
  | pure a =>
    rw [stopComp_pure, advRunQ_pure, map_pure, map_pure, stoppedLog_of_not_any hst]
  | query_bind t k ih =>
    rw [stopComp_query_bind]
    by_cases hb : isBadQuery (isStopPt K prf) t = true
    · obtain ⟨p, rfl, hp⟩ := exists_of_isBadQuery hb
      rw [ite_eq_left hb, advRunQ_pure, map_pure]
      refine EvalDistEq.symm ?_
      have hmap : (fun a => f (stoppedLog (isStopPt K prf) a.2.2)) <$>
          advRunQ sk (liftM ((gameSpec + signSpec).query (.inl (.inr p))) >>= k) st =ᵈ
          (fun _ => f st.2) <$>
            advRunQ sk (liftM ((gameSpec + signSpec).query (.inl (.inr p))) >>= k) st := by
        rw [map_eq_bind_pure_comp, map_eq_bind_pure_comp]
        exact OracleComp.EvalDistEq.bind_congr_of_support _ fun a ha => by
          simp [(qstop_of_bad_query sk hp k hst a ha).2]
      exact hmap.trans (OracleComp.EvalDistEq.map_const _ _)
    · rw [ite_eq_right hb]
      rcases t with (n | p) | query
      · rw [advRunQ_ambient sk (.inl n) (.inl n) id (by simp [advTagImpl]),
          advRunQ_ambient sk (.inl n) (.inl n) id (by simp [advTagImpl]), map_bind, map_bind]
        refine OracleComp.EvalDistEq.bind_congr_of_support _ fun z hz => ih _ _ ?_
        rw [(ownedQlogImpl_run_step _ _ hz).2, qlogOf]
        exact hst
      · rw [advRunQ_ambient sk (.inr p) (.inr (.adversary, p)) id (by simp [advTagImpl]),
          advRunQ_ambient sk (.inr p) (.inr (.adversary, p)) id (by simp [advTagImpl]),
          map_bind, map_bind]
        refine OracleComp.EvalDistEq.bind_congr_of_support _ fun z hz => ih _ _ ?_
        rw [(ownedQlogImpl_run_step _ _ hz).2, qlogOf, qlogStep_of_not_honest rfl]
        have hp : isStopPt K prf p = false := by simpa [isBadQuery] using hb
        simp [hp, hst]
      · rw [advRunQ_sign, advRunQ_sign, map_bind, map_bind]
        refine OracleComp.EvalDistEq.bind_congr_of_support _ fun z hz => ?_
        rw [Functor.map_map, Functor.map_map]
        refine ih _ _ ?_
        rw [qlog_eq_of_honest (isQueryBoundP_tagged_of_honest Owner.honest (o := .sign) rfl
          (signingOracle sk query)) st z hz]
        exact hst

end Stage

/-! ## Regular keys -/

section Regular

open Coverage

variable {A : Adversary} {q qs : ℕ}
  {y : (Vector UInt8 40 × Node × SecretKey) × OwnedCache Owner hashSpec}

/-- **The accepted randomizers of a run without a stopping query.** From a state at the end of
the phase before the adversary of a regular key, with `m + (q + 2^32) = 2^160`: the probability
that the run ends in a state that is not dirty, with a signed message whose accepted digest point
has a non-honest owner, and without a stopping query, is at most the expectation of `1 / m` times
the number of entries at points of the digest D of the query log before its first stopping point.
The stage of the adversary is that of the stopped adversary (`stopComp`), to which
`Coverage.prEvent_badAt_le_tsum` applies. -/
theorem prEvent_suffixQ_badAt_and_not_stop_le (hA : A.QueryBound q qs) {m : ℕ} (hm0 : m ≠ 0)
    (hN : m + (q + 2 ^ 32) = 2 ^ 160) (hy : y ∈ support (directPrefix .regular)) :
    Pr{let z ← directSuffixQ A y}[
        (¬ Dirty z.1.sk z.2.1 ∧ ∃ M ∈ z.1.signedList.map Prod.fst, BadAt z.1.sk z.2.1 M) ∧
          ¬ QStop y.1.1 y.1.2.2.skPrf z.2] ≤
      ∑' z, Pr{let u ← directSuffixQ A y}[u = z] * (1 / (m : ℝ≥0∞) *
        (stoppedCount y.1.1 y.1.2.2.skPrf (isRole .D) z.2.2 : ℕ)) := by
  obtain ⟨hmode, -, hinv, hcount, hpairs⟩ := regInv_prefix hy
  have hsplit : directSuffixQ A y =
      advRunQ y.1.2.2 (A.main y.1.2.2.publicKey.encode) (y.2, []) >>= fun a =>
        (simulateQ ownedQlogImpl (do
          let valid ← tagged .verify
            (verify Hashes.oracle y.1.2.2.publicKey.encode a.1.1.1 a.1.1.2.1 a.1.1.2.2)
          return ({ K := y.1.1, S := y.1.2.1, sk := y.1.2.2, ctx := a.1.1.1, M := a.1.1.2.1,
                    sig := a.1.1.2.2, signed := a.1.2, valid } : Transcript))).run a.2 := by
    unfold directSuffixQ instrumentedSuffix advRunQ
    simp [simulateQ_bind, StateT.run_bind]
  have h0 : otherAt (isRole .D) y.2 = 0 := Nat.le_zero.mp (le_trans
    (List.countP_mono_left fun e _ h => by
      simp only [Bool.and_eq_true] at h
      exact h.1) (le_of_eq hcount))
  rw [hsplit]
  -- the event of the final state is the event at the end of the adversary's stage
  refine (prEvent_bind_le_prefix _ _ _ (fun a => (¬ Dirty y.1.2.2 a.2.1 ∧
    ∃ M ∈ msgsOf a.1.2, BadAt y.1.2.2 a.2.1 M) ∧ ¬ QStop y.1.1 y.1.2.2.skPrf a.2)
    fun a ha b hb hE => ?_).trans ?_
  · have hinva := regInv_advRun hmode _ hinv _ (mem_support_run_of_qlog ha)
    rw [List.nil_append] at hinva
    have hbr := mem_support_run_of_qlog hb
    have hsb : Sound b.2.1 := sound_of_mem_support_run _ hinva.sound hbr
    obtain ⟨hlog, hle⟩ := le_of_mem_support_run _ hbr
    have hb1 := mem_support_of_mem_support_simulateQ_run _ _ _ hb
    simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hb1
    obtain ⟨_, -, hb1⟩ := hb1
    rw [hb1] at hE
    exact ⟨badAt_stage_of_final hinva hsb hlog hle hE.1, fun hq => hE.2
      (OracleComp.simulateQ_run_preservesInv ownedQlogImpl _
        (preservesInv_qstop y.1.1 y.1.2.2.skPrf) _ a.2 hq b hb)⟩
  -- the stage of the stopped adversary
  calc Pr{let a ← advRunQ y.1.2.2 (A.main y.1.2.2.publicKey.encode) (y.2, [])}[
          (¬ Dirty y.1.2.2 a.2.1 ∧ ∃ M ∈ msgsOf a.1.2, BadAt y.1.2.2 a.2.1 M) ∧
            ¬ QStop y.1.1 y.1.2.2.skPrf a.2]
      ≤ Pr{let a ← advRunQ y.1.2.2 (stopComp (isStopPt y.1.1 y.1.2.2.skPrf) default
          (A.main y.1.2.2.publicKey.encode)) (y.2, [])}[
          ¬ Dirty y.1.2.2 a.2.1 ∧ ∃ M ∈ msgsOf a.1.2, BadAt y.1.2.2 a.2.1 M] :=
        prEvent_advRunQ_and_not_stop_le y.1.2.2 default _ (y.2, []) rfl _
    _ = Pr{let a ← advRun y.1.2.2 (stopComp (isStopPt y.1.1 y.1.2.2.skPrf) default
          (A.main y.1.2.2.publicKey.encode)) y.2}[
          ¬ Dirty y.1.2.2 a.2 ∧ ∃ M ∈ msgsOf a.1.2, BadAt y.1.2.2 a.2 M] := by
        rw [← map_advRunQ _ _ _ [], prEvent_map]
        rfl
    _ ≤ ∑' a, Pr{let u ← advRun y.1.2.2 (stopComp (isStopPt y.1.1 y.1.2.2.skPrf) default
          (A.main y.1.2.2.publicKey.encode)) y.2}[u = a] *
            (1 / (m : ℝ≥0∞) * (otherDigests a.2 : ℕ)) :=
        prEvent_badAt_le_tsum hmode _ (isQueryBoundP_stopComp (isQueryBoundP_main hA _)) hm0 hN
          hinv hcount hpairs
    _ = ∑' a, Pr{let u ← advRunQ y.1.2.2 (stopComp (isStopPt y.1.1 y.1.2.2.skPrf) default
          (A.main y.1.2.2.publicKey.encode)) (y.2, [])}[u = a] *
            (1 / (m : ℝ≥0∞) * (otherAt (isRole .D) a.2.1 : ℕ)) := by
        rw [← map_advRunQ _ _ _ [], tsum_prEvent_map_mul]
        rfl
    _ ≤ ∑' a, Pr{let u ← advRunQ y.1.2.2 (stopComp (isStopPt y.1.1 y.1.2.2.skPrf) default
          (A.main y.1.2.2.publicKey.encode)) (y.2, [])}[u = a] *
            (1 / (m : ℝ≥0∞) * (a.2.2.countP (isRole .D) : ℕ)) :=
        tsum_prEvent_mul_le_tsum_of_support _ fun a ha => mul_le_mul_right (Nat.cast_le.mpr
          (OracleComp.simulateQ_run_preservesInv ownedQlogImpl _
            (preservesInv_otherAt (isRole .D)) _ (y.2, [])
            (by rw [h0]; exact Nat.zero_le _) a ha)) _
    _ = ∑' a, Pr{let u ← advRunQ y.1.2.2 (A.main y.1.2.2.publicKey.encode) (y.2, [])}[u = a] *
            (1 / (m : ℝ≥0∞) *
              (stoppedCount y.1.1 y.1.2.2.skPrf (isRole .D) a.2.2 : ℕ)) :=
        tsum_prEvent_mul_congr_of_evalDistEq
          (map_advRunQ_stopComp_evalDistEq y.1.2.2 default
            (fun l => l.countP (isRole .D)) _ (y.2, []) rfl)
          fun n => 1 / (m : ℝ≥0∞) * (n : ℕ)
    _ ≤ _ := tsum_prEvent_le_bind _ _ _ _ fun a _ b hb => by
        obtain ⟨ext, he⟩ := qlog_append_of_run _ a.2 b hb
        rw [he]
        exact mul_le_mul_right (Nat.cast_le.mpr (stoppedCount_le_append _ _ _ _ _)) _

/-- **The rest of the run of a regular key.** From a state at the end of the phase before the
adversary, with `m + (q + 2^32) = 2^160`: the probability of a hit of the joint target, an
accepted randomizer that the adversary prepared or a query keyed by SK.prf, without a query keyed
by `K`, is at most the expected cost of the query log with `ε = 1 / m`. -/
theorem prEvent_suffixQ_regular_le (hA : A.QueryBound q qs) {m : ℕ} (hm0 : m ≠ 0)
    (hN : m + (q + 2 ^ 32) = 2 ^ 160) (hy : y ∈ support (directPrefix .regular)) :
    Pr{let z ← directSuffixQ A y}[
        ((FreshHit Owner.honest y.2 (Shared.JointHit y.1.2.2 y.2) z.2.1 ∨
            (¬ Dirty z.1.sk z.2.1 ∧ ∃ M ∈ z.1.signedList.map Prod.fst, BadAt z.1.sk z.2.1 M)) ∨
          SecretQueried key20Class y.1.2.2.skPrf z.2.2) ∧
        ¬ SecretQueried key40Class y.1.1 z.2.2] ≤
      ∑' z, Pr{let u ← directSuffixQ A y}[u = z] *
        prfCost (1 / (m : ℝ≥0∞)) y.1.1 y.1.2.2.skPrf z.2.2 := by
  have hp := directPrefix_facts hy
  have hle : (1 : ℝ≥0∞) / 2 ^ 160 ≤ 1 / (m : ℝ≥0∞) := by
    refine ENNReal.div_le_div_left ?_ 1
    have h : (m : ℝ≥0∞) ≤ ((2 ^ 160 : ℕ) : ℝ≥0∞) := Nat.cast_le.mpr (by omega)
    rwa [Nat.cast_pow, Nat.cast_ofNat] at h
  have hF := prEvent_suffixQ_and_not_stop_le (A := A) y.1.1 y.1.2.2.skPrf
    (fun t => !isMsgPoint t && unkeyed t)
    (credit_freshHit (honest := Owner.honest)
      (cls := fun t => !isMsgPoint t && unkeyed t) (ε := 1 / 2 ^ 160)
      (hit := Shared.JointHit y.1.2.2 y.2) (Shared.prEvent_jointHit_le _ _)
      (fun t u h => by simp [h.1, unkeyed_of_jointTarget h.2]) y.2)
    (not_freshBad_self hp.logged) (ε := 1 / 2 ^ 160) fun z' hz' =>
      mul_le_mul_right (Nat.cast_le.mpr ((freshClassCount_le Owner.honest _ y.2 z'.2.1).trans
        (stopped_facts y.1.1 y.1.2.2.skPrf
          (fun x hx => by simp [unkeyed_of_isStopPt hx]) hy hz').1)) _
  have hG := prEvent_suffixQ_badAt_and_not_stop_le hA hm0 hN hy
  refine prEvent_or_key20_and_not_key40_le _ _ _ ?_
  calc _ ≤ Pr{let z ← directSuffixQ A y}[
          (FreshBad Owner.honest y.2 (Shared.JointHit y.1.2.2 y.2) z.2.1 ∧
            ¬ QStop y.1.1 y.1.2.2.skPrf z.2) ∨
          ((¬ Dirty z.1.sk z.2.1 ∧ ∃ M ∈ z.1.signedList.map Prod.fst, BadAt z.1.sk z.2.1 M) ∧
            ¬ QStop y.1.1 y.1.2.2.skPrf z.2)] :=
        prEvent_mono _ _ _ fun z hz => hz.1.elim (fun h => .inl ⟨.inr h, hz.2⟩)
          fun h => .inr ⟨h, hz.2⟩
    _ ≤ _ := (prEvent_or_le _ _ _).trans (add_le_add hF hG)
    _ = ∑' z, Pr{let u ← directSuffixQ A y}[u = z] *
          (1 / 2 ^ 160 * (stoppedCount y.1.1 y.1.2.2.skPrf
              (fun t => !isMsgPoint t && unkeyed t) z.2.2 : ℕ) +
            1 / (m : ℝ≥0∞) *
              (stoppedCount y.1.1 y.1.2.2.skPrf (isRole .D) z.2.2 : ℕ)) := by
        rw [← tsum_add]
        exact tsum_congr fun z => (mul_add _ _ _).symm
    _ ≤ _ := tsum_le_tsum fun z => mul_le_mul_right (by
        refine (add_le_add (mul_le_mul_left hle _) le_rfl).trans ?_
        rw [← mul_add, ← Nat.cast_add]
        refine mul_le_mul_right (Nat.cast_le.mpr ?_) _
        refine countP_add_countP_le _ _ _ _ (fun e _ h => ?_) (fun e _ h => ?_)
          fun e _ h h' => ?_
        · simp only [Bool.and_eq_true] at h
          exact h.2
        · exact unkeyed_of_isRole_D h
        · simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
          rw [isMsgPoint_of_isRole h' rfl] at h
          exact absurd h.1 (by simp)) _

/-- **The target hits, the accepted randomizers and the query keyed by SK.prf of a regular key,
on one budget.** For an adversary of cost at most `q` with `q + 2^32 < 2^160`, in the run of the
direct finish of a regular key with a query log: the probability that the adversary's output
shows a collision of F, H or T, a digit-hash collision or the preimage of a derived sibling, or
that the run ends in a state that is not dirty with a signed message whose accepted digest point
has a non-honest owner, or that a hash query of the adversary or of the final verification is
keyed by SK.prf, is at most `q / (2^160 - (q + 2^32)) + q / 2^320`. The second summand is the loss
of the hop for `K`. -/
theorem prEvent_targetWin_or_badAt_or_prf_le (hA : A.QueryBound q qs)
    (hlt : q + 2 ^ 32 < 2 ^ 160) :
    Pr{let z ← directRunQ .regular A}[
        ((CollisionWin (z.1, z.2.1) ∨ ResidualWin .digitCollision (z.1, z.2.1) ∨
            ResidualWin .siblingPreimage (z.1, z.2.1)) ∨
          (¬ Dirty z.1.sk z.2.1 ∧ ∃ M ∈ z.1.signedList.map Prod.fst, BadAt z.1.sk z.2.1 M)) ∨
        ∃ person input, Point.blake2bKey20 z.1.sk.skPrf person input ∈ z.2.2] ≤
      guessBound q + q / 2 ^ 320 := by
  have hm0 : 2 ^ 160 - (q + 2 ^ 32) ≠ 0 := Nat.sub_ne_zero_of_lt hlt
  have hN : 2 ^ 160 - (q + 2 ^ 32) + (q + 2 ^ 32) = 2 ^ 160 := Nat.sub_add_cancel hlt.le
  have hle : (1 : ℝ≥0∞) / 2 ^ 160 ≤ 1 / ((2 ^ 160 - (q + 2 ^ 32) : ℕ) : ℝ≥0∞) := by
    refine ENNReal.div_le_div_left ?_ 1
    have h : ((2 ^ 160 - (q + 2 ^ 32) : ℕ) : ℝ≥0∞) ≤ ((2 ^ 160 : ℕ) : ℝ≥0∞) :=
      Nat.cast_le.mpr (Nat.sub_le _ _)
    rwa [Nat.cast_pow, Nat.cast_ofNat] at h
  have h := prEvent_directRunQ_or_prf_le hA .regular hle
    (E := fun z => (CollisionWin (z.1, z.2.1) ∨ ResidualWin .digitCollision (z.1, z.2.1) ∨
        ResidualWin .siblingPreimage (z.1, z.2.1)) ∨
      (¬ Dirty z.1.sk z.2.1 ∧ ∃ M ∈ z.1.signedList.map Prod.fst, BadAt z.1.sk z.2.1 M))
    fun y hy => by
    refine (prEvent_mono_of_support _ _ _ fun z hz hE => ?_).trans
      (prEvent_suffixQ_regular_le hA hm0 hN hy)
    exact ⟨hE.1.imp (Or.imp (Shared.freshHit_of_targetWin hy
      (mem_support_directSuffix_of_directSuffixQ hz)) id) id, hE.2⟩
  rwa [mul_one_div] at h

end Regular

end BonsaiProof.ROM
