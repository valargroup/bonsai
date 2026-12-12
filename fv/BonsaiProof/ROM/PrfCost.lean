import BonsaiProof.ROM.KeyHops
import BonsaiProof.ROM.Stopped

/-!
# The expected cost of the query log for SK.prf

For the instrumented experiment of the direct finish, in both key modes: the query log of the
adversary and of the final verification, weighted with `ε` for every unkeyed entry before the
first entry keyed by `K` or by SK.prf and with 1 if that entry is keyed by SK.prf, has expectation
at most `q * ε`, for `ε ≥ 2^-160`. A query keyed by SK.prf and the queries at unkeyed points before
it are charged to one budget of `q` queries.

**Statements.**

- `prfCost ε K prf l`: the cost of the log `l`, newest first. `stoppedLog` is the part of a log
  before its first entry keyed by `K` or `prf` (`isStopPt`), and `firstStop` says that this entry
  is keyed by a 20-byte key.
- `prfCost_append_of_any`: the cost is fixed once the log holds an entry keyed by `K` or `prf`.
  `prfCost_le`, `firstStop_of_secretQueried`, `secretQueried_of_firstStop` and
  `any_isStopPt_iff` relate the cost to `SecretQueried` for the classes of the keyed points.
- `map_obs_coupled_evalDistEq_obl`, `map_obs_logImplQ_force_evalDistEq_obl`: for a class of
  points with a secret part, an observation of the log that is fixed from a stopping log on has
  the same law in the run of the random oracle and in the oblivious run, if a log stops at a
  query with the secret part.
- `tsum_prfCost_directRunL_le`: the expectation of `prfCost ε K SK.prf` of the query log of
  `directRunL` is at most `q * ε`.

**Proof.** The cost of the log is an observation that is fixed from the first entry keyed by `K` or
by SK.prf on. The oblivious oracle of `BonsaiProof/ROM/Oblivious.lean` differs from the random
oracle only from such an entry on, so the cost has the same law under both, for the class of `K` and
for the class of SK.prf.

- *Unfolding.* The run of the random oracle starts with the parameter hash and the two seed
  derivations, three fresh uniform answers `h`, `a` and `b`, and continues with the experiment
  after the seed derivations, with SK.seed and SK.prf the first 20 bytes of `a` and `b`
  (`run_logImplQ_directBody`).
- *The layer of `K`.* The experiment after the seed derivations makes no honest query at a point
  with a 40-byte key (`simulateQ_force40_bodyH_tail`), so the expected cost is the same from the
  cache without the two seed derivations (`tsum_prfCost_tail_mergeCache`).
- *The layer of SK.prf.* The experiment with SK.prf `prf` is the experiment with a fixed SK.prf
  with its honest queries at points with a 20-byte key forced to `prf`
  (`exists_force20_bodyH`), so the expected cost is that of the oblivious run for the 20-byte
  keys, which does not depend on `prf` (`tsum_prfCost_tail_eq_obl`).
- *Independence.* For a fixed log and SK.prf the first 20 bytes of 64 uniform bytes, an unkeyed
  entry costs `ε` and an entry with a 20-byte key is keyed by SK.prf with probability at most
  `2^-160 ≤ ε`; these are different entries, so the expected cost is at most `ε` times the
  length of the log (`tsum_first20_prfCost_le`). The oblivious run logs at most `q` points
  (`tsum_prfCost_tail_le`).
-/

open OracleSpec OracleComp ENNReal

namespace BonsaiProof.ROM

open BonsaiSpec.Scheme BonsaiSpec.Security.Oracle BonsaiSpec.Security.Games BonsaiProof.Scheme
  BonsaiProof.StandardModel

/- The list of all positions has `2^32` entries. No proof here evaluates it. -/
attribute [local irreducible] allPositions

/-! ## The cost of a query log -/

/-- A point of an unkeyed primitive. -/
def unkeyed : Point → Bool
  | .blake2s _ _ => true
  | .blake2b _ _ => true
  | _ => false

/-- A point of BLAKE2b with a 20-byte key. -/
def isKey20 : Point → Bool
  | .blake2bKey20 _ _ _ => true
  | _ => false

/-- A point keyed by the 40-byte key `K` or by the 20-byte key `prf`, under any
personalization. -/
def isStopPt (K : Vector UInt8 40) (prf : Node) : Point → Bool
  | .blake2bKey40 k _ _ => decide (k = K)
  | .blake2bKey20 k _ _ => decide (k = prf)
  | _ => false

/-- The entries of a log (newest first) that are older than its oldest entry with `bad`. -/
def stoppedLog (bad : Point → Bool) : List Point → List Point
  | [] => []
  | t :: l => if (t :: l).any bad then stoppedLog bad l else t :: l

/-- The oldest entry with `bad` of a log (newest first) exists and satisfies `p`. -/
def firstStop (bad p : Point → Bool) : List Point → Bool
  | [] => false
  | t :: l => if l.any bad then firstStop bad p l else (bad t && p t)

/-- The cost of a query log for the key `K` and SK.prf `prf`: `ε` for every unkeyed entry before
the first entry keyed by `K` or `prf`, and 1 if that entry is keyed by `prf`. -/
noncomputable def prfCost (ε : ℝ≥0∞) (K : Vector UInt8 40) (prf : Node) (l : List Point) :
    ℝ≥0∞ :=
  ε * ((stoppedLog (isStopPt K prf) l).countP unkeyed : ℕ) +
    if firstStop (isStopPt K prf) isKey20 l = true then 1 else 0

/-- The stopped log of a log with a newest entry. -/
theorem stoppedLog_cons (bad : Point → Bool) (t : Point) (l : List Point) :
    stoppedLog bad (t :: l) = if (t :: l).any bad then stoppedLog bad l else t :: l := rfl

/-- The first stop of a log with a newest entry. -/
theorem firstStop_cons (bad p : Point → Bool) (t : Point) (l : List Point) :
    firstStop bad p (t :: l) = if l.any bad then firstStop bad p l else (bad t && p t) := rfl

/-- A log without an entry with `bad` is not shortened. -/
theorem stoppedLog_of_not_any {bad : Point → Bool} {l : List Point} (h : l.any bad = false) :
    stoppedLog bad l = l := by
  cases l with
  | nil => rfl
  | cons t l => rw [stoppedLog_cons, h, ite_eq_right Bool.false_ne_true]

/-- Newer entries of a log with an entry with `bad` do not change the stopped log. -/
theorem stoppedLog_append_of_any {bad : Point → Bool} {l : List Point} (h : l.any bad = true)
    (ext : List Point) : stoppedLog bad (ext ++ l) = stoppedLog bad l := by
  induction ext with
  | nil => rfl
  | cons e ext ih =>
    rw [List.cons_append, stoppedLog_cons, ite_eq_left (by simp [h]), ih]

/-- The stopped log is a part of the log. -/
theorem stoppedLog_sublist (bad : Point → Bool) (l : List Point) :
    (stoppedLog bad l).Sublist l := by
  induction l with
  | nil => exact List.Sublist.refl _
  | cons t l ih =>
    rw [stoppedLog_cons]
    split
    · exact ih.cons t
    · exact List.Sublist.refl _

/-- Newer entries of a log with an entry with `bad` do not change the first stop. -/
theorem firstStop_append_of_any {bad p : Point → Bool} {l : List Point} (h : l.any bad = true)
    (ext : List Point) : firstStop bad p (ext ++ l) = firstStop bad p l := by
  induction ext with
  | nil => rfl
  | cons e ext ih =>
    rw [List.cons_append, firstStop_cons, ite_eq_left (by simp [h]), ih]

/-- Newer entries of a log with an entry keyed by `K` or `prf` do not change the cost. -/
theorem prfCost_append_of_any {ε : ℝ≥0∞} {K : Vector UInt8 40} {prf : Node} {l : List Point}
    (h : l.any (isStopPt K prf) = true) (ext : List Point) :
    prfCost ε K prf (ext ++ l) = prfCost ε K prf l := by
  rw [prfCost, prfCost, stoppedLog_append_of_any h, firstStop_append_of_any h]

/-- A point is keyed by `K` or `prf` exactly when its secret part in the class of the 40-byte
keys is `K` or its secret part in the class of the 20-byte keys is `prf`. -/
theorem isStopPt_iff (K : Vector UInt8 40) (prf : Node) (t : Point) :
    isStopPt K prf t = true ↔ key40Class.sec t = some K ∨ key20Class.sec t = some prf := by
  cases t <;> simp [isStopPt, key40Class, key20Class]

/-- A log holds an entry keyed by `K` or `prf` exactly when it holds a query with secret part `K`
in the class of the 40-byte keys or with secret part `prf` in the class of the 20-byte keys. -/
theorem any_isStopPt_iff (K : Vector UInt8 40) (prf : Node) (l : List Point) :
    l.any (isStopPt K prf) = true ↔
      SecretQueried key40Class K l ∨ SecretQueried key20Class prf l := by
  rw [List.any_eq_true]
  constructor
  · rintro ⟨t, ht, h⟩
    rcases (isStopPt_iff K prf t).mp h with h | h
    · exact Or.inl ⟨t, ht, h⟩
    · exact Or.inr ⟨t, ht, h⟩
  · rintro (⟨t, ht, h⟩ | ⟨t, ht, h⟩)
    · exact ⟨t, ht, (isStopPt_iff K prf t).mpr (Or.inl h)⟩
    · exact ⟨t, ht, (isStopPt_iff K prf t).mpr (Or.inr h)⟩

/-- A log with an entry with `bad`, all of whose entries with `bad` satisfy `p`, has a first stop
with `p`. -/
theorem firstStop_of_forall {bad p : Point → Bool} {l : List Point} (h : l.any bad = true)
    (hp : ∀ t ∈ l, bad t = true → p t = true) : firstStop bad p l = true := by
  induction l with
  | nil => simp at h
  | cons t l ih =>
    rw [firstStop_cons]
    split
    · next hl => exact ih hl fun t' ht' => hp t' (List.mem_cons_of_mem t ht')
    · next hl =>
      have ht : bad t = true := by simpa [hl] using h
      rw [ht, hp t List.mem_cons_self ht]
      rfl

/-- The first stop of a log with a first stop with `p` is an entry with `bad` and `p`. -/
theorem exists_of_firstStop {bad p : Point → Bool} {l : List Point}
    (h : firstStop bad p l = true) : ∃ t ∈ l, bad t = true ∧ p t = true := by
  induction l with
  | nil => simp [firstStop] at h
  | cons t l ih =>
    rw [firstStop_cons] at h
    split at h
    · obtain ⟨t', ht', h'⟩ := ih h
      exact ⟨t', List.mem_cons_of_mem t ht', h'⟩
    · exact ⟨t, List.mem_cons_self, by simpa using h⟩

/-- A log with an entry keyed by `prf` and none keyed by `K` has first stop keyed by `prf`. -/
theorem firstStop_of_secretQueried {K : Vector UInt8 40} {prf : Node} {l : List Point}
    (h20 : SecretQueried key20Class prf l) (h40 : ¬ SecretQueried key40Class K l) :
    firstStop (isStopPt K prf) isKey20 l = true := by
  refine firstStop_of_forall ((any_isStopPt_iff K prf l).mpr (Or.inr h20)) fun t ht h => ?_
  rcases (isStopPt_iff K prf t).mp h with h | h
  · exact absurd ⟨t, ht, h⟩ h40
  · cases t <;> simp [key20Class] at h
    rfl

/-- If the first stop is keyed by a 20-byte key, the log holds an entry keyed by `prf`. -/
theorem secretQueried_of_firstStop {K : Vector UInt8 40} {prf : Node} {l : List Point}
    (h : firstStop (isStopPt K prf) isKey20 l = true) : SecretQueried key20Class prf l := by
  obtain ⟨t, ht, hb, hp⟩ := exists_of_firstStop h
  refine ⟨t, ht, ?_⟩
  cases t <;> simp [isKey20] at hp
  simpa [isStopPt, key20Class] using hb

/-- The cost of a log is at most `ε` for every unkeyed entry, and 1 if an entry is keyed by
`prf`. -/
theorem prfCost_le (ε : ℝ≥0∞) (K : Vector UInt8 40) (prf : Node) (l : List Point) :
    prfCost ε K prf l ≤ ε * (l.countP unkeyed : ℕ) +
      (open Classical in if SecretQueried key20Class prf l then 1 else 0) := by
  classical
  refine add_le_add (mul_le_mul_right
    (Nat.cast_le.mpr ((stoppedLog_sublist _ l).countP_le)) ε) ?_
  split
  · next h => rw [ite_eq_left (secretQueried_of_firstStop h)]
  · exact zero_le

/-- The unkeyed entries and the entries with a 20-byte key are different entries of a log. -/
theorem countP_unkeyed_add_countP_isKey20_le (l : List Point) :
    l.countP unkeyed + l.countP isKey20 ≤ l.length := by
  induction l with
  | nil => simp
  | cons t l ih =>
    cases t <;> simp [List.countP_cons, unkeyed, isKey20] <;> omega

/-! ## Observations of the log that are fixed from a stopping log on -/

section Transfer

variable {Sct : Type} [DecidableEq Sct] (C : SecretClass Sct) (s : Sct)

/-- The log after one step of the coupled oracle. -/
theorem log_coupledImpl_step (t : ownedGameSpec.Domain) (st : OblState) :
    ∀ z ∈ support ((coupledImpl C s t).run st), z.2.2.2 =
      match t with
      | .inl _ => st.2.2
      | .inr (o, x) => qlogStep o x st.2.2 := by
  intro z hz
  rcases t with n | ⟨o, t⟩
  · rw [coupledImpl_run_inl, support_map] at hz
    obtain ⟨_, -, rfl⟩ := hz
    rfl
  · by_cases hs : C.sec t = some s
    · rw [coupledImpl_run_of_sec C s o hs, support_map] at hz
      obtain ⟨_, -, rfl⟩ := hz
      rfl
    · rw [coupledImpl_run_of_not_sec C s o hs, support_map] at hz
      obtain ⟨_, -, rfl⟩ := hz
      rfl

/-- The log after a query extends the log before it. -/
theorem exists_append_qlogStep (o : Owner) (t : Point) (l : List Point) :
    ∃ ext, qlogStep o t l = ext ++ l := by
  unfold qlogStep
  split
  · exact ⟨[], rfl⟩
  · exact ⟨[t], rfl⟩

omit [DecidableEq Sct] in
/-- A step of the oblivious oracle prepends to the log. -/
theorem exists_append_log_oblImpl (t : ownedGameSpec.Domain) (st : OblState) :
    ∀ z ∈ support ((oblImpl C t).run st), ∃ ext, z.2.2.2 = ext ++ st.2.2 := by
  intro z hz
  rw [log_oblImpl_step C t st z hz]
  rcases t with n | ⟨o, x⟩
  · exact ⟨[], rfl⟩
  · exact exists_append_qlogStep o x _

/-- A step of the coupled oracle after forcing prepends to the log. -/
theorem exists_append_log_coupled_force (t : ownedGameSpec.Domain) (st : OblState) :
    ∀ z ∈ support (((coupledImpl C s ∘ₛ forceImpl C s) t).run st),
      ∃ ext, z.2.2.2 = ext ++ st.2.2 := by
  intro z hz
  rw [QueryImpl.apply_compose] at hz
  exact OracleComp.simulateQ_run_preserves_inv_of_query (coupledImpl C s)
    (fun st' : OblState => ∃ ext, st'.2.2 = ext ++ st.2.2)
    (fun t' st' hst' z' hz' => by
      obtain ⟨ext, hext⟩ := hst'
      rw [log_coupledImpl_step C s t' st' z' hz']
      rcases t' with n | ⟨o, x⟩
      · exact ⟨ext, hext⟩
      · obtain ⟨ext', hext'⟩ := exists_append_qlogStep o x st'.2.2
        refine ⟨ext' ++ ext, ?_⟩
        change qlogStep o x st'.2.2 = _
        rw [hext', hext, List.append_assoc])
    (forceImpl C s t) st ⟨[], rfl⟩ z hz

/-- **An observation of the log that is fixed from a stopping log on** has the same law at the
end of the coupled run after forcing and of the oblivious run, if a log stops at a query with the
secret part. -/
theorem map_obs_coupled_evalDistEq_obl {β : Type} (stop : List Point → Prop)
    (obs : List Point → β) (hstop : ∀ t l, C.sec t = some s → stop (t :: l))
    (hfix : ∀ l ext, stop l → stop (ext ++ l) ∧ obs (ext ++ l) = obs l)
    {α : Type} (oa : OracleComp ownedGameSpec α) (st : OblState) :
    (fun z => obs z.2.2.2) <$> (simulateQ (coupledImpl C s ∘ₛ forceImpl C s) oa).run st =ᵈ
      (fun z => obs z.2.2.2) <$> (simulateQ (oblImpl C) oa).run st := by
  refine map_run_simulateQ_evalDistEq_of_eq_or_stopped (coupledImpl C s ∘ₛ forceImpl C s)
    (oblImpl C) (fun st : OblState => stop st.2.2) (fun st : OblState => obs st.2.2)
    (fun t st _ => ?_) (fun t st hst z hz => ?_) (fun t st hst z hz => ?_) oa st
  · rcases t with n | ⟨o, t⟩
    · left
      simp only [QueryImpl.apply_compose, forceImpl, simulateQ_spec_query]
      rfl
    · cases ho : o.honest with
      | true =>
        left
        have hf : (coupledImpl C s ∘ₛ forceImpl C s) (.inr (o, t)) =
            simulateQ (coupledImpl C s) ((C.force s).query o t) := by
          simp [forceImpl, ho]
        rw [hf]
        cases hsec : C.sec t with
        | none =>
          rw [coupled_force_run_of_none C s o hsec,
            coupledImpl_run_of_not_sec C s o (by simp [hsec]),
            oblImpl_run_of_not C (by simp [hsec])]
        | some s' =>
          rw [coupled_force_run_of_sec C s ho (by simp [hsec]),
            oblImpl_run_of_honest_sec C ho (by simp [hsec]), qlogStep_of_honest ho]
      | false =>
        have hf : (coupledImpl C s ∘ₛ forceImpl C s) (.inr (o, t)) =
            coupledImpl C s (.inr (o, t)) := by
          simp [forceImpl, ho]
        rw [hf]
        by_cases hs : C.sec t = some s
        · right
          refine ⟨obs (t :: st.2.2), fun z hz => ?_, fun z hz => ?_⟩
          · rw [coupledImpl_run_of_sec C s o hs, support_map] at hz
            obtain ⟨_, -, rfl⟩ := hz
            rw [qlogStep_of_not_honest ho]
            exact ⟨hstop t _ hs, rfl⟩
          · rw [oblImpl_run_of_not C (by simp [ho]), support_map] at hz
            obtain ⟨_, -, rfl⟩ := hz
            rw [qlogStep_of_not_honest ho]
            exact ⟨hstop t _ hs, rfl⟩
        · left
          rw [coupledImpl_run_of_not_sec C s o hs, oblImpl_run_of_not C (by simp [ho])]
  · obtain ⟨ext, hext⟩ := exists_append_log_coupled_force C s t st z hz
    rw [hext]
    exact hfix _ ext hst
  · obtain ⟨ext, hext⟩ := exists_append_log_oblImpl C t st z hz
    rw [hext]
    exact hfix _ ext hst

/-- **The same on the random oracle.** For a computation whose honest class queries are forced
to the secret `s`, from the cache that a split state without class points of secret part `s` in
its main cache stands for: an observation of the log that is fixed from a stopping log on has the
same law at the end of the run of the random oracle and of the oblivious run. -/
theorem map_obs_logImplQ_force_evalDistEq_obl {β : Type} (stop : List Point → Prop)
    (obs : List Point → β) (hstop : ∀ t l, C.sec t = some s → stop (t :: l))
    (hfix : ∀ l ext, stop l → stop (ext ++ l) ∧ obs (ext ++ l) = obs l)
    {α : Type} (oa : OracleComp ownedGameSpec α) (st : OblState) (h : NoSecret C s st) :
    (fun z => obs z.2.2) <$>
        (simulateQ logImplQ (simulateQ (forceImpl C s) oa)).run (merge C s st) =ᵈ
      (fun z => obs z.2.2.2) <$> (simulateQ (oblImpl C) oa).run st := by
  rw [← map_run_coupledImpl C s _ st h, ← QueryImpl.simulateQ_compose, Functor.map_map]
  exact map_obs_coupled_evalDistEq_obl C s stop obs hstop hfix oa st

end Transfer

/-! ## The experiment after the seed derivations -/

variable {A : Adversary} {q qs : ℕ}

/-- **Forcing `K` leaves the experiment after the seed derivations unchanged**: it makes no
honest query at a point with a 40-byte key. -/
theorem simulateQ_force40_bodyH_tail (mode : Mode) (K Kl : Vector UInt8 40) (S s prf : Node) :
    simulateQ (forceImpl key40Class K)
        (bodyH ownedHashes (keyGenTail (ownedHashes .keyGen) mode S s prf) A Kl S) =
      bodyH ownedHashes (keyGenTail (ownedHashes .keyGen) mode S s prf) A Kl S := by
  have hΦ := fixesOthers_forceImpl key40Class K
  have hkg : simulateQ (forceImpl key40Class K)
      (keyGenTail (ownedHashes .keyGen) mode S s prf) =
      keyGenTail (ownedHashes .keyGen) mode S s prf := by
    rw [← simulateQ'_apply, (natural_keyGenTail mode S s prf).map_eq,
      ownedHashes_map_force key40Class K rfl, (sim_force40 K .keyGen _).keyGenTail_eq_self]
  rw [hΦ.simulateQ_bodyH, hkg]
  simp only [bodyH, ownedHashes_map_force key40Class K (o := Owner.pre) rfl,
    ownedHashes_map_force key40Class K (o := Owner.sign) rfl]
  have h1 : (fun sk : SecretKey => honestStructure sk (OracleComp ownedGameSpec)
      (ownedHashesAt (key40Class.force K) .pre)) =
      fun sk => honestStructure sk (OracleComp ownedGameSpec) (ownedHashes .pre) :=
    funext fun sk => (sim_force40 K .pre sk.toSeeds).structureOn_eq allPositions
  have h2 : (fun (sk : SecretKey) (query : Bytes × Bytes) => (·.map Signature.encode) <$>
      sign (ownedHashesAt (key40Class.force K) .sign) sk query.1 query.2) =
      fun sk query => (·.map Signature.encode) <$> sign (ownedHashes .sign) sk query.1 query.2 :=
    funext fun sk => funext fun query =>
      congrArg _ ((sim_force40 K .sign sk.toSeeds).sign_eq sk.root query.1 query.2)
  rw [h1, h2]

/-! ## The run of the random oracle, unfolded to the seed derivations -/

/-- The run of the random oracle with a query log on a query followed by a continuation. -/
theorem run_logImplQ_query_bind {α : Type} (o : Owner) (t : Point)
    (k : t.Out → OracleComp ownedGameSpec α) (st : LogState) :
    (simulateQ logImplQ (liftM (ownedGameSpec.query (.inr (o, t))) >>= k)).run st =
      (logImplQ (.inr (o, t))).run st >>= fun z => (simulateQ logImplQ (k z.1)).run z.2 := by
  rw [simulateQ_bind, simulateQ_spec_query, StateT.run_bind]

/-- A query of the random oracle at an uncached point: a uniform answer, stored in the cache. -/
theorem logImplQ_run_fresh (o : Owner) {t : Point} {st : LogState} (hc : st.1 t = none) :
    (logImplQ (.inr (o, t))).run st =
      (fun u => (u, (st.1.cacheQuery t u, qlogStep o t st.2))) <$> ($ᵗ t.Out) := by
  rw [logImplQ_run_inr, randomOracle.run_eq, hc]
  simp only [bind_pure_comp, Functor.map_map]

/-- **The run of the random oracle, up to the seed derivations.** The parameter hash and the two
seed derivations are three independent uniform answers `h`, `a` and `b`; the experiment continues
after the seed derivations with SK.seed and SK.prf the first 20 bytes of `a` and `b`, from the
cache that the main cache with the parameter hash and a side cache with the two seed derivations
stand for under the secret `K`. -/
theorem run_logImplQ_directBody (mode : Mode) (A : Adversary) (K : Vector UInt8 40) (S : Node) :
    ∃ side : Vector UInt8 64 → Vector UInt8 64 → Vector UInt8 64 → hashSpec.QueryCache,
      (simulateQ logImplQ (directBody mode A K S)).run (∅, []) = (do
        let h ← ($ᵗ Vector UInt8 64 : ProbComp (Vector UInt8 64))
        let a ← ($ᵗ Vector UInt8 64 : ProbComp (Vector UInt8 64))
        let b ← ($ᵗ Vector UInt8 64 : ProbComp (Vector UInt8 64))
        (simulateQ logImplQ (bodyH ownedHashes
          (keyGenTail (ownedHashes .keyGen) mode S (first20 a) (first20 b)) A K S)).run
          (mergeCache key40Class K ((∅ : hashSpec.QueryCache).cacheQuery Call.paramHash.point h)
            (side h a b), [])) := by
  refine ⟨fun h a b => key40Class.canon.write
    (key40Class.canon.write ∅ (Call.seed ⟨K⟩ mode 0 h).point a)
    (Call.seed ⟨K⟩ mode 1 h).point b, ?_⟩
  have hbody : directBody mode A K S =
      liftM (ownedGameSpec.query (.inr (Owner.keyGen, Call.paramHash.point))) >>= fun hashP =>
      liftM (ownedGameSpec.query (.inr (Owner.keyGen, (Call.seed ⟨K⟩ mode 0 hashP).point)))
        >>= fun a =>
      liftM (ownedGameSpec.query (.inr (Owner.keyGen, (Call.seed ⟨K⟩ mode 1 hashP).point)))
        >>= fun b =>
      bodyH ownedHashes (keyGenTail (ownedHashes .keyGen) mode S (first20 a) (first20 b))
        A K S := by
    rw [instrumentedBody_eq_bodyH]
    unfold bodyH
    rw [keyGen_eq_tail, bodyWith_eq_bind]
    simp only [bodyWith_eq_bind, bind_assoc]
    rfl
  have hcache : ∀ h a b : Vector UInt8 64,
      mergeCache key40Class K ((∅ : hashSpec.QueryCache).cacheQuery Call.paramHash.point h)
        (key40Class.canon.write (key40Class.canon.write ∅ (Call.seed ⟨K⟩ mode 0 h).point a)
          (Call.seed ⟨K⟩ mode 1 h).point b) =
      (((∅ : hashSpec.QueryCache).cacheQuery Call.paramHash.point h).cacheQuery
        (Call.seed ⟨K⟩ mode 0 h).point a).cacheQuery (Call.seed ⟨K⟩ mode 1 h).point b := by
    intro h a b
    have h0 : mergeCache key40Class K
        ((∅ : hashSpec.QueryCache).cacheQuery Call.paramHash.point h) ∅ =
        (∅ : hashSpec.QueryCache).cacheQuery Call.paramHash.point h :=
      mergeCache_empty key40Class fun t ht => paramCache_apply_of_ne h (by
        rintro rfl
        simp [key40Class, Call.point] at ht)
    have h1 := mergeCache_write key40Class (s := K)
      ((∅ : hashSpec.QueryCache).cacheQuery Call.paramHash.point h) ∅
      (t := (Call.seed ⟨K⟩ mode 0 h).point) rfl a
    have h2 := mergeCache_write key40Class (s := K)
      ((∅ : hashSpec.QueryCache).cacheQuery Call.paramHash.point h)
      (key40Class.canon.write ∅ (Call.seed ⟨K⟩ mode 0 h).point a)
      (t := (Call.seed ⟨K⟩ mode 1 h).point) rfl b
    rw [h0] at h1
    rw [h1] at h2
    exact h2
  simp only [hcache]
  rw [hbody]
  refine (run_logImplQ_query_bind _ _ _ _).trans ?_
  rw [logImplQ_run_fresh _ rfl, bind_map_left]
  refine bind_congr fun h => ?_
  refine (run_logImplQ_query_bind _ _ _ _).trans ?_
  rw [logImplQ_run_fresh _ (paramCache_apply_of_ne h (by simp [Call.point])), bind_map_left]
  refine bind_congr fun a => ?_
  refine (run_logImplQ_query_bind _ _ _ _).trans ?_
  rw [logImplQ_run_fresh _ ((QueryCache.cacheQuery_of_ne _ _ (seed_point_ne K mode h).symm).trans
    (paramCache_apply_of_ne h (by simp [Call.point]))), bind_map_left]
  rfl

/-! ## The two layers -/

/-- A log with a newest entry keyed by `K` or `prf` holds an entry keyed by `K` or `prf`. -/
theorem any_isStopPt_cons {K : Vector UInt8 40} {prf : Node} {t : Point}
    (h : key40Class.sec t = some K ∨ key20Class.sec t = some prf) (l : List Point) :
    (t :: l).any (isStopPt K prf) = true := by
  rw [List.any_cons, (isStopPt_iff K prf t).mpr h, Bool.true_or]

/-- From a log with an entry keyed by `K` or `prf` on, newer entries keep such an entry and the
cost. -/
theorem any_isStopPt_append_and_prfCost (ε : ℝ≥0∞) (K : Vector UInt8 40) (prf : Node)
    (l ext : List Point) (h : l.any (isStopPt K prf) = true) :
    (ext ++ l).any (isStopPt K prf) = true ∧ prfCost ε K prf (ext ++ l) = prfCost ε K prf l :=
  ⟨by rw [List.any_append, h, Bool.or_true], prfCost_append_of_any h ext⟩

/-- **The layer of `K`.** The expected cost of the log of the experiment after the seed
derivations is the same from the cache that a main cache without points keyed by `K` and a side
cache stand for under the secret `K`, and from the main cache alone. -/
theorem tsum_prfCost_tail_mergeCache (mode : Mode) (ε : ℝ≥0∞) (K : Vector UInt8 40)
    (S s prf : Node) {c : hashSpec.QueryCache}
    (hc : ∀ t, key40Class.sec t = some K → c t = none) (side : hashSpec.QueryCache) :
    ∑' z, Pr{let u ← (simulateQ logImplQ (bodyH ownedHashes
                (keyGenTail (ownedHashes .keyGen) mode S s prf) A K S)).run
                (mergeCache key40Class K c side, [])}[u = z] *
        prfCost ε z.1.K z.1.sk.skPrf z.2.2 =
      ∑' z, Pr{let u ← (simulateQ logImplQ (bodyH ownedHashes
                (keyGenTail (ownedHashes .keyGen) mode S s prf) A K S)).run (c, [])}[u = z] *
        prfCost ε K prf z.2.2 := by
  rw [tsum_prEvent_mul_congr_of_support _ fun z hz => by
    rw [(of_mem_support_run_bodyWith hz).1, (of_mem_support_run_bodyH_tail hz).2.2]]
  have h := map_obs_logImplQ_force_evalDistEq_obl key40Class K
    (fun l => l.any (isStopPt K prf) = true) (prfCost ε K prf)
    (fun t l ht => any_isStopPt_cons (Or.inl ht) l) (any_isStopPt_append_and_prfCost ε K prf)
    (bodyH ownedHashes (keyGenTail (ownedHashes .keyGen) mode S s prf) A K S) (c, side, []) hc
  rw [simulateQ_force40_bodyH_tail, run_oblImpl_tail, Functor.map_map] at h
  exact tsum_prEvent_mul_congr_of_evalDistEq h fun x => x

/-- **The layer of SK.prf.** The expected cost, for the key `prf`, of the log of the experiment
after the seed derivations with SK.prf `prf` is its expectation in the oblivious run for the
20-byte keys of the experiment with SK.prf `prf₀`, from a cache without points keyed by `prf`. -/
theorem tsum_prfCost_tail_eq_obl (mode : Mode) (ε : ℝ≥0∞) (K : Vector UInt8 40)
    (S s prf prf₀ : Node) {c : hashSpec.QueryCache}
    (hc : ∀ t, key20Class.sec t = some prf → c t = none) :
    ∑' z, Pr{let u ← (simulateQ logImplQ (bodyH ownedHashes
                (keyGenTail (ownedHashes .keyGen) mode S s prf) A K S)).run (c, [])}[u = z] *
        prfCost ε K prf z.2.2 =
      ∑' z, Pr{let u ← (simulateQ (oblImpl key20Class) (bodyH ownedHashes
                (keyGenTail (ownedHashes .keyGen) mode S s prf₀) A K S)).run
                (c, ∅, [])}[u = z] *
        prfCost ε K prf z.2.2.2 := by
  obtain ⟨f, hf⟩ := exists_force20_bodyH (mode := mode) (A := A) S s prf prf₀ K
  have h := map_obs_logImplQ_force_evalDistEq_obl key20Class prf
    (fun l => l.any (isStopPt K prf) = true) (prfCost ε K prf)
    (fun t l ht => any_isStopPt_cons (Or.inr ht) l) (any_isStopPt_append_and_prfCost ε K prf)
    (bodyH ownedHashes (keyGenTail (ownedHashes .keyGen) mode S s prf₀) A K S) (c, ∅, []) hc
  rw [merge_init key20Class hc, hf, simulateQ_map, StateT.run_map, Functor.map_map] at h
  exact tsum_prEvent_mul_congr_of_evalDistEq h fun x => x

/-! ## Independence of SK.prf and the oblivious log -/

/-- **The cost of a fixed log for an independent SK.prf.** For SK.prf the first 20 bytes of 64
uniform bytes and `ε ≥ 2^-160`, the expected cost of a fixed log is at most `ε` times its
length: an unkeyed entry costs `ε`, and an entry with a 20-byte key is keyed by SK.prf with
probability at most `2^-160`. -/
theorem tsum_first20_prfCost_le {ε : ℝ≥0∞} (hε : 1 / 2 ^ 160 ≤ ε) (K : Vector UInt8 40)
    (l : List Point) :
    ∑' b, Pr{let u ← ($ᵗ Vector UInt8 64 : ProbComp (Vector UInt8 64))}[u = b] *
        prfCost ε K (first20 b) l ≤ ε * (l.length : ℕ) := by
  classical
  have hq : Pr{let b ← ($ᵗ Vector UInt8 64 : ProbComp (Vector UInt8 64))}[
      SecretQueried key20Class (first20 b) l] ≤ (l.countP isKey20 : ℕ) * (1 / 2 ^ 160) := by
    have h := prEvent_secretQueried_le key20Class
      (ms := first20 <$> ($ᵗ Vector UInt8 64 : ProbComp (Vector UInt8 64)))
      prEvent_first20_map_le (l.filter isKey20)
    rw [prEvent_map, ← List.countP_eq_length_filter] at h
    refine (prEvent_mono _ _ _ fun b hb => ?_).trans h
    obtain ⟨t, ht, hs⟩ := hb
    refine ⟨t, List.mem_filter.mpr ⟨ht, ?_⟩, hs⟩
    cases t <;> simp [key20Class] at hs
    rfl
  calc ∑' b, Pr{let u ← ($ᵗ Vector UInt8 64 : ProbComp (Vector UInt8 64))}[u = b] *
        prfCost ε K (first20 b) l
      ≤ ∑' b, Pr{let u ← ($ᵗ Vector UInt8 64 : ProbComp (Vector UInt8 64))}[u = b] *
          (ε * (l.countP unkeyed : ℕ) +
            if SecretQueried key20Class (first20 b) l then 1 else 0) :=
        tsum_le_tsum fun b => mul_le_mul_right (prfCost_le ε K (first20 b) l) _
    _ = ε * (l.countP unkeyed : ℕ) +
          Pr{let b ← ($ᵗ Vector UInt8 64 : ProbComp (Vector UInt8 64))}[
            SecretQueried key20Class (first20 b) l] := by
        simp only [mul_add]
        rw [tsum_add, tsum_prEvent_mul_of_const_on_support _ fun _ _ => rfl,
          ← prEvent_eq_tsum_indicator]
    _ ≤ ε * (l.countP unkeyed : ℕ) + (l.countP isKey20 : ℕ) * ε :=
        add_le_add le_rfl (hq.trans (mul_le_mul_right hε _))
    _ = ε * ((l.countP unkeyed + l.countP isKey20 : ℕ) : ℝ≥0∞) := by
        rw [Nat.cast_add, mul_add, mul_comm ε (l.countP isKey20 : ℝ≥0∞)]
    _ ≤ ε * (l.length : ℕ) :=
        mul_le_mul_right (Nat.cast_le.mpr (countP_unkeyed_add_countP_isKey20_le l)) ε

/-- **The expected cost after the seed derivations.** For an adversary of cost at most `q` and
`ε ≥ 2^-160`: with SK.prf the first 20 bytes of 64 uniform bytes `b`, from the cache that the
main cache with the parameter hash and a side cache stand for under the secret `K`, the expected
cost of the log of the experiment after the seed derivations is at most `q * ε`. -/
theorem tsum_prfCost_tail_le (hA : A.QueryBound q qs) (mode : Mode) {ε : ℝ≥0∞}
    (hε : 1 / 2 ^ 160 ≤ ε) (K : Vector UInt8 40) (S s : Node) (h : Vector UInt8 64)
    (side : Vector UInt8 64 → hashSpec.QueryCache) :
    ∑' b, Pr{let u ← ($ᵗ Vector UInt8 64 : ProbComp (Vector UInt8 64))}[u = b] *
        ∑' z, Pr{let u ← (simulateQ logImplQ (bodyH ownedHashes
                  (keyGenTail (ownedHashes .keyGen) mode S s (first20 b)) A K S)).run
                  (mergeCache key40Class K
                    ((∅ : hashSpec.QueryCache).cacheQuery Call.paramHash.point h) (side b),
                    [])}[u = z] *
          prfCost ε z.1.K z.1.sk.skPrf z.2.2 ≤ q * ε := by
  have hb : ∀ b : Vector UInt8 64,
      ∑' z, Pr{let u ← (simulateQ logImplQ (bodyH ownedHashes
                (keyGenTail (ownedHashes .keyGen) mode S s (first20 b)) A K S)).run
                (mergeCache key40Class K
                  ((∅ : hashSpec.QueryCache).cacheQuery Call.paramHash.point h) (side b),
                  [])}[u = z] *
          prfCost ε z.1.K z.1.sk.skPrf z.2.2 =
        ∑' z, Pr{let u ← (simulateQ (oblImpl key20Class) (bodyH ownedHashes
                    (keyGenTail (ownedHashes .keyGen) mode S s (Vector.replicate 20 0))
                    A K S)).run
                    ((∅ : hashSpec.QueryCache).cacheQuery Call.paramHash.point h, ∅, [])}[
                  u = z] *
          prfCost ε K (first20 b) z.2.2.2 := fun b => by
    rw [tsum_prfCost_tail_mergeCache mode ε K S s (first20 b)
        (fun t ht => paramCache_apply_of_ne h (by
          rintro rfl
          simp [key40Class, Call.point] at ht)) (side b),
      tsum_prfCost_tail_eq_obl mode ε K S s (first20 b) (Vector.replicate 20 0)
        (fun t ht => paramCache_apply_of_ne h (by
          rintro rfl
          simp [key20Class, Call.point] at ht))]
  simp only [hb]
  refine (tsum_mul_tsum_mul_comm _ _
    fun (b : Vector UInt8 64) (z : Transcript × OblState) =>
      prfCost ε K (first20 b) z.2.2.2).trans_le ?_
  refine tsum_prEvent_mul_le_of_forall_mem_support _ fun z hz => ?_
  have hlen : z.2.2.2.length ≤ q := by
    simpa using length_log_le_of_mem_support_oblImpl key20Class
      (isQueryBoundP_bodyH hA (isQueryBoundP_keyGenTail_owned mode S _ _) K S)
      ((∅ : hashSpec.QueryCache).cacheQuery Call.paramHash.point h, ∅, []) z hz
  refine (tsum_first20_prfCost_le hε K z.2.2.2).trans ?_
  rw [mul_comm]
  exact mul_le_mul_left (Nat.cast_le.mpr hlen) ε

/-! ## The expected cost of the query log -/

/-- **The expected cost of the query log.** For an adversary of cost at most `q`, in both key
modes, and `ε ≥ 2^-160`: the expectation of `prfCost ε K SK.prf` of the log of the hash queries
of the adversary and of the final verification is at most `q * ε`. -/
theorem tsum_prfCost_directRunL_le (hA : A.QueryBound q qs) (mode : Mode) {ε : ℝ≥0∞}
    (hε : 1 / 2 ^ 160 ≤ ε) :
    ∑' z, Pr{let u ← directRunL mode A}[u = z] * prfCost ε z.1.K z.1.sk.skPrf z.2.2 ≤ q * ε := by
  rw [directRunL_eq, tsum_prEvent_bind_mul]
  refine tsum_prEvent_mul_le_of_forall_mem_support _ fun K _ => ?_
  rw [tsum_prEvent_bind_mul]
  refine tsum_prEvent_mul_le_of_forall_mem_support _ fun S _ => ?_
  obtain ⟨side, hrun⟩ := run_logImplQ_directBody mode A K S
  rw [hrun, tsum_prEvent_bind_mul]
  refine tsum_prEvent_mul_le_of_forall_mem_support _ fun h _ => ?_
  rw [tsum_prEvent_bind_mul]
  refine tsum_prEvent_mul_le_of_forall_mem_support _ fun a _ => ?_
  rw [tsum_prEvent_bind_mul]
  exact tsum_prfCost_tail_le hA mode hε K S (first20 a) h (side h a)

end BonsaiProof.ROM
