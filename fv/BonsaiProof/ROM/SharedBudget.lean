import BonsaiProof.ROM.JointPotential
import BonsaiProof.ROM.CollisionBound
import BonsaiProof.ROM.SiblingPreimage
import BonsaiProof.ROM.CoverageCustodyBound

/-!
# Shared budget: the events of the run that share one query budget

The events of the direct finish that are hits of a value fixed before the adversary runs, by a
fresh answer to a query of the adversary or of the final verification, bounded together: every
such query is charged once.

The declarations other than the two headlines are in the namespace `Shared`.

**Headlines.**

- `prEvent_targetWin_le`, both key modes: the probability that the adversary's output shows a
  collision of F, H or T, a digit-hash collision or the preimage of a derived sibling is at most
  `q / 2^160`. The direct finish bounds the three classes by `q / 2^160` each
  (`prEvent_collisionWin_le`, `prEvent_residualWin_digitCollision_le`,
  `prEvent_residualWin_siblingPreimage_le`).
- `prEvent_targetWin_or_guess_le`, custody keys: the same three events, or a guessed randomizer
  (`Coverage.linkG`, the second event of `Coverage.events_of_coveredWin`), with probability at
  most `q / 2^160`.

**One target per point.** At the end of the phase before the adversary, the state `s₁` fixes at
most one target node for every point (`jointTarget`):

1. at a digit-hash point, the digit hash of the accepted counter of the one-time key with that
   address (`Digit.digitTarget`);
2. at a point of H at the address of a derived sibling, the value of that sibling (`sibTarget`,
   which is `Sibling.siblingTarget` at these addresses only);
3. at any other point of F, H or T, the node at the point with the same role and address that
   `s₁` holds (`collTarget`).

A digit-hash point is no point of F, H or T: the three classes are read off the call that the
point decodes to (`Encodings.decode`), and a point that decodes to a digit-hash call is a point
of BLAKE2s with the personalization `[WOT]` (`Encodings.blake2s_of_decode_G`, R1). No honest
computation evaluates H at the address of a derived sibling
(`Sibling.ne_siblingCall_of_honest`). So each of the three events is a fresh answer of a
non-honest query whose node is the target of its point (`freshHit_of_targetWin`): the forged
call is cached, it was not sampled by an honest owner (R5, `honestUnique_instrumented`), and so
it was sampled after the phase.

**The guessed randomizer.** The pairs of `linkG` are a randomizer point of the signing oracle and
an older point of the first digest stage I that the adversary sampled, and each such point of I
is in at most one pair. A message-dependent point (randomizer, I, D) has no target (`JointHit`
excludes it), so the potential of the targets charges the non-honest samples at the other points
and the potential of the pairs those at points of I (`count_le`).
`prEvent_freshHit_or_pairHit_le` adds the two potentials.

**Regular keys.** `BonsaiProof/ROM/SharedRegular.lean` charges the accepted randomizers of a
regular key and the target hits to one budget in the same way: the potential of the accepted
randomizers grows only at the points of the digest D.

**The query keyed by SK.prf.** Its probability is bounded in another experiment, the oblivious run
for SK.prf. `BonsaiProof/ROM/SharedPrf.lean` charges it to the budget of the events above, through
the query log.

**What does not share the budget.** The hidden-input events are bounded in another experiment
(the label games), and the covered digests have a rate that depends on the signing history.
Each of the two keeps its own term in the bounds of `BonsaiProof/ROM/SharedAssembly.lean`.
-/

open OracleSpec OracleComp ENNReal

namespace BonsaiProof.ROM

open BonsaiSpec.Scheme BonsaiSpec.Security.Oracle BonsaiSpec.Security.Games BonsaiProof.Scheme
  BonsaiProof.StandardModel BonsaiProof.ROM.Coverage

attribute [local irreducible] allPositions

namespace Shared

/-! ## Points with a target are not message-dependent points -/

section Classes

variable {S : Node} {p : Point}

theorem not_msg_of_digitTweak {w : Node × Address} (h : Digit.digitTweak p = some w) :
    isMsgPoint p = false := by
  unfold Digit.digitTweak at h
  split at h
  · rename_i hdec
    simp [isMsgPoint, pointRole, hdec, Encodings.role]
  · cases h

theorem not_msg_of_hTweak {w : Node × Address} (h : Sibling.hTweak p = some w) :
    isMsgPoint p = false := by
  unfold Sibling.hTweak at h
  split at h
  · rename_i hdec
    simp [isMsgPoint, pointRole, hdec, Encodings.role]
  · cases h

theorem digitTweak_of_hTweak {w : Node × Address} (h : Sibling.hTweak p = some w) :
    Digit.digitTweak p = none := by
  unfold Sibling.hTweak at h
  split at h
  · rename_i hdec
    simp [Digit.digitTweak, hdec]
  · cases h

theorem not_msg_of_callTweak (h : (callTweak S p).isSome = true) : isMsgPoint p = false := by
  cases hdec : Encodings.decode p with
  | none => simp [callTweak, hdec] at h
  | some c => cases c <;> simp_all [isMsgPoint, pointRole, callTweak, Encodings.role]

theorem digitTweak_of_callTweak (h : (callTweak S p).isSome = true) :
    Digit.digitTweak p = none := by
  cases hdec : Encodings.decode p with
  | none => simp [Digit.digitTweak, hdec]
  | some c => cases c <;> simp_all [Digit.digitTweak, callTweak]

/-- A point of the first digest stage is a message-dependent point. -/
theorem isMsgPoint_of_iArgs {a : Node × Bytes} (h : Coverage.iArgs p = some a) :
    isMsgPoint p = true := by
  unfold Coverage.iArgs at h
  split at h
  · rename_i hd
    simp [isMsgPoint, pointRole, hd, Encodings.role]
  · cases h

end Classes

/-! ## The joint target -/

open Classical in
/-- **The target at the address of a derived sibling**: `Sibling.siblingTarget`, at the
addresses of the derived siblings of the key only. No honest computation evaluates H at such an
address. -/
noncomputable def sibTarget (H : Hashes Id) (sk : SecretKey) (w : Node × Address) : Option Node :=
  if ∃ (p : Position) (h : ℕ), builtHeight sk.mode p.layer ≤ h ∧ h < height p.layer ∧
      w.2 = p.treeNode h 1 then
    Sibling.siblingTarget H sk.toSeeds w
  else none

/-- **The collision target of a point**: the node at a logged point of the state `s₁` with the
role and address of the point, for a point of F, H or T under the public seed `S`. -/
def collTarget (S : Node) (s₁ : OwnedCache Owner hashSpec) (p : Point) : Option Node :=
  (callTweak S p).bind fun w =>
    (s₁.log.find? fun e => decide (callTweak S e.2 = some w)).bind fun e =>
      (s₁.cache e.2).map (nodeTag e.2)

/-- **The joint target of a point**, designated by the state `s₁` at the end of the phase before
the adversary, for the key `sk`: the digit hash of the accepted counter at a digit-hash point,
the derived sibling at a point of H at its address, and otherwise the node at the point of `s₁`
with the same role and address. -/
noncomputable def jointTarget (sk : SecretKey) (s₁ : OwnedCache Owner hashSpec) (p : Point) :
    Option Node :=
  match (Digit.digitTweak p).bind
      (Digit.digitTarget (Hashes.ofTable (tableOf s₁.cache)) sk.toSeeds) with
  | some v => some v
  | none =>
    match (Sibling.hTweak p).bind (sibTarget (Hashes.ofTable (tableOf s₁.cache)) sk) with
    | some v => some v
    | none => collTarget sk.S s₁ p

/-- **A hit of the joint target.** The node of the answer `u` at the point `t` is the joint
target of `t`, and `t` is not a message-dependent point: no point of a randomizer, of the first
digest stage I or of the digest D. -/
def JointHit (sk : SecretKey) (s₁ : OwnedCache Owner hashSpec) (t : Point)
    (u : hashSpec.Range t) : Prop :=
  isMsgPoint t = false ∧ jointTarget sk s₁ t = some (nodeTag t u)

variable {sk : SecretKey} {s₁ : OwnedCache Owner hashSpec} {p : Point} {v : Node}

theorem jointTarget_of_digit
    (hd : (Digit.digitTweak p).bind
      (Digit.digitTarget (Hashes.ofTable (tableOf s₁.cache)) sk.toSeeds) = some v) :
    jointTarget sk s₁ p = some v := by
  simp only [jointTarget, hd]

theorem jointTarget_of_sibling (hd : Digit.digitTweak p = none)
    (hs : (Sibling.hTweak p).bind (sibTarget (Hashes.ofTable (tableOf s₁.cache)) sk) = some v) :
    jointTarget sk s₁ p = some v := by
  simp only [jointTarget, hd, hs, Option.bind_none]

theorem jointTarget_of_coll (hd : Digit.digitTweak p = none)
    (hs : (Sibling.hTweak p).bind (sibTarget (Hashes.ofTable (tableOf s₁.cache)) sk) = none) :
    jointTarget sk s₁ p = collTarget sk.S s₁ p := by
  simp only [jointTarget, hd, hs, Option.bind_none]

/-- The node of a fresh answer is the joint target of its point with probability at most
`2^-160`. -/
theorem prEvent_jointHit_le (sk : SecretKey) (s₁ : OwnedCache Owner hashSpec) (t : Point) :
    Pr{let u ← ($ᵗ hashSpec.Range t : ProbComp (hashSpec.Range t))}[JointHit sk s₁ t u] ≤
      1 / 2 ^ 160 := by
  cases h : jointTarget sk s₁ t with
  | none =>
    refine (prEvent_eq_zero_of_forall_mem_support _ _ fun u _ hu => ?_).le.trans zero_le
    rw [hu.2] at h
    cases h
  | some v =>
    refine (prEvent_mono _ _ (fun u => nodeTag t u = v) fun u hu => ?_).trans
      (prEvent_nodeTag_le t v)
    rw [hu.2] at h
    exact (Option.some.inj h)

/-! ## The three events are hits of the joint target -/

section Hits

variable {mode : Mode} {A : Adversary}
  {y : (Vector UInt8 40 × Node × SecretKey) × OwnedCache Owner hashSpec}
  {z : Transcript × OwnedCache Owner hashSpec}

/-- The content of a collision of two calls of F, H or T under a table: the forged call has the
role, the public seed and the address of the honest one, differs from it, and has the same
node. -/
theorem collision_tweaked {f : QueryImpl hashSpec Id} {c c' : Call}
    (hc : Collision (Hashes.ofTable f) c c') (ht : IsTweaked c) {S : Node}
    (hS : Encodings.OfSeed S c) :
    IsTweaked c' ∧ Encodings.OfSeed S c' ∧ Encodings.tweak c = Encodings.tweak c' ∧ c' ≠ c ∧
      nodeTag c'.point (f c'.point) = nodeTag c.point (f c.point) := by
  cases hc with
  | F S' A X X' ne eq => exact ⟨.inl rfl, hS, rfl, fun h => ne (by injection h), eq⟩
  | G S' A V c V' c' ne eq => simp [IsTweaked, Encodings.role] at ht
  | H S' A L R L' R' ne eq =>
    exact ⟨.inr (.inl rfl), hS, rfl, fun h => ne (by injection h with _ _ hL hR; rw [hL, hR]), eq⟩
  | T S' A X X' ne eq => exact ⟨.inr (.inr rfl), hS, rfl, fun h => ne (by injection h), eq⟩

/-- **A collision of F, H or T is a hit of the joint target.** The honest call is cached at the
end of the phase before the adversary, and the forged call is a fresh sample of a non-honest
owner (R5). -/
theorem freshHit_of_collisionWin (hy : y ∈ support (directPrefix mode))
    (hz : z ∈ support (directSuffix A y)) (h : CollisionWin z) :
    FreshHit Owner.honest y.2 (JointHit y.1.2.2 y.2) z.2 := by
  have hzd := mem_support_directRun hy hz
  have hp := directPrefix_facts hy
  have hstruct := hp.settled
  rw [← sk_of_mem_support_directSuffix hz] at hstruct ⊢
  have hS : z.1.sk.S = z.1.S := (sk_S_mode_of_mem_support hzd).1
  obtain ⟨hlogsuf, hle⟩ := directSuffix_le hz
  obtain ⟨f, M', σ, hf, hM', hσ, hver, honest, forged, hcoll, hpath, hforged⟩ := h
  have hfy : y.2.cache.AgreesWithFn f := agreesWithFn_of_le hle hf
  -- the honest call is cached at the end of the phase, with an honest owner
  obtain ⟨qh, hqh, hqp⟩ := path_evaluated (Hashes.ofTable f) _ _ hpath
  have htr := ((natural_structureAt _ _).trace_of_ofCache
    (hstruct (positionJ (messageDigest (Hashes.ofTable f) σ.R z.1.sk.publicKey M').run))
    hfy).2
  have hyc : (y.2.cache honest.point).isSome = true := by
    rw [← hqp, htr qh (mem_trace.mp hqh)]
    rfl
  obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp hyc
  obtain ⟨o₁, ho₁⟩ := hp.covered _ hyc
  have hoh₁ : o₁.honest = true := hp.honest _ ho₁
  have hmem₁ : (o₁, honest.point) ∈ z.2.log := hlogsuf.subset ho₁
  -- the forged call is cached at the end of the run
  have hcached := cached_of_verify_evaluated hzd hf hM' hσ
    (forged_evaluated (Hashes.ofTable f) z.1.sk.publicKey M' σ hver hforged)
  obtain ⟨u', hu'⟩ := Option.isSome_iff_exists.mp hcached
  have hSh : Encodings.OfSeed z.1.sk.S honest := hpath.ofSeed
  obtain ⟨ht', hS', htw, hne, htag⟩ := collision_tweaked hcoll hpath.isTweaked hSh
  rw [hfy hu, hf hu'] at htag
  have htwh := callTweak_of_isTweaked hSh hpath.isTweaked
  have htwf := callTweak_of_isTweaked hS' ht'
  have hsomef : (callTweak z.1.sk.S forged.point).isSome = true := by
    rw [htwf.1]
    exact htwf.2
  have hU := honestUnique_instrumented hzd
  rw [← hS] at hU
  have hsame : ∀ e ∈ y.2.log, callTweak z.1.sk.S e.2 = callTweak z.1.sk.S honest.point →
      e.2 = honest.point := fun e he htwe =>
    hU e (hlogsuf.subset he) _ hmem₁ (hp.honest _ he) hoh₁
      (by rw [htwe, htwh.1]; exact htwh.2) htwe
  obtain ⟨o, ho, hfresh⟩ := logged_after_prefix hy hz hcached
  cases hoh : o.honest with
  | true =>
    exfalso
    have hpt := hU _ hmem₁ _ ho hoh₁ hoh (by rw [htwh.1]; exact htwh.2)
      (by rw [htwh.1, htwf.1, htw])
    exact hne (Encodings.point_injective hpt.symm)
  | false =>
    refine ⟨(o, forged.point), ho, hoh, hfresh hoh, u', hu', not_msg_of_callTweak hsomef, ?_⟩
    -- no derived sibling has the address of the forged call
    have hsib : (Sibling.hTweak forged.point).bind
        (sibTarget (Hashes.ofTable (tableOf y.2.cache)) z.1.sk) = none := by
      cases hh : Sibling.hTweak forged.point with
      | none => rfl
      | some w =>
        rw [Sibling.hTweak, Encodings.decode_point forged] at hh
        obtain ⟨S₁, A₁, L, R, rfl⟩ : ∃ S₁ A₁ L R, forged = .H S₁ A₁ L R := by
          cases forged <;> first | exact ⟨_, _, _, _, rfl⟩ | cases hh
        obtain rfl := Option.some.inj hh
        change sibTarget _ _ (S₁, A₁) = none
        unfold sibTarget
        refine ite_eq_right ?_
        rintro ⟨p, h, hb, hh', hw⟩
        cases honest with
        | H S₀ A₀ L₀ R₀ =>
          simp only [Encodings.tweak, Encodings.address, Encodings.role, Option.map_some,
            Option.some.injEq, Prod.mk.injEq, true_and] at htw
          have hS₀ : S₀ = z.1.sk.S := hSh
          refine Sibling.ne_siblingCall_of_honest hzd hmem₁ hoh₁ p L₀ R₀ hb hh' ?_
          have hw' : A₁ = p.treeNode h 1 := hw
          rw [hS₀, htw, hw']
        | _ => simp [Encodings.tweak, Encodings.address, Encodings.role] at htw
    rw [jointTarget_of_coll (digitTweak_of_callTweak hsomef) hsib]
    -- the collision target is the node of the honest call
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp htwh.2
    have htwf' : callTweak z.1.sk.S forged.point = some w := by rw [htwf.1, ← htw, hw]
    have htwh' : callTweak z.1.sk.S honest.point = some w := by rw [htwh.1, hw]
    unfold collTarget
    rw [htwf', Option.bind_some]
    cases hfind : y.2.log.find? fun e => decide (callTweak z.1.sk.S e.2 = some w) with
    | none =>
      have := List.find?_eq_none.mp hfind _ ho₁
      simp [htwh'] at this
    | some e =>
      have he := List.mem_of_find?_eq_some hfind
      have hpe : callTweak z.1.sk.S e.2 = some w := by simpa using List.find?_some hfind
      obtain ⟨oe, pe⟩ := e
      obtain rfl : pe = honest.point := hsame _ he (hpe.trans htwh'.symm)
      simp only [Option.bind_some, hu, Option.map_some]
      exact congrArg some htag.symm

/-- **The three events are hits of the joint target.** In a run of the direct finish, split at
the end of the phase before the adversary into the state `y.2` and the rest: if the adversary's
output shows a collision of F, H or T, a digit-hash collision or the preimage of a derived
sibling, then a point sampled after `y.2` by a query with a non-honest owner, which is no
message-dependent point, has the joint target of `y.2` as the node of its answer. -/
theorem freshHit_of_targetWin (hy : y ∈ support (directPrefix mode))
    (hz : z ∈ support (directSuffix A y))
    (h : CollisionWin z ∨ ResidualWin .digitCollision z ∨ ResidualWin .siblingPreimage z) :
    FreshHit Owner.honest y.2 (JointHit y.1.2.2 y.2) z.2 := by
  rcases h with h | h | h
  · exact freshHit_of_collisionWin hy hz h
  · obtain ⟨e, he, hn, hnone, u, hu, w, hw, ht⟩ := Digit.targetHit_of_residualWin hy hz h
    exact ⟨e, he, hn, hnone, u, hu, not_msg_of_digitTweak hw,
      jointTarget_of_digit (by rw [hw]; exact ht)⟩
  · obtain ⟨p, h', L, R, o, hb, hh, ho, hoh, hnone, u, hu, htgt⟩ :=
      Sibling.siblingHit_of_residualWin hy hz h
    rw [← sk_of_mem_support_directSuffix hz]
    have htw := Sibling.hTweak_point z.1.sk.S (p.treeNode h' 1) L R
    refine ⟨(o, _), ho, hoh, hnone, u, hu, not_msg_of_hTweak htw,
      jointTarget_of_sibling (digitTweak_of_hTweak htw) ?_⟩
    rw [htw]
    change sibTarget _ _ _ = _
    rw [sibTarget, ite_eq_left ⟨p, h', hb, hh, rfl⟩]
    exact htgt

end Hits

/-! ## The guessed randomizers of a custody key -/

section Guess

variable {A : Adversary} {q qs : ℕ}
  {y : (Vector UInt8 40 × Node × SecretKey) × OwnedCache Owner hashSpec}
  {z : Transcript × OwnedCache Owner hashSpec}

/-- At the end of the phase before the adversary no randomizer is guessed: every logged point
has an honest owner. -/
theorem not_guess_prefix {mode : Mode} (hy : y ∈ support (directPrefix mode)) :
    ¬ PairHit Coverage.linkG Coverage.hitG y.2 := by
  refine not_pairHit_of_pairCount_eq_zero (Nat.le_zero.mp ?_)
  refine (pairCount_le_mul (fun e => Owner.honest e.1) (fun e => !Owner.honest e.1)
    (fun e e' h => ⟨(Coverage.linkG_spec h).1, by simp [(Coverage.linkG_spec h).2.1]⟩)
    y.2.log).trans (le_of_eq ?_)
  have h0 : y.2.log.countP (fun e => !Owner.honest e.1) = 0 := (directPrefix_facts hy).count
  rw [h0, Nat.mul_zero]

/-- **One budget for the targets and the guessed randomizers.** In a run of the direct finish of
a custody key for an adversary of cost at most `q`, split at the end of the phase before the
adversary: the fresh samples of non-honest owners at points that are not message-dependent, and
the pairs of a randomizer point and an older point of the first digest stage, are together at
most `q`. Every query of the adversary to the first digest stage is paired with at most one
randomizer point. -/
theorem count_le (hA : A.QueryBound q qs) (hy : y ∈ support (directPrefix .custody))
    (hz : z ∈ support (directSuffix A y)) :
    freshClassCount Owner.honest (fun t => !isMsgPoint t) y.2 z.2 +
      pairCount Coverage.linkG z.2.log ≤ q := by
  have hzd := mem_support_directRun hy hz
  obtain ⟨hs, hinv, hF⟩ := Coverage.run_facts hzd
  rw [sk_of_mem_support_directSuffix hz] at hinv
  have hq : otherCount Owner.honest z.2 ≤ q := by
    have h := otherCount_le_of_mem_support_run Owner.honest
      (isQueryBoundP_instrumented hA .custody directPre fun _ => pure ()) OwnedCache.empty hzd
    simpa [otherCount, OwnedCache.empty] using h
  have hpair : pairCount Coverage.linkG z.2.log ≤
      z.2.log.countP fun e => !Owner.honest e.1 && isMsgPoint e.2 := by
    refine pairCount_le_of_unique _ (fun e e' h => ?_) z.2.log hs.nodup_log
      fun e₁ h₁ e₂ h₂ e' hl₁ hl₂ => ?_
    · obtain ⟨-, h2, -, M, R, -, hi⟩ := Coverage.linkG_spec h
      simp [h2, isMsgPoint_of_iArgs hi]
    · obtain ⟨ho₁, -, -, M₁, R₁, hr₁, hi₁⟩ := Coverage.linkG_spec hl₁
      obtain ⟨ho₂, -, -, M₂, R₂, hr₂, hi₂⟩ := Coverage.linkG_spec hl₂
      obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj (hi₁.symm.trans hi₂))
      exact (Coverage.randPt_of_randMsg (o := e₁.1) (p := e₁.2) hinv hF h₁ ho₁ hr₁).trans
        (Coverage.randPt_of_randMsg (o := e₂.1) (p := e₂.2) hinv hF h₂ ho₂ hr₂).symm
  refine (add_le_add (freshClassCount_le Owner.honest _ y.2 z.2) hpair).trans
    ((countP_add_countP_le z.2.log _ _ (fun e => !Owner.honest e.1) (fun e _ h => ?_)
      (fun e _ h => ?_) fun e _ h h' => ?_).trans hq)
  · simp only [Bool.and_eq_true] at h
    exact h.1
  · simp only [Bool.and_eq_true] at h
    exact h.1
  · simp only [Bool.and_eq_true, Bool.not_eq_true'] at h h'
    rw [h.2] at h'
    exact absurd h'.2 (by simp)

end Guess

end Shared

/-! ## The bounds -/

section Bounds

variable {mode : Mode} {A : Adversary} {q qs : ℕ}

/-- **An event bounded after the phase before the adversary.** A bound on an event that holds on
the rest of the run from every state at the end of the phase holds on the run of the direct
finish. -/
theorem prEvent_directRun_le_of_suffix {E : Transcript × OwnedCache Owner hashSpec → Prop}
    {b : ℝ≥0∞}
    (h : ∀ y ∈ support (directPrefix mode), Pr{let z ← directSuffix A y}[E z] ≤ b) :
    Pr{let z ← directRun mode A}[E z] ≤ b := by
  rw [directRun_eq_prefix_bind]
  exact prEvent_bind_le_of_forall_le_of_support _ _ _ h

/-- **The three classes of target hits, on one budget.** For an adversary of cost at most `q`, in
the run of the direct finish of either key mode: the probability that the adversary's output
shows a collision of F, H or T, a digit-hash collision or the preimage of a derived sibling is at
most `q / 2^160`. Each query of the adversary or of the final verification is charged once: its
point has at most one target. -/
theorem prEvent_targetWin_le (hA : A.QueryBound q qs) :
    Pr{let z ← directRun mode A}[
        CollisionWin z ∨ ResidualWin .digitCollision z ∨ ResidualWin .siblingPreimage z] ≤
      q / 2 ^ 160 := by
  refine prEvent_directRun_le_of_suffix fun y hy => ?_
  have h := prEvent_freshHit_le (honest := Owner.honest) (hit := Shared.JointHit y.1.2.2 y.2)
    (ε := 1 / 2 ^ 160) (Shared.prEvent_jointHit_le _ _)
    (instrumentedSuffix A (fun _ => pure ()) y.1) (isQueryBoundP_instrumentedSuffix hA _ _)
    (directPrefix_facts hy).logged
  rw [mul_one_div] at h
  exact (prEvent_mono_of_support _ _ _ fun z hz hE => Shared.freshHit_of_targetWin hy hz hE).trans h

/-- **The target hits and the guessed randomizers of a custody key, on one budget.** For an
adversary of cost at most `q`, in the run of the direct finish of a custody key: the probability
that the adversary's output shows a collision of F, H or T, a digit-hash collision or the
preimage of a derived sibling, or that a randomizer is guessed (the signing oracle samples the
randomizer of a message, and a query of the adversary to the first digest stage for that message
and that randomizer is older), is at most `q / 2^160`. A query to the first digest stage is
charged for the randomizer of its message, and every other query for the target of its point. -/
theorem prEvent_targetWin_or_guess_le (hA : A.QueryBound q qs) :
    Pr{let z ← directRun .custody A}[
        (CollisionWin z ∨ ResidualWin .digitCollision z ∨ ResidualWin .siblingPreimage z) ∨
          PairHit Coverage.linkG Coverage.hitG z.2] ≤ q / 2 ^ 160 := by
  refine prEvent_directRun_le_of_suffix fun y hy => ?_
  have hp := directPrefix_facts hy
  have h := prEvent_freshHit_or_pairHit_le (honest := Owner.honest)
    (cls := fun t => !isMsgPoint t) (hitF := Shared.JointHit y.1.2.2 y.2)
    (link := Coverage.linkG) (hitP := Coverage.hitG) (ε := 1 / 2 ^ 160)
    (Shared.prEvent_jointHit_le _ _) (fun t u h => by simp [h.1]) Coverage.hitG_le
    (instrumentedSuffix A (fun _ => pure ()) y.1) hp.logged (Shared.not_guess_prefix hy)
    (N := q) fun z hz => Shared.count_le hA hy hz
  rw [mul_one_div] at h
  refine (prEvent_mono_of_support _ _ _ fun z hz hE => ?_).trans h
  exact hE.imp (Shared.freshHit_of_targetWin hy hz) id

end Bounds

end BonsaiProof.ROM
