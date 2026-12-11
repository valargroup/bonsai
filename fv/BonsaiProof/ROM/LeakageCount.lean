import BonsaiProof.ROM.CoverageRegularSearch
import BonsaiProof.ROM.DigestUniform

/-!
# The count of rejected randomizers and the accepted digest (PROB1 for the leakage statement)

The trace of the signer leaks the number of rejected randomizer candidates
(`BonsaiProof/Scheme/Leakage.lean`). In the random-oracle model, the accepted digest of the
randomizer search of a regular key is independent of that number and of the accepted randomizer, and
uniform on the digests with a live position, whenever the search accepts at a randomizer at which no
live digest was cached before.

- `liveWeight d` is the uniform law on the live digests: `2^-503` on each of the `2^503` digests
  with a live position, and zero elsewhere (`liveWeight_eq_cond`, `tsum_liveWeight`).
- `LiveIn sk L s`: every live digest that the state `s` caches for the key is at a randomizer of
  the set `L`. `liveAt sk s` is the least such set: the accepted randomizers of the earlier
  signing queries and the randomizers at which a query of the adversary found a live digest.
- `prEvent_search_digest`, the factorization: from a state with `LiveIn sk L s`, for every event
  `P` on the accepted counter and the accepted randomizer that holds only outside `L`, and every
  digest `d`,
  `Pr[P, digest = d] = Pr[P] · liveWeight d`.
  The search is that of the signing oracle, `searchFrom (randomizerCandidate signH sk M) fuel c`,
  from any counter with any number of candidates; `signH` is the hash family with which the
  signing oracle of the experiment runs `sign` (`Coverage.simulateQ_ownedRomImpl_tagged`). No
  freshness of the randomizer points and of the first-stage points is assumed, and the state is
  arbitrary.
- `prEvent_findRandomizer_count`: for `findRandomizer` from every state `s`, with the event that
  the search rejects exactly `n` candidates and accepts outside `liveAt sk s`.
- `prEvent_findRandomizer_count_fresh`: from a state that caches no live digest for the key, with
  no exception: `Pr[count = n, digest = d] = Pr[count = n] · liveWeight d`. Conditioned on the
  count, the accepted digest is uniform on the live digests.

**Proof.** By induction on the number of candidates. A candidate asks its randomizer point, its
first-stage point and its digest point. If the digest point is cached, its digest is not live or
its randomizer is in `L`: the candidate is rejected, or it is accepted inside `L`, where `P` is
false. If the digest point is not cached, the digest is a uniform sample: the candidate is
accepted with a live digest, which has the law `liveWeight`, or rejected, and the rejected digest
is not live, so `LiveIn` holds for the next candidate.

**The exception.** The event that the search accepts at a randomizer of `L` is not covered. For
a finite `L` and a final state that is not dirty, its probability is at most the `K` of
`Coverage.prEvent_search_le`, which takes the same condition on `L` (`SearchInv.dead`); the
dirty states are the pair events of `BonsaiProof/ROM/CoverageRegularBound.lean`.

**Not proven.** The independence of the count and the accepted randomizer. It does not hold
from every state. Let the state cache a live digest of the message at the randomizer `R₁` and no
point at the randomizer `R₂`. A candidate with `R₁` is accepted, so the search rejects `n`
candidates and accepts `R₁` with probability `Pr[n rejected] · 2^-160`. A candidate with `R₂` is
accepted with probability `2^-9` the first time and never after a rejection, so the search
rejects `n` candidates and accepts `R₂` with probability
`Pr[n rejected, none with R₂] · 2^-160 · 2^-9`. The ratio of the two depends on `n`. The
dependence is of relative size `n / 2^160`. From a state that caches no randomizer point of the
candidates, no first-stage point of the message and no digest point, the randomizers are
exchangeable, which gives the independence; this argument is not formalized.
-/

open OracleSpec OracleComp ENNReal

namespace BonsaiProof.ROM

open BonsaiSpec.Scheme BonsaiSpec.Security.Oracle BonsaiSpec.Security.Games BonsaiProof.Scheme
  BonsaiProof.StandardModel BonsaiProof.ROM.Coverage BonsaiProof.ROM.Coverage

namespace Leakage

/-! ## The uniform law on the live digests -/

/-- The uniform law on the digests with a live position: `2^-503` on each of them. -/
noncomputable def liveWeight (d : Vector UInt8 64) : ℝ≥0∞ :=
  if LiveD d then (2 ^ 503 : ℝ≥0∞)⁻¹ else 0

/-- A uniform digest takes a given value with probability `2^-9 · 2^-503`. -/
theorem prEvent_unif64_eq (d : Vector UInt8 64) :
    Pr{let y ← unif64}[y = d] = 1 / 2 ^ 9 * (2 ^ 503 : ℝ≥0∞)⁻¹ := by
  have hcard : 2 ^ 300 * 2 ^ 212 = 2 ^ 9 * 2 ^ 503 := by rw [← pow_add, ← pow_add]
  rw [SampleableType.prEvent_uniformSample_eq_singleton, card_digest, hcard, Nat.cast_mul,
    Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, one_div,
    ENNReal.mul_inv (Or.inl (by positivity)) (Or.inl (by finiteness))]

/-- `liveWeight` is the law of a uniform digest conditioned on a live position. -/
theorem liveWeight_eq_cond (d : Vector UInt8 64) :
    liveWeight d =
      Pr{let y ← unif64}[y = d ∧ LiveD y] / Pr{let y ← unif64}[LiveD y] := by
  classical
  rw [prEvent_liveD, liveWeight]
  by_cases hd : LiveD d
  · have : Pr{let y ← unif64}[y = d ∧ LiveD y] = Pr{let y ← unif64}[y = d] :=
      prEvent_congr _ _ _ fun y => ⟨fun h => h.1, fun h => ⟨h, h ▸ hd⟩⟩
    rw [ite_eq_left hd, this, prEvent_unif64_eq, mul_comm, ENNReal.mul_div_cancel_right]
    · simp
    · simp
  · have : Pr{let y ← unif64}[y = d ∧ LiveD y] = 0 :=
      prEvent_eq_zero_of_forall_mem_support _ _ fun y _ h => hd (h.1 ▸ h.2)
    rw [ite_eq_right hd, this, ENNReal.zero_div]

/-- `liveWeight` has total mass one. -/
theorem tsum_liveWeight : ∑' d, liveWeight d = 1 := by
  classical
  have h : ∀ d, liveWeight d =
      (if LiveD d then Pr{let y ← unif64}[y = d] else 0) * 2 ^ 9 := fun d => by
    rw [liveWeight]
    split
    · rw [prEvent_unif64_eq, mul_comm, ← mul_assoc, one_div,
        ENNReal.mul_inv_cancel (by positivity) (by finiteness), one_mul]
    · rw [zero_mul]
  simp only [h]
  rw [ENNReal.tsum_mul_right, ← prEvent_eq_tsum_ite, prEvent_liveD, one_div,
    ENNReal.inv_mul_cancel (by positivity) (by finiteness)]

/-! ## Two steps of a factorization -/

/-- A factorization that holds after every outcome of a first step holds for the sequence. -/
theorem factor_bind {α β : Type} (mx : ProbComp α) (f : α → ProbComp β) (E G : β → Prop)
    (u : ℝ≥0∞) (h : ∀ a, Pr{let z ← f a}[E z] = Pr{let z ← f a}[G z] * u) :
    Pr{let z ← mx >>= f}[E z] = Pr{let z ← mx >>= f}[G z] * u := by
  rw [prEvent_bind_eq_tsum, prEvent_bind_eq_tsum, ← ENNReal.tsum_mul_right]
  exact tsum_congr fun a => by rw [h a, mul_assoc]

/-- **The accepting step.** After a uniform digest `d₀`: if `d₀` is live, the event `G` has
probability one or zero as `a` holds, and the event `E` holds exactly when moreover `d₀ = d`; if
`d₀` is not live, the factorization holds for the rest. Then the factorization holds for the
step. -/
theorem factor_accept {β : Type} (f : Vector UInt8 64 → ProbComp β) (E G : β → Prop)
    (d : Vector UInt8 64) (a : Prop) [Decidable a]
    (hE : ∀ d₀, LiveD d₀ → Pr{let z ← f d₀}[E z] = if a ∧ d₀ = d then 1 else 0)
    (hG : ∀ d₀, LiveD d₀ → Pr{let z ← f d₀}[G z] = if a then 1 else 0)
    (hdead : ∀ d₀, ¬ LiveD d₀ →
      Pr{let z ← f d₀}[E z] = Pr{let z ← f d₀}[G z] * liveWeight d) :
    Pr{let z ← unif64 >>= f}[E z] = Pr{let z ← unif64 >>= f}[G z] * liveWeight d := by
  classical
  rw [prEvent_bind_eq_tsum, prEvent_bind_eq_tsum, ← ENNReal.tsum_mul_right]
  have hL : ∀ d₀, Pr{let y ← unif64}[y = d₀] * Pr{let z ← f d₀}[E z] =
      (if d₀ = d then (if a ∧ LiveD d then Pr{let y ← unif64}[y = d] else 0) else 0) +
        (if LiveD d₀ then 0
          else Pr{let y ← unif64}[y = d₀] * Pr{let z ← f d₀}[G z] * liveWeight d) := fun d₀ => by
    by_cases hl : LiveD d₀
    · rw [hE d₀ hl]
      by_cases hd : d₀ = d
      · subst hd
        generalize Pr{let y ← unif64}[y = d₀] = w₀
        by_cases ha : a <;> simp [ha, hl]
      · generalize Pr{let y ← unif64}[y = d₀] = w₀
        generalize Pr{let y ← unif64}[y = d] = w₁
        simp [hd, hl]
    · rw [hdead d₀ hl]
      generalize Pr{let z ← f d₀}[G z] = g
      by_cases hd : d₀ = d
      · subst hd
        generalize Pr{let y ← unif64}[y = d₀] = w₀
        simp [hl, mul_assoc]
      · generalize Pr{let y ← unif64}[y = d₀] = w₀
        generalize Pr{let y ← unif64}[y = d] = w₁
        simp [hd, hl, mul_assoc]
  have hR : ∀ d₀, Pr{let y ← unif64}[y = d₀] * Pr{let z ← f d₀}[G z] * liveWeight d =
      (if LiveD d₀ then Pr{let y ← unif64}[y = d₀] else 0) *
          ((if a then 1 else 0) * liveWeight d) +
        (if LiveD d₀ then 0
          else Pr{let y ← unif64}[y = d₀] * Pr{let z ← f d₀}[G z] * liveWeight d) := fun d₀ => by
    by_cases hl : LiveD d₀
    · rw [hG d₀ hl]
      generalize Pr{let y ← unif64}[y = d₀] = w₀
      simp [hl]
    · generalize Pr{let y ← unif64}[y = d₀] = w₀
      generalize Pr{let z ← f d₀}[G z] = g
      simp [hl]
  rw [tsum_congr hL, tsum_congr hR, tsum_add, tsum_add, tsum_ite_eq,
    ENNReal.tsum_mul_right, ← prEvent_eq_tsum_ite, prEvent_liveD]
  congr 1
  by_cases ha : a
  · by_cases hd : LiveD d
    · rw [ite_eq_left ⟨ha, hd⟩, ite_eq_left ha, one_mul, liveWeight, ite_eq_left hd]
      exact prEvent_unif64_eq d
    · rw [ite_eq_right fun h => hd h.2, liveWeight, ite_eq_right hd, mul_zero, mul_zero]
  · rw [ite_eq_right fun h => ha h.1, ite_eq_right ha, zero_mul, mul_zero]

/-! ## The search -/

variable {sk : SecretKey} {M : Bytes} {L : Set Node}

/-- Every live digest that the state caches for the key is at a randomizer of `L`. -/
def LiveIn (sk : SecretKey) (L : Set Node) (s : OwnedCache Owner hashSpec) : Prop :=
  ∀ R x d, getD sk s R x = some d → LiveD d → R ∈ L

/-- The randomizers at which the state caches a live digest for the key: the accepted
randomizers of the earlier signing queries, and those at which a query of the adversary found a
live digest. -/
def liveAt (sk : SecretKey) (s : OwnedCache Owner hashSpec) : Set Node :=
  {R | ∃ x d, getD sk s R x = some d ∧ LiveD d}

theorem liveIn_liveAt (sk : SecretKey) (s : OwnedCache Owner hashSpec) :
    LiveIn sk (liveAt sk s) s := fun _ x d hd hl => ⟨x, d, hd, hl⟩

/-- The search accepts a counter and a randomizer with `P`, and the digest `d`. -/
def Accepts (P : UInt32 → Node → Prop) (d : Vector UInt8 64)
    (z : Option (UInt32 × Node × Vector UInt8 64) × OwnedCache Owner hashSpec) : Prop :=
  ∃ c R, P c R ∧ z.1 = some (c, R, d)

/-- The search accepts a counter and a randomizer with `P`, with any digest. -/
def AcceptsAny (P : UInt32 → Node → Prop)
    (z : Option (UInt32 × Node × Vector UInt8 64) × OwnedCache Owner hashSpec) : Prop :=
  ∃ c R d, P c R ∧ z.1 = some (c, R, d)

theorem askY_run_some {s : OwnedCache Owner hashSpec} {c : UInt32} {y : Vector UInt8 64}
    (h : getY sk s M c = some y) : (askY sk M c).run s = pure (y, s) :=
  ownedRomImpl_run_of_some (t := randAt sk M c) Owner.sign h

theorem LiveIn.addY {s : OwnedCache Owner hashSpec} (h : LiveIn sk L s) (c : UInt32)
    (y : Vector UInt8 64) : LiveIn sk L (addY sk s M c y) :=
  fun R x d hd => h R x d (getD_addY.symm.trans hd)

theorem LiveIn.addI {s : OwnedCache Owner hashSpec} (h : LiveIn sk L s) (R : Node)
    (x : Vector UInt8 64) : LiveIn sk L (addI sk s R M x) :=
  fun R' x' d hd => h R' x' d (getD_addI.symm.trans hd)

/-- A digest that is not live keeps the invariant. -/
theorem LiveIn.addD {s : OwnedCache Owner hashSpec} (h : LiveIn sk L s) (R : Node)
    (x d : Vector UInt8 64) (hd : ¬ LiveD d) : LiveIn sk L (addD sk s R x d) := by
  intro R' x' d' hd' hl
  by_cases he : R' = R ∧ x' = x
  · obtain ⟨rfl, rfl⟩ := he
    obtain rfl : d = d' := Option.some.inj (getD_addD_self.symm.trans hd')
    exact (hd hl).elim
  · refine h R' x' d' (Eq.trans (Eq.symm ?_) hd') hl
    exact record_cache_of_ne s .sign (dPt sk R x) _ fun hp => he (dPt_inj hp)

/-- The digest step: the factorization after the digest point of the candidate `c` with the
randomizer `R` and the first-stage digest `x`. -/
theorem prEvent_digest_step {P : UInt32 → Node → Prop} (hP : ∀ c R, P c R → R ∉ L)
    (d : Vector UInt8 64) {fuel : ℕ} {c : UInt32}
    (ih : ∀ s, LiveIn sk L s →
      Pr{let z ← (searchFrom (randomizerCandidate signH sk M) fuel (c + 1)).run s}[
          Accepts P d z] =
        Pr{let z ← (searchFrom (randomizerCandidate signH sk M) fuel (c + 1)).run s}[
          AcceptsAny P z] * liveWeight d)
    (R : Node) (x : Vector UInt8 64) {s : OwnedCache Owner hashSpec} (hs : LiveIn sk L s) :
    Pr{let z ← StateT.run (askD sk R x >>= searchRest sk M fuel c R) s}[Accepts P d z] =
      Pr{let z ← StateT.run (askD sk R x >>= searchRest sk M fuel c R) s}[AcceptsAny P z] *
        liveWeight d := by
  classical
  rw [StateT.run_bind]
  cases hd : getD sk s R x with
  | some d₀ =>
    rw [askD_run_some hd, pure_bind]
    unfold searchRest
    by_cases hl : LiveD d₀
    · -- a cached live digest: the randomizer is in `L`
      have hR : R ∈ L := hs R x d₀ hd hl
      rw [ite_eq_left hl, StateT.run_pure, prEvent_pure, prEvent_pure, ite_eq_right, ite_eq_right,
        zero_mul]
      · rintro ⟨c', R', d', hP', he⟩
        obtain ⟨-, he⟩ := Prod.mk.inj (Option.some.inj he)
        exact hP c' R' hP' ((Prod.mk.inj he).1 ▸ hR)
      · rintro ⟨c', R', hP', he⟩
        obtain ⟨-, he⟩ := Prod.mk.inj (Option.some.inj he)
        exact hP c' R' hP' ((Prod.mk.inj he).1 ▸ hR)
    · rw [ite_eq_right hl]
      exact ih s hs
  | none =>
    rw [askD_run_none hd, bind_map_left]
    refine factor_accept _ _ _ d (P c R) (fun d₀ hl => ?_) (fun d₀ hl => ?_) fun d₀ hl => ?_
    · unfold searchRest
      rw [ite_eq_left hl, StateT.run_pure, prEvent_pure]
      refine if_congr ⟨?_, ?_⟩ rfl rfl
      · rintro ⟨c', R', hP', he⟩
        simp only [Option.some.injEq, Prod.mk.injEq] at he
        obtain ⟨rfl, rfl, rfl⟩ := he
        exact ⟨hP', rfl⟩
      · rintro ⟨hP', rfl⟩
        exact ⟨c, R, hP', rfl⟩
    · unfold searchRest
      rw [ite_eq_left hl, StateT.run_pure, prEvent_pure]
      refine if_congr ⟨?_, ?_⟩ rfl rfl
      · rintro ⟨c', R', d', hP', he⟩
        simp only [Option.some.injEq, Prod.mk.injEq] at he
        obtain ⟨rfl, rfl, -⟩ := he
        exact hP'
      · exact fun hP' => ⟨c, R, d₀, hP', rfl⟩
    · unfold searchRest
      rw [ite_eq_right hl]
      exact ih _ (hs.addD R x d₀ hl)

/-- **PROB1 for the leaked count: the factorization.** In the random-oracle model, the search of
a regular signing query starts from a state `s` whose cached live digests are at randomizers of
`L`. For every event `P` on the accepted counter and the accepted randomizer that holds only
outside `L`, and every digest `d`: the probability that the search accepts with `P` and the
digest `d` is the probability that it accepts with `P`, times the uniform law on the live
digests at `d`. So on the randomizers outside `L` the accepted digest is independent of the
counter and the randomizer, and uniform on the digests with a live position. -/
theorem prEvent_search_digest (hmode : sk.mode = .regular) {P : UInt32 → Node → Prop}
    (hP : ∀ c R, P c R → R ∉ L) (d : Vector UInt8 64) (fuel : ℕ) (c : UInt32)
    {s : OwnedCache Owner hashSpec} (hs : LiveIn sk L s) :
    Pr{let z ← (searchFrom (randomizerCandidate signH sk M) fuel c).run s}[Accepts P d z] =
      Pr{let z ← (searchFrom (randomizerCandidate signH sk M) fuel c).run s}[AcceptsAny P z] *
        liveWeight d := by
  classical
  induction fuel generalizing c s with
  | zero =>
    rw [searchFrom, StateT.run_pure, prEvent_pure, prEvent_pure, ite_eq_right, ite_eq_right,
      zero_mul]
    · rintro ⟨c', R', d', -, he⟩
      cases he
    · rintro ⟨c', R', -, he⟩
      cases he
  | succ fuel ih =>
    rw [searchFrom_succ_sign hmode, StateT.run_bind]
    -- the first-stage step, from a state with the invariant
    have hI : ∀ (R : Node) (s₁ : OwnedCache Owner hashSpec), LiveIn sk L s₁ →
        Pr{let z ← StateT.run (askI sk R M >>= fun x => askD sk R x >>= searchRest sk M fuel c R)
            s₁}[Accepts P d z] =
          Pr{let z ← StateT.run (askI sk R M >>= fun x =>
            askD sk R x >>= searchRest sk M fuel c R) s₁}[AcceptsAny P z] * liveWeight d := by
      intro R s₁ hs₁
      rw [StateT.run_bind]
      cases hx : getI sk s₁ R M with
      | some x =>
        rw [askI_run_some hx, pure_bind]
        exact prEvent_digest_step hP d (fun s hs => ih (c + 1) hs) R x hs₁
      | none =>
        rw [askI_run_none hx, bind_map_left]
        exact factor_bind _ _ _ _ _ fun x =>
          prEvent_digest_step hP d (fun s hs => ih (c + 1) hs) R x (hs₁.addI R x)
    cases hy : getY sk s M c with
    | some y =>
      rw [askY_run_some hy, pure_bind]
      exact hI (first20 y) s hs
    | none =>
      rw [askY_run_none hy, bind_map_left]
      exact factor_bind _ _ _ _ _ fun y => hI (first20 y) _ (hs.addY c y)

/-! ## The count of `findRandomizer` -/

/-- **PROB1 for the leaked count, at `findRandomizer`.** For a regular key and every state `s`
of the random oracle: the probability that `findRandomizer` rejects exactly `n` candidates and
accepts the digest `d` at a randomizer at which `s` caches no live digest is the probability
that it rejects exactly `n` candidates and accepts at such a randomizer, times the uniform law
on the live digests at `d`. -/
theorem prEvent_findRandomizer_count (hmode : sk.mode = .regular) (n : ℕ) (d : Vector UInt8 64)
    (s : OwnedCache Owner hashSpec) :
    Pr{let z ← (findRandomizer signH sk M).run s}[
        ∃ c R, (c.toNat = n ∧ R ∉ liveAt sk s) ∧ z.1 = some (c, R, d)] =
      Pr{let z ← (findRandomizer signH sk M).run s}[
        ∃ c R d', (c.toNat = n ∧ R ∉ liveAt sk s) ∧ z.1 = some (c, R, d')] * liveWeight d :=
  prEvent_search_digest (P := fun c R => c.toNat = n ∧ R ∉ liveAt sk s) hmode (fun _ _ h => h.2)
    d (2 ^ 32) 0 (liveIn_liveAt sk s)

/-- **PROB1 for the leaked count, from a state without live digests.** For a regular key, from a
state that caches no live digest for the key: the probability that `findRandomizer` rejects
exactly `n` candidates and accepts the digest `d` is the probability that it rejects exactly `n`
candidates, times the uniform law on the live digests at `d`. The count and the accepted digest
are independent, and the accepted digest is uniform on the digests with a live position. -/
theorem prEvent_findRandomizer_count_fresh (hmode : sk.mode = .regular) (n : ℕ)
    (d : Vector UInt8 64) {s : OwnedCache Owner hashSpec}
    (hs : ∀ R x d, getD sk s R x = some d → ¬ LiveD d) :
    Pr{let z ← (findRandomizer signH sk M).run s}[
        ∃ c R, c.toNat = n ∧ z.1 = some (c, R, d)] =
      Pr{let z ← (findRandomizer signH sk M).run s}[
        ∃ c R d', c.toNat = n ∧ z.1 = some (c, R, d')] * liveWeight d :=
  prEvent_search_digest (L := ∅) (P := fun c _ => c.toNat = n) hmode
    (fun _ R _ => Set.notMem_empty R) d (2 ^ 32) 0 fun R x d hd hl => (hs R x d hd hl).elim

end Leakage

end BonsaiProof.ROM
