import BonsaiProof.ROM.HonestCollision

/-!
# Coverage of a fresh answer by an adaptively built history

A generic lemma about the lazily sampled random oracle, independent of Bonsai. It is the adaptive
part of the FORS coverage bound (B3, the hop G2 → G3), for both key modes.

**Setting.** A computation queries the lazily sampled random oracle with owners
(`ownedRomImpl`). `cls : ι → Bool` selects a class of points, the *digest points*, and
`tg : (t : ι) → spec.Range t → S` reads a *tag* off an answer. `keep : S → Bool` is a predicate on
tags. In a state `s`:

- `histTags s` is the list of the tags of the answers at the logged class points with an honest
  owner, and `histCount s` is the number of these points;
- the *history* `keptTags s` is the list of those tags that satisfy `keep`;
- the *candidates* `otherTags s` are the tags of the answers at the logged class points with a
  non-honest owner, with no condition.

`covered : List S → S → Prop` says that a history covers a tag. It is monotone: a history with
one more entry covers what the history covers. There are two laws: `drawC : ProbComp S` is the law
of the tag of a fresh answer at a class point (`htag`), and `drawH` is that law conditioned on
`keep` (`IsCond`).

**The ideal average.** `covProb drawH covered r h a` is the probability that the tag `a` is
covered by the history `h` extended by `r` independent draws of law `drawH`, and
`avgCov₂ drawC drawH covered r h` is its average over a tag `a` of law `drawC`.
`avgCov₂ drawC drawH covered n []` is the coverage of the ideal experiment: `n` independent tags
of law `drawH`, then one independent candidate of law `drawC`. `avgCov draw covered` is
`avgCov₂ draw draw covered`.

**Statements.**

- `prEvent_keptHit_le`: run a computation that makes at most `q` hash queries with non-honest
  owners, from the empty cache. The probability that, at the end, the history has at most `n`
  entries and covers some candidate is at most `q * avgCov₂ drawC drawH covered n []`. An honest
  answer whose tag is rejected leaves the history unchanged, so the number of honest queries does
  not enter. Regular keys use it with `keep` the tags at live positions.
- `prEvent_coveredHit_le`: the case `keep := fun _ => true`, in which every honest tag enters the
  history and the two laws are one: the probability that at most `n` class points have an honest
  owner and their tags cover some candidate is at most `q * avgCov draw covered n []`. Custody keys
  use it.

**Hypotheses.** The tag of a fresh answer at every class point has the law `drawC`, `drawH` is
`drawC` conditioned on `keep`, and `covered` is monotone. Ownership is by sampling, so the two
hypotheses that an application must check are on its side: that the history of its event consists
of answers at class points *sampled* by honest queries, and that the candidate was *sampled* by a
non-honest query. The bound on the length of the history is part of the event. The answers of the
history enter the event only through their tags and through `covered`.

**Proof.** The potential `keptPot` of a state with `c ≤ n` history entries is the sum, over the
candidates, of `covProb (n - c) history tag`. A fresh honest class sample whose tag is kept leaves
its expectation unchanged (the definition of `covProb` at a successor), or sets it to zero when
the history exceeds `n`; one whose tag is rejected leaves the potential unchanged
(`IsCond.expDraw_ite`, `expDraw_budget_le`). A fresh non-honest class sample adds the rate
`keptRate`, which is `avgCov₂ (n - c) history`, in expectation, and the rate itself has constant
expectation under honest class samples (`avgCov₂_succ`). So the expected final potential is at
most `q` times the initial rate, by induction on the computation with its query budget
(`expected_keptPot_le`). On the event, the final potential is at least 1 by monotonicity
(`covProb_of_covered`). The selection of the candidate among the non-honest class points is
adaptive; the sum over them is the union bound.

**Constant.** `1 * q * avgCov₂ n []`: one unit of the ideal average per non-honest query.
-/

open OracleSpec OracleComp ENNReal

namespace BonsaiProof.ROM

/-! ## The ideal average -/

section Ideal

variable {S : Type} (drawC drawH draw : ProbComp S) (covered : List S → S → Prop)

/-- The expectation of `φ` under the law `draw`. -/
noncomputable def expDraw (φ : S → ℝ≥0∞) : ℝ≥0∞ := ∑' a, Pr{let b ← draw}[b = a] * φ a

open Classical in
/-- The probability that the tag `a` is covered by the history `h` extended by `r` independent
draws. -/
noncomputable def covProb : ℕ → List S → S → ℝ≥0∞
  | 0, h, a => if covered h a then 1 else 0
  | r + 1, h, a => expDraw draw fun b => covProb r (b :: h) a

/-- The probability that a candidate of law `drawC` is covered by the history `h` extended by `r`
independent draws of law `drawH`. -/
noncomputable def avgCov₂ (r : ℕ) (h : List S) : ℝ≥0∞ :=
  expDraw drawC fun a => covProb drawH covered r h a

/-- The probability that a drawn tag is covered by the history `h` extended by `r` independent
draws of the same law. At `h = []` it is the coverage of the ideal experiment with `r`
signatures. -/
noncomputable def avgCov (r : ℕ) (h : List S) : ℝ≥0∞ := avgCov₂ draw draw covered r h

variable {drawC drawH draw covered}

theorem covProb_zero (h : List S) (a : S) [Decidable (covered h a)] :
    covProb draw covered 0 h a = if covered h a then 1 else 0 := by
  rw [covProb]
  congr

theorem covProb_succ (r : ℕ) (h : List S) (a : S) :
    covProb draw covered (r + 1) h a = expDraw draw fun b => covProb draw covered r (b :: h) a := by
  rw [covProb]

theorem expDraw_const (c : ℝ≥0∞) : expDraw draw (fun _ => c) = c := by
  rw [expDraw, ENNReal.tsum_mul_right, tsum_prEvent_eq_one, one_mul]

theorem expDraw_mono {φ ψ : S → ℝ≥0∞} (h : ∀ a, φ a ≤ ψ a) : expDraw draw φ ≤ expDraw draw ψ :=
  tsum_le_tsum fun a => mul_le_mul_right (h a) _

/-- A history that covers a tag covers it after any number of further draws. -/
theorem covProb_of_covered (hmono : ∀ h b a, covered h a → covered (b :: h) a) (r : ℕ)
    {h : List S} {a : S} (hc : covered h a) : covProb draw covered r h a = 1 := by
  induction r generalizing h with
  | zero => simp [covProb, hc]
  | succ r ih =>
    rw [covProb]
    have : (fun b => covProb draw covered r (b :: h) a) = fun _ => 1 :=
      funext fun b => ih (hmono h b a hc)
    rw [this, expDraw_const]

/-- One further draw of the history, taken first: the average over the candidate commutes with
the average over the draw. -/
theorem avgCov₂_succ (r : ℕ) (h : List S) :
    avgCov₂ drawC drawH covered (r + 1) h =
      expDraw drawH fun b => avgCov₂ drawC drawH covered r (b :: h) := by
  simp only [avgCov₂, covProb_succ, expDraw, ← ENNReal.tsum_mul_left]
  rw [tsum_comm]
  exact tsum_congr fun b => tsum_congr fun a => mul_left_comm _ _ _

/-- `drawH` is the law `drawC` conditioned on the tags that satisfy `keep`, which have total
probability `p` under `drawC`. -/
structure IsCond (drawC drawH : ProbComp S) (keep : S → Bool) (p : ℝ≥0∞) : Prop where
  kept : ∀ a, keep a = true → Pr{let b ← drawC}[b = a] = p * Pr{let b ← drawH}[b = a]
  other : ∀ a, keep a = false → Pr{let b ← drawH}[b = a] = 0

/-- Replacing a rejected tag by the average over the accepted ones gives that average. -/
theorem IsCond.expDraw_ite {keep : S → Bool} {p : ℝ≥0∞} (h : IsCond drawC drawH keep p)
    (φ : S → ℝ≥0∞) :
    expDraw drawC (fun a => if keep a then φ a else expDraw drawH φ) = expDraw drawH φ := by
  have hkeep : ∀ ψ : S → ℝ≥0∞, ∑' a, Pr{let b ← drawC}[b = a] * (if keep a then ψ a else 0) =
      p * expDraw drawH ψ := fun ψ => by
    rw [expDraw, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun a => ?_
    cases hk : keep a with
    | true => simp [h.kept a hk, mul_assoc]
    | false => simp [h.other a hk]
  have hone := hkeep fun _ => expDraw drawH φ
  rw [expDraw_const] at hone
  calc expDraw drawC (fun a => if keep a then φ a else expDraw drawH φ)
      = ∑' a, (Pr{let b ← drawC}[b = a] * (if keep a then φ a else 0) +
          Pr{let b ← drawC}[b = a] * (if keep a then 0 else expDraw drawH φ)) := by
        refine tsum_congr fun a => ?_
        cases hk : keep a <;> simp [hk]
    _ = ∑' a, (Pr{let b ← drawC}[b = a] * (if keep a then expDraw drawH φ else 0) +
          Pr{let b ← drawC}[b = a] * (if keep a then 0 else expDraw drawH φ)) := by
        rw [tsum_add, tsum_add, hkeep, hone]
    _ = expDraw drawC fun _ => expDraw drawH φ := by
        refine tsum_congr fun a => ?_
        cases keep a <;> simp
    _ = expDraw drawH φ := expDraw_const _

/-- The expectation depends on the function only. -/
theorem expDraw_congr {φ ψ : S → ℝ≥0∞} (h : ∀ a, φ a = ψ a) : expDraw draw φ = expDraw draw ψ :=
  tsum_congr fun a => by rw [h a]

/-- The coverage probability depends on the law only through its point probabilities. -/
theorem covProb_congr {draw' : ProbComp S}
    (hd : ∀ a, Pr{let b ← draw}[b = a] = Pr{let b ← draw'}[b = a]) (r : ℕ) (h : List S) (a : S) :
    covProb draw covered r h a = covProb draw' covered r h a := by
  induction r generalizing h with
  | zero => rw [covProb, covProb]
  | succ r ih =>
    rw [covProb_succ, covProb_succ]
    exact tsum_congr fun b => by rw [hd b]; exact congrArg _ (ih _)

/-- A law is itself conditioned on the predicate that keeps every tag. -/
theorem isCond_self : IsCond draw draw (fun _ => true) 1 :=
  ⟨fun _ _ => (one_mul _).symm, fun _ h => by cases h⟩

end Ideal

/-! ## History and candidates of a state -/

section State

variable {ι Ω S : Type} {spec : OracleSpec ι} (honest : Ω → Bool) (cls : ι → Bool)
  (tg : (t : ι) → spec.Range t → S)

/-- The tag of the cached answer at a point. -/
def tagAt (s : OwnedCache Ω spec) (t : ι) : Option S := (s.cache t).map (tg t)

/-- The history of a state: the tags of the answers at the logged class points with an honest
owner, newest first. -/
def histTags (s : OwnedCache Ω spec) : List S :=
  s.log.filterMap fun e => if honest e.1 && cls e.2 then tagAt tg s e.2 else none

/-- The tags of the answers at the logged class points with a non-honest owner, newest first. -/
def otherTags (s : OwnedCache Ω spec) : List S :=
  s.log.filterMap fun e => if !honest e.1 && cls e.2 then tagAt tg s e.2 else none

/-- The number of logged class points with an honest owner. -/
def histCount (s : OwnedCache Ω spec) : ℕ := s.log.countP fun e => honest e.1 && cls e.2

variable {honest cls tg} {s : OwnedCache Ω spec}

/-- The tag of a cached answer at a logged class point with an honest owner is in the history. -/
theorem mem_histTags {o : Ω} {t : ι} {u : spec.Range t} (hmem : (o, t) ∈ s.log)
    (ho : honest o = true) (ht : cls t = true) (hu : s.cache t = some u) :
    tg t u ∈ histTags honest cls tg s :=
  List.mem_filterMap.mpr ⟨(o, t), hmem, by simp [ho, ht, tagAt, hu]⟩

/-- The tag of a cached answer at a logged class point with a non-honest owner is a candidate. -/
theorem mem_otherTags {o : Ω} {t : ι} {u : spec.Range t} (hmem : (o, t) ∈ s.log)
    (ho : honest o = false) (ht : cls t = true) (hu : s.cache t = some u) :
    tg t u ∈ otherTags honest cls tg s :=
  List.mem_filterMap.mpr ⟨(o, t), hmem, by simp [ho, ht, tagAt, hu]⟩

variable [DecidableEq ι] {o : Ω} {x : ι}

theorem tagAt_record_of_mem (hs : s.Logged) (hx : s.cache x = none) (u : spec.Range x)
    {e : Ω × ι} (he : e ∈ s.log) : tagAt tg (s.record o x u) e.2 = tagAt tg s e.2 := by
  rw [tagAt, tagAt, record_cache_of_mem hs hx u he]

theorem tagAt_record_self (u : spec.Range x) : tagAt tg (s.record o x u) x = some (tg x u) := by
  simp [tagAt, OwnedCache.record]

/-- The history after a fresh sample. -/
theorem histTags_record (hs : s.Logged) (hx : s.cache x = none) (u : spec.Range x) :
    histTags honest cls tg (s.record o x u) =
      (if honest o && cls x then [tg x u] else []) ++ histTags honest cls tg s := by
  have htail : (s.log.filterMap fun e =>
      if honest e.1 && cls e.2 then tagAt tg (s.record o x u) e.2 else none) =
      histTags honest cls tg s :=
    List.filterMap_congr fun e he => by rw [tagAt_record_of_mem hs hx u he]
  change List.filterMap _ ((o, x) :: s.log) = _
  rw [List.filterMap_cons]
  cases hc : honest o && cls x
  · simp only [Bool.false_eq_true, ↓reduceIte, List.nil_append]
    exact htail
  · simp only [↓reduceIte, tagAt_record_self, List.singleton_append]
    rw [htail]

/-- The candidates after a fresh sample. -/
theorem otherTags_record (hs : s.Logged) (hx : s.cache x = none) (u : spec.Range x) :
    otherTags honest cls tg (s.record o x u) =
      (if !honest o && cls x then [tg x u] else []) ++ otherTags honest cls tg s := by
  have htail : (s.log.filterMap fun e =>
      if !honest e.1 && cls e.2 then tagAt tg (s.record o x u) e.2 else none) =
      otherTags honest cls tg s :=
    List.filterMap_congr fun e he => by rw [tagAt_record_of_mem hs hx u he]
  change List.filterMap _ ((o, x) :: s.log) = _
  rw [List.filterMap_cons]
  cases hc : !honest o && cls x
  · simp only [Bool.false_eq_true, ↓reduceIte, List.nil_append]
    exact htail
  · simp only [↓reduceIte, tagAt_record_self, List.singleton_append]
    rw [htail]

omit [DecidableEq ι] in
/-- The history has at most as many entries as there are class points with an honest owner. -/
theorem length_histTags_le (s : OwnedCache Ω spec) :
    (histTags honest cls tg s).length ≤ histCount honest cls s := by
  unfold histTags histCount
  generalize s.log = l
  induction l with
  | nil => simp
  | cons e l ih =>
    rw [List.filterMap_cons, List.countP_cons]
    cases h : honest e.1 && cls e.2
    · simpa only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] using ih
    · simp only [↓reduceIte]
      cases tagAt tg s e.2
      · exact Nat.le_succ_of_le ih
      · exact Nat.succ_le_succ ih

end State

/-! ## Sums over a fresh answer -/

section Sums

variable {ι S : Type} {spec : OracleSpec ι} {cls : ι → Bool} {tg : (t : ι) → spec.Range t → S}
  {draw : ProbComp S}

variable [∀ t, SampleableType (spec.Range t)]

/-- The expectation of a function of the tag of a fresh answer at a class point is its
expectation under `draw`. -/
theorem tsum_tag_eq_expDraw
    (htag : ∀ x, cls x = true → ∀ a : S,
      Pr{let u ← ($ᵗ spec.Range x : ProbComp (spec.Range x))}[tg x u = a] =
        Pr{let b ← draw}[b = a])
    {x : ι} (hx : cls x = true) (φ : S → ℝ≥0∞) :
    ∑' u, Pr{let y ← ($ᵗ spec.Range x : ProbComp (spec.Range x))}[y = u] * φ (tg x u) =
      expDraw draw φ := by
  rw [← tsum_prEvent_map_mul ($ᵗ spec.Range x : ProbComp (spec.Range x)) (tg x) φ, expDraw]
  refine tsum_congr fun a => ?_
  rw [prEvent_map, htag x hx a]

/-- The weights of a fresh answer sum to one. -/
theorem tsum_uniform_mul_const (x : ι) (c : ℝ≥0∞) :
    ∑' u, Pr{let y ← ($ᵗ spec.Range x : ProbComp (spec.Range x))}[y = u] * c = c := by
  rw [ENNReal.tsum_mul_right, tsum_prEvent_eq_one, one_mul]

end Sums

/-! ## The potential -/

section Potential

variable {ι Ω S : Type} {spec : OracleSpec ι} (honest : Ω → Bool) (cls : ι → Bool)
  (tg : (t : ι) → spec.Range t → S) (keep : S → Bool) (drawC drawH : ProbComp S)
  (covered : List S → S → Prop) (n : ℕ)

/-- The history of a state: the tags that satisfy `keep`, at the logged class points with an
honest owner, newest first. -/
def keptTags (s : OwnedCache Ω spec) : List S := (histTags honest cls tg s).filter keep

/-- The history that keeps every tag is the list of the honest tags. -/
theorem keptTags_true (s : OwnedCache Ω spec) :
    keptTags honest cls tg (fun _ => true) s = histTags honest cls tg s := by
  simp [keptTags]

/-- The potential: the sum, over the candidates, of the probability that the history, extended to
`n` entries by independent draws of law `drawH`, covers the candidate. It is zero when the history
has more than `n` entries. -/
noncomputable def keptPot (s : OwnedCache Ω spec) : ℝ≥0∞ :=
  if (keptTags honest cls tg keep s).length ≤ n then
    ((otherTags honest cls tg s).map (covProb drawH covered
      (n - (keptTags honest cls tg keep s).length) (keptTags honest cls tg keep s))).sum
  else 0

/-- The expected increment of the potential at a fresh candidate. -/
noncomputable def keptRate (s : OwnedCache Ω spec) : ℝ≥0∞ :=
  if (keptTags honest cls tg keep s).length ≤ n then
    avgCov₂ drawC drawH covered (n - (keptTags honest cls tg keep s).length)
      (keptTags honest cls tg keep s)
  else 0

variable {honest cls tg keep drawC drawH covered n} [DecidableEq ι]

theorem keptTags_record {s : OwnedCache Ω spec} (hs : s.Logged) {o : Ω} {x : ι}
    (hx : s.cache x = none) (u : spec.Range x) :
    keptTags honest cls tg keep (s.record o x u) =
      (if honest o && cls x && keep (tg x u) then [tg x u] else []) ++
        keptTags honest cls tg keep s := by
  unfold keptTags
  rw [histTags_record hs hx, List.filter_append]
  cases honest o <;> cases cls x <;> cases hk : keep (tg x u) <;> simp [hk]

/-- Averaging over a draw of the history that the budget `n` may not allow. -/
theorem expDraw_budget_le {p : ℝ≥0∞} (hcond : IsCond drawC drawH keep p) (h : List S)
    (V : ℕ → List S → ℝ≥0∞) (hV : ∀ r h, V (r + 1) h = expDraw drawH fun b => V r (b :: h)) :
    (expDraw drawC fun a =>
      if keep a then (if h.length + 1 ≤ n then V (n - (h.length + 1)) (a :: h) else 0)
      else if h.length ≤ n then V (n - h.length) h else 0) ≤
      if h.length ≤ n then V (n - h.length) h else 0 := by
  by_cases h1 : h.length + 1 ≤ n
  · have h0 : h.length ≤ n := Nat.le_of_succ_le h1
    simp only [h1, h0, ↓reduceIte]
    rw [show n - h.length = n - (h.length + 1) + 1 by omega, hV]
    exact (hcond.expDraw_ite fun a => V (n - (h.length + 1)) (a :: h)).le
  · simp only [h1, ↓reduceIte]
    refine (expDraw_mono (ψ := fun _ => if h.length ≤ n then V (n - h.length) h else 0)
      fun a => ?_).trans (expDraw_const _).le
    cases keep a <;> simp

variable [∀ t, SampleableType (spec.Range t)]

/-- **One fresh sample.** The expected potential plus `m` times the rate grows by at most the rate
if the owner is not honest, and not at all otherwise. -/
theorem keptPot_record_le {p : ℝ≥0∞} (hcond : IsCond drawC drawH keep p)
    (htag : ∀ x, cls x = true → ∀ a : S,
      Pr{let u ← ($ᵗ spec.Range x : ProbComp (spec.Range x))}[tg x u = a] =
        Pr{let b ← drawC}[b = a])
    {s : OwnedCache Ω spec} (hs : s.Logged) {o : Ω} {x : ι} (hx : s.cache x = none) (m : ℕ) :
    ∑' u, Pr{let y ← ($ᵗ spec.Range x : ProbComp (spec.Range x))}[y = u] *
        (keptPot honest cls tg keep drawH covered n (s.record o x u) +
          m * keptRate honest cls tg keep drawC drawH covered n (s.record o x u)) ≤
      keptPot honest cls tg keep drawH covered n s +
        (m + if honest o then 0 else 1 : ℕ) *
          keptRate honest cls tg keep drawC drawH covered n s := by
  have hpull : ∀ g : spec.Range x → ℝ≥0∞,
      ∑' u, Pr{let y ← ($ᵗ spec.Range x : ProbComp (spec.Range x))}[y = u] * ((m : ℝ≥0∞) * g u) =
        m * ∑' u, Pr{let y ← ($ᵗ spec.Range x : ProbComp (spec.Range x))}[y = u] * g u :=
    fun g => by
      rw [← ENNReal.tsum_mul_left]
      exact tsum_congr fun u => mul_left_comm _ _ _
  simp only [mul_add]
  rw [tsum_add, hpull]
  cases hcls : cls x with
  | false =>
    have h1 : ∀ u, keptPot honest cls tg keep drawH covered n (s.record o x u) =
        keptPot honest cls tg keep drawH covered n s := fun u => by
      simp only [keptPot, keptTags_record hs hx, otherTags_record hs hx, hcls, Bool.and_false,
        Bool.false_and, Bool.false_eq_true, ↓reduceIte, List.nil_append]
    have h2 : ∀ u, keptRate honest cls tg keep drawC drawH covered n (s.record o x u) =
        keptRate honest cls tg keep drawC drawH covered n s := fun u => by
      simp only [keptRate, keptTags_record hs hx, hcls, Bool.and_false,
        Bool.false_and, Bool.false_eq_true, ↓reduceIte, List.nil_append]
    simp only [h1, h2, tsum_uniform_mul_const]
    gcongr
    exact Nat.le_add_right _ _
  | true =>
    cases ho : honest o with
    | true =>
      simp only [↓reduceIte, add_zero]
      refine add_le_add ?_ (mul_le_mul_right ?_ _)
      · have h1 : ∀ u, keptPot honest cls tg keep drawH covered n (s.record o x u) =
            if keep (tg x u) then
              (if (keptTags honest cls tg keep s).length + 1 ≤ n then
                ((otherTags honest cls tg s).map (covProb drawH covered
                  (n - ((keptTags honest cls tg keep s).length + 1))
                  (tg x u :: keptTags honest cls tg keep s))).sum else 0)
            else keptPot honest cls tg keep drawH covered n s := fun u => by
          unfold keptPot
          rw [keptTags_record hs hx, otherTags_record hs hx]
          cases hk : keep (tg x u) <;> simp [ho, hcls]
        simp only [h1]
        rw [tsum_tag_eq_expDraw htag hcls (fun a => if keep a then
              (if (keptTags honest cls tg keep s).length + 1 ≤ n then
                ((otherTags honest cls tg s).map (covProb drawH covered
                  (n - ((keptTags honest cls tg keep s).length + 1))
                  (a :: keptTags honest cls tg keep s))).sum else 0)
            else keptPot honest cls tg keep drawH covered n s)]
        refine expDraw_budget_le hcond (keptTags honest cls tg keep s)
          (fun r h => ((otherTags honest cls tg s).map (covProb drawH covered r h)).sum)
          fun r h => ?_
        rw [expDraw, tsum_mul_list_sum]
        exact congrArg List.sum (List.map_congr_left fun a _ => covProb_succ r h a)
      · have h2 : ∀ u, keptRate honest cls tg keep drawC drawH covered n (s.record o x u) =
            if keep (tg x u) then
              (if (keptTags honest cls tg keep s).length + 1 ≤ n then
                avgCov₂ drawC drawH covered (n - ((keptTags honest cls tg keep s).length + 1))
                  (tg x u :: keptTags honest cls tg keep s) else 0)
            else keptRate honest cls tg keep drawC drawH covered n s := fun u => by
          unfold keptRate
          rw [keptTags_record hs hx]
          cases hk : keep (tg x u) <;> simp [ho, hcls]
        simp only [h2]
        rw [tsum_tag_eq_expDraw htag hcls (fun a => if keep a then
              (if (keptTags honest cls tg keep s).length + 1 ≤ n then
                avgCov₂ drawC drawH covered (n - ((keptTags honest cls tg keep s).length + 1))
                  (a :: keptTags honest cls tg keep s) else 0)
            else keptRate honest cls tg keep drawC drawH covered n s)]
        exact expDraw_budget_le hcond (keptTags honest cls tg keep s)
          (avgCov₂ drawC drawH covered) avgCov₂_succ
    | false =>
      have h1 : ∀ u, keptPot honest cls tg keep drawH covered n (s.record o x u) =
          (if (keptTags honest cls tg keep s).length ≤ n then
            covProb drawH covered (n - (keptTags honest cls tg keep s).length)
              (keptTags honest cls tg keep s) (tg x u) else 0) +
            keptPot honest cls tg keep drawH covered n s := fun u => by
        unfold keptPot
        rw [keptTags_record hs hx, otherTags_record hs hx]
        by_cases hc : (keptTags honest cls tg keep s).length ≤ n <;> simp [ho, hcls, hc]
      have h2 : ∀ u, keptRate honest cls tg keep drawC drawH covered n (s.record o x u) =
          keptRate honest cls tg keep drawC drawH covered n s := fun u => by
        unfold keptRate
        rw [keptTags_record hs hx]
        simp [ho]
      have h3 : ∑' u, Pr{let y ← ($ᵗ spec.Range x : ProbComp (spec.Range x))}[y = u] *
          (if (keptTags honest cls tg keep s).length ≤ n then
            covProb drawH covered (n - (keptTags honest cls tg keep s).length)
              (keptTags honest cls tg keep s) (tg x u) else 0) =
          keptRate honest cls tg keep drawC drawH covered n s := by
        unfold keptRate
        split
        · exact tsum_tag_eq_expDraw htag hcls (covProb drawH covered
            (n - (keptTags honest cls tg keep s).length) (keptTags honest cls tg keep s))
        · simp
      simp only [h1, h2, mul_add, tsum_uniform_mul_const]
      rw [tsum_add, h3, tsum_uniform_mul_const]
      simp only [Bool.false_eq_true, ↓reduceIte]
      push_cast
      rw [add_mul, one_mul]
      refine le_of_eq ?_
      ac_rfl

/-- **The expected final potential** is at most the initial potential plus `q` times the initial
rate. -/
theorem expected_keptPot_le {p : ℝ≥0∞} (hcond : IsCond drawC drawH keep p)
    (htag : ∀ x, cls x = true → ∀ a : S,
      Pr{let u ← ($ᵗ spec.Range x : ProbComp (spec.Range x))}[tg x u = a] =
        Pr{let b ← drawC}[b = a])
    {α : Type} (oa : OracleComp (unifSpec + ownedSpec Ω spec) α) {q : ℕ}
    (hq : IsQueryBoundP oa (IsOtherQuery honest) q) (s : OwnedCache Ω spec) (hs : s.Logged) :
    ∑' z, Pr{let u ← (simulateQ (ownedRomImpl Ω spec) oa).run s}[u = z] *
        keptPot honest cls tg keep drawH covered n z.2 ≤
      keptPot honest cls tg keep drawH covered n s +
        q * keptRate honest cls tg keep drawC drawH covered n s := by
  induction oa using OracleComp.inductionOn generalizing q s with
  | pure a =>
    simp only [simulateQ_pure, StateT.run_pure, tsum_prEvent_pure_mul]
    exact le_self_add
  | query_bind t k ih =>
    rw [isQueryBoundP_query_bind_iff] at hq
    obtain ⟨hpos, hk⟩ := hq
    rw [simulateQ_query_bind, StateT.run_bind, tsum_prEvent_bind_mul]
    have hcont : ∑' z₁, Pr{let u ← (ownedRomImpl Ω spec t).run s}[u = z₁] *
        (∑' z, Pr{let u ← (simulateQ (ownedRomImpl Ω spec) (k z₁.1)).run z₁.2}[u = z] *
          keptPot honest cls tg keep drawH covered n z.2) ≤
        ∑' z₁, Pr{let u ← (ownedRomImpl Ω spec t).run s}[u = z₁] *
          (keptPot honest cls tg keep drawH covered n z₁.2 +
            (if IsOtherQuery honest t then q - 1 else q : ℕ) *
              keptRate honest cls tg keep drawC drawH covered n z₁.2) := by
      refine tsum_le_tsum fun z₁ => ?_
      by_cases hz : z₁ ∈ support ((ownedRomImpl Ω spec t).run s)
      · refine mul_le_mul_right (ih z₁.1 (hk z₁.1) z₁.2 ?_) _
        rcases step_cases t s hz with h | ⟨o, x, u, -, -, h⟩ <;> rw [h]
        exacts [hs, logged_record hs u]
      · simp [prEvent_eq_zero_of_not_mem_support _ hz]
    refine hcont.trans ?_
    have hsame : ∀ m : ℕ, m ≤ q → keptPot honest cls tg keep drawH covered n s +
          m * keptRate honest cls tg keep drawC drawH covered n s ≤
        keptPot honest cls tg keep drawH covered n s +
          q * keptRate honest cls tg keep drawC drawH covered n s := fun m hm => by gcongr
    have hle : (if IsOtherQuery honest t then q - 1 else q) ≤ q := by
      split
      · exact Nat.sub_le _ _
      · exact le_rfl
    rcases t with m | ⟨o, x⟩
    · rw [ownedRomImpl_run_inl, tsum_prEvent_map_mul]
      dsimp only
      rw [ENNReal.tsum_mul_right, tsum_prEvent_eq_one, one_mul]
      exact hsame _ hle
    · cases hx : s.cache x with
      | some u =>
        rw [ownedRomImpl_run_of_some o hx, tsum_prEvent_pure_mul]
        exact hsame _ hle
      | none =>
        rw [ownedRomImpl_run_of_none o hx, tsum_prEvent_map_mul]
        refine (keptPot_record_le hcond htag hs hx _).trans (le_of_eq ?_)
        congr 3
        cases ho : honest o with
        | true => simp [IsOtherQuery, ho]
        | false =>
          have hq0 : 0 < q := hpos.resolve_left (by simp [IsOtherQuery, ho])
          simp only [IsOtherQuery, ho, ↓reduceIte, Bool.false_eq_true]
          omega

/-- **Coverage by a history that keeps only some honest answers.** Let the tag of a fresh answer
at every class point have the law `drawC`, let `drawH` be `drawC` conditioned on `keep`, and let
`covered` be monotone in the history. Run a computation that makes at most `q` hash queries with
non-honest owners, from the empty cache. The probability that, at the end, at most `n` class
points with honest owners have a tag that satisfies `keep`, and these tags cover the tag of some
class point with a non-honest owner, is at most `q * avgCov₂ drawC drawH covered n []`. -/
theorem prEvent_keptHit_le {p : ℝ≥0∞} (hcond : IsCond drawC drawH keep p)
    (hmono : ∀ h b a, covered h a → covered (b :: h) a)
    (htag : ∀ x, cls x = true → ∀ a : S,
      Pr{let u ← ($ᵗ spec.Range x : ProbComp (spec.Range x))}[tg x u = a] =
        Pr{let b ← drawC}[b = a])
    {α : Type} (oa : OracleComp (unifSpec + ownedSpec Ω spec) α) {q : ℕ}
    (hq : IsQueryBoundP oa (IsOtherQuery honest) q) (n : ℕ) :
    Pr{let z ← (simulateQ (ownedRomImpl Ω spec) oa).run OwnedCache.empty}[
        (keptTags honest cls tg keep z.2).length ≤ n ∧
          ∃ a ∈ otherTags honest cls tg z.2, covered (keptTags honest cls tg keep z.2) a] ≤
      q * avgCov₂ drawC drawH covered n [] := by
  have hcost : ∀ z : α × OwnedCache Ω spec,
      ((keptTags honest cls tg keep z.2).length ≤ n ∧
        ∃ a ∈ otherTags honest cls tg z.2, covered (keptTags honest cls tg keep z.2) a) →
        1 ≤ keptPot honest cls tg keep drawH covered n z.2 := by
    rintro z ⟨hn, a, ha, hc⟩
    rw [keptPot, ite_eq_left hn]
    calc (1 : ℝ≥0∞) = covProb drawH covered (n - (keptTags honest cls tg keep z.2).length)
          (keptTags honest cls tg keep z.2) a := (covProb_of_covered hmono _ hc).symm
      _ ≤ _ := List.single_le_sum (fun _ _ => zero_le) _ (List.mem_map_of_mem ha)
  have h0 : keptPot honest cls tg keep drawH covered n (OwnedCache.empty : OwnedCache Ω spec) =
      0 := by
    simp [keptPot, otherTags, OwnedCache.empty]
  have h1 : keptRate honest cls tg keep drawC drawH covered n
      (OwnedCache.empty : OwnedCache Ω spec) = avgCov₂ drawC drawH covered n [] := by
    simp [keptRate, keptTags, histTags, OwnedCache.empty]
  have hexp := expected_keptPot_le (n := n) (covered := covered) hcond htag oa hq
    OwnedCache.empty logged_empty
  rw [h0, h1, zero_add] at hexp
  exact (prEvent_le_tsum_prEvent_mul_cost _ _ _ hcost).trans hexp


/-- **Coverage of a fresh answer by an adaptively built history.** Let the tag of a fresh answer
at every class point have the law `draw`, and let `covered` be monotone in the history. Run a
computation that makes at most `q` hash queries with non-honest owners against the random oracle
with owners, from the empty cache. The probability that, at the end, the history (the tags of the
class points sampled by honest queries) has at most `n` entries and covers the tag of some class
point sampled by a non-honest query is at most `q` times the coverage of the ideal experiment
with `n` independent tags. -/
theorem prEvent_coveredHit_le {draw : ProbComp S}
    (hmono : ∀ h b a, covered h a → covered (b :: h) a)
    (htag : ∀ x, cls x = true → ∀ a : S,
      Pr{let u ← ($ᵗ spec.Range x : ProbComp (spec.Range x))}[tg x u = a] =
        Pr{let b ← draw}[b = a])
    {α : Type} (oa : OracleComp (unifSpec + ownedSpec Ω spec) α) {q : ℕ}
    (hq : IsQueryBoundP oa (IsOtherQuery honest) q) (n : ℕ) :
    Pr{let z ← (simulateQ (ownedRomImpl Ω spec) oa).run OwnedCache.empty}[
        histCount honest cls z.2 ≤ n ∧
          ∃ a ∈ otherTags honest cls tg z.2, covered (histTags honest cls tg z.2) a] ≤
      q * avgCov draw covered n [] := by
  refine (prEvent_mono _ _ _ fun z hz => ?_).trans
    (prEvent_keptHit_le (keep := fun _ => true) isCond_self hmono htag oa hq n)
  rw [keptTags_true]
  exact ⟨(length_histTags_le z.2).trans hz.1, hz.2⟩

end Potential

end BonsaiProof.ROM