import BonsaiProof.Compression.ProofGames
import BonsaiProof.ROM.Target

/-!
# The lazy compression function with a class log

The run of a program over the oracles of the proof against a lazily sampled compression function,
with a log of the fresh samples and of who made them: a compression inside an honest hash, or a
compression query of the program itself. The generic bounds of the compression model charge an
event to the fresh compression queries of one class, and the classes of different events share
the budget of the adversary.

- `oSpec`, `rhoO`: the compression oracles with an owner, and the honest hashes composed from
  compressions with the honest owner.
- `runO oa s`: the run of `oa` from the state `s`. Dropping the log gives the run under `implR`
  (`map_runO`, `prEvent_implR_eq`).
- `classCount cls oa`: the expected number of fresh compression queries of the class `cls` that
  `oa` makes outside honest hashes.
- `sum_classCount_le`: classes with weights whose sum at every query is at most `W` cost at most
  `W * q` together, for a program with at most `q` compression queries outside honest hashes.
- `prEvent_freshHit_le_classCount`: a fresh hit of a predicate that a uniform answer satisfies
  with probability at most `ε`, and only at points of `cls`, has probability at most
  `ε * classCount cls oa`.
- `prEvent_bind_freshHit_le`: the same for a second stage, with the predicate a function of the
  result and of the state of the first stage.
- `tsum_mul_le_add_of_prEvent_le`: the expectation of a count of at most `q` moves by at most
  `q * δ` between two experiments whose tail events differ by at most `δ`.
-/

open OracleSpec OracleComp ENNReal

namespace BonsaiProof.Compression

open BonsaiSpec BonsaiSpec.Scheme BonsaiSpec.Security BonsaiSpec.Security.Compression
  BonsaiProof.ROM

/-! ## The compression oracles with an owner -/

/-- The owner of a compression is honest: it is inside an honest hash. -/
abbrev hon : Bool → Bool := id

/-- Uniform sampling and the compression oracles with an owner. -/
abbrev oSpec := unifSpec + ownedSpec Bool compSpec

/-- The state of the lazily sampled compression function with its log. -/
abbrev OCache := OwnedCache Bool compSpec

/-- The honest hashes composed from compressions with the honest owner; a compression query of
the program has the other owner. -/
def rhoO : QueryImpl xSpec (OracleComp oSpec) :=
  ⟨fun t => match t with
    | .inl n => liftM (oSpec.query (.inl n))
    | .inr (.inl p) =>
      tagged true ((Hashes.compression : Hashes (OracleComp Security.Compression.gameSpec)).query p)
    | .inr (.inr x) => liftM (oSpec.query (.inr (false, x)))⟩

/-- Without the owners, `rhoO` is `rhoR`. -/
theorem erase_rhoO {α : Type} (oa : OracleComp xSpec α) :
    erase (simulateQ rhoO oa) = simulateQ rhoR oa := by
  refine QueryImpl.simulateQ_simulateQ_eq_of_apply (fun t => ?_) oa
  rcases t with n | p | x
  · simp [rhoO, rhoR, eraseImpl]
  · exact erase_tagged true _
  · simp [rhoO, rhoR, eraseImpl]

/-- **The run with the log**, from the state `s`. -/
noncomputable def runO {α : Type} (oa : OracleComp xSpec α) (s : OCache) : ProbComp (α × OCache) :=
  (simulateQ (ownedRomImpl Bool compSpec) (simulateQ rhoO oa)).run s

/-- Dropping the log gives the run under `implR`. -/
theorem map_runO {α : Type} (oa : OracleComp xSpec α) (s : OCache) :
    Prod.map id OwnedCache.cache <$> runO oa s = (simulateQ implR oa).run s.cache := by
  rw [runO, map_run_simulateQ_ownedRomImpl, erase_rhoO, implR, QueryImpl.simulateQ_compose]

/-- An event of the output under `implR` from the empty table is the event in the run with the
log. -/
theorem prEvent_implR_eq {α : Type} (oa : OracleComp xSpec α) (P : α → Prop) :
    Pr{let x ← (simulateQ implR oa).run' ∅}[P x] =
      Pr{let z ← runO oa OwnedCache.empty}[P z.1] := by
  have h := map_runO oa OwnedCache.empty
  rw [StateT.run'_eq, show (∅ : compSpec.QueryCache) = (OwnedCache.empty : OCache).cache from rfl,
    ← h, Functor.map_map, prEvent_map]
  rfl

/-- The run of a sequence. -/
theorem runO_bind {α β : Type} (oa : OracleComp xSpec α) (ob : α → OracleComp xSpec β)
    (s : OCache) : runO (oa >>= ob) s = runO oa s >>= fun z => runO (ob z.1) z.2 := by
  simp only [runO, simulateQ_bind, StateT.run_bind]

/-! ## Budgets -/

/-- Whether a query of a program is a compression query: one outside the honest hashes. -/
def isDirect : xSpec.Domain → Bool
  | .inr (.inr _) => true
  | _ => false

/-- A program with at most `q` compression queries makes at most `q` compressions with the
non-honest owner. -/
theorem isQueryBoundP_rhoO {α : Type} {oa : OracleComp xSpec α} {q : ℕ}
    (hq : IsQueryBoundP oa (isDirect · = true) q) :
    IsQueryBoundP (simulateQ rhoO oa) (IsOtherQuery hon) q := by
  have h := hq.simulateQ_of_step_le (impl := rhoO) (q := IsOtherQuery hon) (cost := 1)
    (fun t ht => ?_) (fun t ht => ?_)
  · rwa [mul_one] at h
  · rcases t with n | p | x
    · simp [isDirect] at ht
    · simp [isDirect] at ht
    · exact (isQueryBoundP_query_iff _ _ _).2 fun _ => Nat.one_pos
  · rcases t with n | p | x
    · exact (isQueryBoundP_query_iff _ _ _).2 fun h => h.elim
    · exact isQueryBoundP_tagged_of_honest hon rfl _
    · simp [isDirect] at ht

/-- The log of a run from the empty state has at most `q` entries of the non-honest owner. -/
theorem freshOtherCount_le_of_mem_support_runO {α : Type} {oa : OracleComp xSpec α} {q : ℕ}
    (hq : IsQueryBoundP oa (isDirect · = true) q) {z : α × OCache}
    (hz : z ∈ support (runO oa OwnedCache.empty)) :
    freshOtherCount hon OwnedCache.empty z.2 ≤ q := by
  have h := freshOtherCount_le_of_mem_support_run hon (isQueryBoundP_rhoO hq) OwnedCache.empty
    OwnedCache.empty hz
  rwa [freshOtherCount_self logged_empty, zero_add] at h

/-! ## Class counts -/

/-- **The class count**: the expected number of fresh compression queries of the class `cls`
that the program makes outside honest hashes, with a lazily sampled compression function. -/
noncomputable def classCount {α : Type} (cls : Security.Compression.Query → Bool)
    (oa : OracleComp xSpec α) : ℝ≥0∞ :=
  ∑' z, Pr{let u ← runO oa OwnedCache.empty}[u = z] *
    (freshClassCount hon cls OwnedCache.empty z.2 : ℝ≥0∞)

/-- Weighted counts of classes in a list: if the weights of the classes of every element add up
to at most `W`, the weighted counts add up to at most `W` times the count of the base. -/
theorem sum_weighted_countP_le {β : Type} (L : List β) (base : β → Bool)
    (l : List ((β → Bool) × ℕ)) (W : ℕ)
    (hW : ∀ x, (l.map fun cw => if cw.1 x = true then cw.2 else 0).sum ≤ W) :
    (l.map fun cw => cw.2 * L.countP fun e => base e && cw.1 e).sum ≤ W * L.countP base := by
  induction L with
  | nil => simp
  | cons e L ih =>
    have hsplit : (l.map fun cw => cw.2 * (e :: L).countP fun e => base e && cw.1 e).sum =
        (l.map fun cw => cw.2 * L.countP fun e => base e && cw.1 e).sum +
          (l.map fun cw => cw.2 * if (base e && cw.1 e) = true then 1 else 0).sum := by
      rw [← List.sum_map_add]
      refine congrArg List.sum (List.map_congr_left fun cw _ => ?_)
      rw [List.countP_cons, mul_add]
    rw [hsplit, List.countP_cons, mul_add]
    refine add_le_add ih ?_
    cases hb : base e with
    | false => simp
    | true =>
      simp only [Bool.true_and, ↓reduceIte, mul_one]
      refine le_trans (le_of_eq ?_) (hW e)
      refine congrArg List.sum (List.map_congr_left fun cw _ => ?_)
      split <;> simp

/-- **Classes share the budget.** Take classes with weights whose sum, at every compression
query, is at most `W`. For a program with at most `q` compression queries outside honest hashes,
the weighted class counts add up to at most `W * q`. -/
theorem sum_classCount_le {α : Type} {oa : OracleComp xSpec α} {q : ℕ}
    (hq : IsQueryBoundP oa (isDirect · = true) q)
    (l : List ((Security.Compression.Query → Bool) × ℕ)) (W : ℕ)
    (hW : ∀ x, (l.map fun cw => if cw.1 x = true then cw.2 else 0).sum ≤ W) :
    (l.map fun cw => (cw.2 : ℝ≥0∞) * classCount cw.1 oa).sum ≤ (W : ℝ≥0∞) * q := by
  have e : (l.map fun cw => (cw.2 : ℝ≥0∞) * classCount cw.1 oa).sum =
      ∑' z, Pr{let u ← runO oa OwnedCache.empty}[u = z] *
        (l.map fun cw : (Security.Compression.Query → Bool) × ℕ => (cw.2 : ℝ≥0∞) *
          (freshClassCount hon cw.1 OwnedCache.empty z.2 : ℝ≥0∞)).sum := by
    rw [tsum_mul_list_sum]
    refine congrArg List.sum (List.map_congr_left fun cw _ => ?_)
    rw [classCount, ← ENNReal.tsum_mul_left]
    exact tsum_congr fun z => mul_left_comm _ _ _
  rw [e]
  refine tsum_prEvent_mul_le_of_forall_mem_support _ fun z hz => ?_
  have h := sum_weighted_countP_le z.2.log
    (fun e : Bool × Security.Compression.Query =>
      !hon e.1 && ((OwnedCache.empty : OCache).cache e.2).isNone)
    (l.map fun cw => (fun e : Bool × Security.Compression.Query => cw.1 e.2, cw.2)) W
    (fun x => by simpa [List.map_map, Function.comp_def] using hW x.2)
  have hn : (l.map fun cw : (Security.Compression.Query → Bool) × ℕ => (cw.2 : ℝ≥0∞) *
      (freshClassCount hon cw.1 OwnedCache.empty z.2 : ℝ≥0∞)).sum =
      (((l.map fun cw : (Security.Compression.Query → Bool) × ℕ =>
        cw.2 * freshClassCount hon cw.1 OwnedCache.empty z.2).sum : ℕ) : ℝ≥0∞) := by
    rw [Nat.cast_list_sum, List.map_map]
    refine congrArg List.sum (List.map_congr_left fun cw _ => ?_)
    simp
  rw [hn, ← Nat.cast_mul, Nat.cast_le]
  refine le_trans (le_of_eq ?_) (h.trans (Nat.mul_le_mul_left W
    (freshOtherCount_le_of_mem_support_runO hq hz)))
  rw [List.map_map]
  rfl

/-- A class count is at most the number of compression queries. -/
theorem classCount_le {α : Type} {oa : OracleComp xSpec α} {q : ℕ}
    (hq : IsQueryBoundP oa (isDirect · = true) q) (cls : Security.Compression.Query → Bool) :
    classCount cls oa ≤ q := by
  have h := sum_classCount_le hq [(cls, 1)] 1 fun x => by simp; split <;> simp
  simpa using h

/-! ## Fresh hits -/

section Hit

variable {cls : Security.Compression.Query → Bool} {ε : ℝ≥0∞}

/-- A count of fresh entries from a later state is at most the count from the empty state. -/
theorem freshClassCount_le_empty (s₀ s : OCache) :
    freshClassCount hon cls s₀ s ≤ freshClassCount hon cls OwnedCache.empty s := by
  refine List.countP_mono_left fun e _ he => ?_
  simp only [Bool.and_eq_true] at he ⊢
  exact ⟨⟨he.1.1, rfl⟩, he.2⟩

/-- The potential of fresh hits from a state whose logged points are cached. -/
theorem prEvent_freshHit_runO_le {hit : (x : Security.Compression.Query) → x.Out → Prop}
    (hε : ∀ x, Pr{let u ← ($ᵗ compSpec.Range x : ProbComp (compSpec.Range x))}[hit x u] ≤ ε)
    (hcls : ∀ x u, hit x u → cls x = true) {α : Type} (oa : OracleComp xSpec α) {s₀ : OCache}
    (hs₀ : s₀.Logged) :
    Pr{let z ← runO oa s₀}[FreshHit hon s₀ hit z.2] ≤
      ∑' z, Pr{let u ← runO oa s₀}[u = z] * (ε * freshClassCount hon cls s₀ z.2) :=
  (prEvent_mono_of_support _ _ _ fun _ _ h => .inr h).trans
    ((credit_freshHit hε hcls s₀).prEvent_le _ s₀ (not_freshBad_self hs₀))

/-- **Fresh hits cost the class count.** Let a uniform answer at any compression query satisfy
`hit` with probability at most `ε`, and only at queries of the class `cls`. The probability that
some compression query of the program, fresh and outside honest hashes, has an answer with `hit`
is at most `ε * classCount cls oa`. -/
theorem prEvent_freshHit_le_classCount {hit : (x : Security.Compression.Query) → x.Out → Prop}
    (hε : ∀ x, Pr{let u ← ($ᵗ compSpec.Range x : ProbComp (compSpec.Range x))}[hit x u] ≤ ε)
    (hcls : ∀ x u, hit x u → cls x = true) {α : Type} (oa : OracleComp xSpec α) :
    Pr{let z ← runO oa OwnedCache.empty}[FreshHit hon OwnedCache.empty hit z.2] ≤
      ε * classCount cls oa := by
  refine (prEvent_freshHit_runO_le hε hcls oa logged_empty).trans (le_of_eq ?_)
  rw [classCount, ← ENNReal.tsum_mul_left]
  exact tsum_congr fun z => mul_left_comm _ _ _

/-- **Fresh hits of a second stage.** The predicate may be a function of the result `a` of the
first stage and of the state `s₁` that it reaches. An event of the whole run that implies a hit
of this predicate at a compression query of the second stage, fresh after `s₁` and outside
honest hashes, has probability at most `ε * classCount cls (oa >>= ob)`. -/
theorem prEvent_bind_freshHit_le {α β : Type} (oa : OracleComp xSpec α)
    (ob : α → OracleComp xSpec β)
    {hit : α → OCache → (x : Security.Compression.Query) → x.Out → Prop}
    (hε : ∀ a s x,
      Pr{let u ← ($ᵗ compSpec.Range x : ProbComp (compSpec.Range x))}[hit a s x u] ≤ ε)
    (hcls : ∀ a s x u, hit a s x u → cls x = true) (E : β × OCache → Prop)
    (hE : ∀ y ∈ support (runO oa OwnedCache.empty), ∀ z ∈ support (runO (ob y.1) y.2),
      E z → FreshHit hon y.2 (hit y.1 y.2) z.2) :
    Pr{let z ← runO (oa >>= ob) OwnedCache.empty}[E z] ≤ ε * classCount cls (oa >>= ob) := by
  rw [classCount, runO_bind, prEvent_bind_eq_tsum, tsum_prEvent_bind_mul,
    ← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun y => ?_
  rw [mul_left_comm]
  by_cases hy : y ∈ support (runO oa OwnedCache.empty)
  · refine mul_le_mul_right ?_ _
    have hlog : y.2.Logged := logged_of_mem_support_run _ logged_empty hy
    refine (prEvent_mono_of_support _ _ _ fun z hz h => hE y hy z hz h).trans ?_
    refine (prEvent_freshHit_runO_le (hε y.1 y.2) (hcls y.1 y.2) (ob y.1) hlog).trans ?_
    rw [← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun z => ?_
    rw [mul_left_comm]
    exact mul_le_mul_right (mul_le_mul_right
      (Nat.cast_le.mpr (freshClassCount_le_empty y.2 z.2)) _) _
  · simp [prEvent_eq_zero_of_not_mem_support _ hy]

end Hit

/-! ## Counts in two experiments -/

/-- The expectation of a count of at most `q` as the sum of its tail events. -/
theorem tsum_mul_eq_sum_tail {α : Type} (mx : ProbComp α) (f : α → ℕ) (q : ℕ)
    (hf : ∀ x ∈ support mx, f x ≤ q) :
    ∑' x, Pr{let y ← mx}[y = x] * (f x : ℝ≥0∞) =
      ∑ k ∈ Finset.range q, Pr{let x ← mx}[k < f x] := by
  classical
  have e : ∀ k, Pr{let x ← mx}[k < f x] =
      ∑' x, Pr{let y ← mx}[y = x] * (if k < f x then 1 else 0) := fun k => by
    rw [prEvent_eq_tsum_ite]
    exact tsum_congr fun x => by split <;> simp
  simp only [e]
  rw [← Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable]
  · refine tsum_congr fun x => ?_
    by_cases hx : x ∈ support mx
    · rw [← Finset.mul_sum]
      congr 1
      have h := hf x hx
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_one]
      congr 1
      rw [show (Finset.range q).filter (fun k => k < f x) = Finset.range (f x) from by
        ext k; simp only [Finset.mem_filter, Finset.mem_range]; omega]
      exact (Finset.card_range _).symm
    · simp [prEvent_eq_zero_of_not_mem_support _ hx]

/-- **A count in two experiments.** If every tail event of a count of at most `q` in the first
experiment has at most the probability of the tail event of a count in the second, plus `δ`,
the expectation of the first count is at most that of the second, plus `q * δ`. -/
theorem tsum_mul_le_add_of_prEvent_le {α β : Type} (mx : ProbComp α) (my : ProbComp β)
    (f : α → ℕ) (g : β → ℕ) (q : ℕ) (hf : ∀ x ∈ support mx, f x ≤ q) (δ : ℝ≥0∞)
    (h : ∀ k, Pr{let x ← mx}[k < f x] ≤ Pr{let y ← my}[k < g y] + δ) :
    ∑' x, Pr{let y ← mx}[y = x] * (f x : ℝ≥0∞) ≤
      ∑' y, Pr{let z ← my}[z = y] * (g y : ℝ≥0∞) + q * δ := by
  classical
  rw [tsum_mul_eq_sum_tail mx f q hf]
  have hg : ∑ k ∈ Finset.range q, Pr{let y ← my}[k < g y] ≤
      ∑' y, Pr{let z ← my}[z = y] * (g y : ℝ≥0∞) := by
    have e : ∀ k, Pr{let y ← my}[k < g y] =
        ∑' y, Pr{let z ← my}[z = y] * (if k < g y then 1 else 0) := fun k => by
      rw [prEvent_eq_tsum_ite]
      exact tsum_congr fun x => by split <;> simp
    simp only [e]
    rw [← Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable]
    refine tsum_le_tsum fun y => ?_
    rw [← Finset.mul_sum]
    refine mul_le_mul_right ?_ _
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_one,
      Nat.cast_le]
    refine (Finset.card_le_card (fun k hk => ?_)).trans (Finset.card_range (g y)).le
    simp only [Finset.mem_filter, Finset.mem_range] at hk ⊢
    exact hk.2
  calc ∑ k ∈ Finset.range q, Pr{let x ← mx}[k < f x]
      ≤ ∑ k ∈ Finset.range q, (Pr{let y ← my}[k < g y] + δ) := Finset.sum_le_sum fun k _ => h k
    _ = ∑ k ∈ Finset.range q, Pr{let y ← my}[k < g y] + q * δ := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ _ := add_le_add hg le_rfl

end BonsaiProof.Compression
