import BonsaiProof.Compression.WotsSafe
import BonsaiProof.Compression.Recorded

/-!
# Counting the compression queries of a program

Lemmas for the counts of the classes of compression queries: a program whose queries are not
compression queries of the program logs none, and weighted counts of a recorded list.

- `prEvent_bind_le_add_tsum₃`: an event after three draws, split at the second.
- `NoDirX`, `noDir_honQ`, `noDir_liftM`, `clsCount_le_of_noDir`: honest hashes and samples are no
  compression queries of the program, and a program that makes none logs none.
- `fst_run_simulateQ_logging`, `Natural.fst_run_logging`: the logging family computes what the
  family computes.
- `okRoles_true`: every role is allowed in the trivial budget.
- `run'_implR_eq`: the lazy run as the run with the owned log.
- `wtSum`, `wtSum_le`, `wtSum_ind`, `wtSum_add`, `wtSum_mul`, `wtSum_mono`: the weighted count of
  a list.
- `tsum_mul_natCast_add`, `tsum_mul_natCast_mul`: expectations of natural numbers.
-/

open OracleSpec OracleComp ENNReal

namespace BonsaiProof.Compression

open BonsaiSpec BonsaiSpec.Scheme BonsaiSpec.Security BonsaiSpec.Security.Notions
  BonsaiProof.Scheme BonsaiProof.StandardModel BonsaiProof.StandardModel.Collection
  BonsaiProof.ROM

/-- A pointwise bound by a second event and an expectation over a third computation, after a
first stage. -/
theorem prEvent_bind_le_add_tsum₃ {α β γ δ : Type} (mx : ProbComp α) (f : α → ProbComp β)
    (g : α → ProbComp γ) (k : α → ProbComp δ) (p : β → Prop) (r : γ → Prop) (ε : ℝ≥0∞)
    (φ : δ → ℝ≥0∞)
    (h : ∀ a ∈ support mx, Pr{let y ← f a}[p y] ≤
      Pr{let y ← g a}[r y] + ε * ∑' y, Pr{let u ← k a}[u = y] * φ y) :
    Pr{let y ← mx >>= f}[p y] ≤
      Pr{let y ← mx >>= g}[r y] + ε * ∑' y, Pr{let u ← mx >>= k}[u = y] * φ y := by
  rw [prEvent_bind_eq_tsum, prEvent_bind_eq_tsum, tsum_prEvent_bind_mul,
    ← ENNReal.tsum_mul_left, ← tsum_add]
  refine tsum_le_tsum fun a => ?_
  by_cases ha : a ∈ support mx
  · rw [mul_left_comm ε, ← mul_add]
    exact mul_le_mul_right (h a ha) _
  · simp [prEvent_eq_zero_of_not_mem_support _ ha]

/-! ## The log of the ideal end -/

/-- A query of a program is no compression query. -/
def NoDirX : xSpec.Domain → Prop := fun t => isDirect t = false

theorem noDir_honQ (p : Point) : AllQueriesSatisfy (honQ p) NoDirX :=
  (allQueriesSatisfy_query_iff _ _).2 rfl

theorem noDir_liftM {α : Type} (p : ProbComp α) :
    AllQueriesSatisfy (liftM p : OracleComp xSpec α) NoDirX := by
  induction p using OracleComp.inductionOn with
  | pure a => exact allQueriesSatisfy_pure _ _
  | query_bind n k ih =>
    rw [liftM_bind]
    refine allQueriesSatisfy_bind ?_ ih
    change AllQueriesSatisfy (liftM (xSpec.query (.inl n))) NoDirX
    exact (allQueriesSatisfy_query_iff _ _).2 rfl

/-- A program without compression queries logs none. -/
theorem clsCount_le_of_noDir (cls : Security.Compression.Query → Bool) {α : Type}
    {P : OracleComp xSpec α} (h : AllQueriesSatisfy P NoDirX) {s : OCache} {z : α × OCache}
    (hz : z ∈ support (runO P s)) : clsCount cls z.2 ≤ clsCount cls s := by
  induction P using OracleComp.inductionOn generalizing s with
  | pure a =>
    simp only [runO, simulateQ_pure, StateT.run_pure, support_pure,
      Set.mem_singleton_iff] at hz
    rw [hz]
  | query_bind t k ih =>
    rw [allQueriesSatisfy_query_bind_iff] at h
    rw [runO_bind, mem_support_bind_iff] at hz
    obtain ⟨y, hy, hz⟩ := hz
    refine (ih y.1 (h.2 y.1) hz).trans ((clsCount_query cls t s hy).trans (le_of_eq ?_))
    have ht : isDirect t = false := h.1
    rcases t with n | p | x
    · rfl
    · rfl
    · cases ht

end BonsaiProof.Compression

namespace BonsaiProof.Compression

open BonsaiSpec BonsaiSpec.Scheme BonsaiSpec.Security BonsaiSpec.Security.Notions
  BonsaiProof.Scheme BonsaiProof.Generic BonsaiProof.Generic.Wots BonsaiProof.StandardModel
  BonsaiProof.StandardModel.Collection BonsaiProof.StandardModel.Wots BonsaiProof.ROM

/- Unfolding the first stage of `redWots` evaluates the sampler of a table of all addresses. -/
attribute [local irreducible] Wots.choose

section Logging

variable {m : Type → Type} [Monad m] [LawfulMonad m]

/-- The logged run of a program over the hash oracles returns the value of its run. -/
theorem fst_run_simulateQ_logging (Hm : Hashes m) {α : Type}
    (P : OracleComp Oracle.hashSpec α) (log : Array Scheme.Query) :
    Prod.fst <$> (simulateQ (⟨fun p => Hm.logging.query p⟩ :
      QueryImpl Oracle.hashSpec (StateT (Array Scheme.Query) m)) P).run log =
      simulateQ (⟨fun p => Hm.query p⟩ : QueryImpl Oracle.hashSpec m) P := by
  induction P using OracleComp.inductionOn generalizing log with
  | pure a => simp
  | query_bind t k ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, map_bind]
    change (Hm.logging.query t).run log >>= _ = Hm.query t >>= _
    rw [logging_run, bind_assoc]
    simp only [pure_bind]
    exact bind_congr fun u => ih u _

/-- **The logged run of a function of the specification returns its value**, in every monad. -/
theorem Natural.fst_run_logging {α : Type}
    {g : (m : Type → Type) → [Monad m] → Hashes m → m α} (hg : Natural g) (Hm : Hashes m)
    (log : Array Scheme.Query) :
    Prod.fst <$> (g (StateT (Array Scheme.Query) m) Hm.logging).run log = g m Hm := by
  have e1 := hg.simulateQ_oracle_hash (n := m) ⟨fun p => Hm.query p⟩
  have e2 := hg.simulateQ_oracle_hash (n := StateT (Array Scheme.Query) m)
    ⟨fun p => Hm.logging.query p⟩
  have e1' : Hashes.ofImpl (⟨fun p => Hm.query p⟩ : QueryImpl Oracle.hashSpec m) = Hm := rfl
  have e2' : Hashes.ofImpl (⟨fun p => Hm.logging.query p⟩ :
      QueryImpl Oracle.hashSpec (StateT (Array Scheme.Query) m)) = Hm.logging := rfl
  rw [e1'] at e1
  rw [e2'] at e2
  rw [← e1, ← e2]
  exact fst_run_simulateQ_logging Hm _ log

end Logging

theorem okRoles_true (S : Node) : OkRoles (fun _ => True) S :=
  ⟨fun _ _ _ => trivial, fun _ _ _ => trivial, fun _ _ _ => trivial, fun _ _ => trivial⟩

/-! ## The lazy runs -/

/-- The output of a program with a lazily sampled compression function is the output of its run
with the log. -/
theorem run'_implR_eq {α : Type} (oa : OracleComp xSpec α) :
    (simulateQ implR oa).run' ∅ = Prod.fst <$> runO oa OwnedCache.empty := by
  have h := map_runO oa OwnedCache.empty
  rw [StateT.run'_eq, show (∅ : Security.Compression.compSpec.QueryCache) =
    (OwnedCache.empty : OCache).cache from rfl, ← h, Functor.map_map]
  rfl

end BonsaiProof.Compression

namespace BonsaiProof.Compression

open BonsaiSpec BonsaiSpec.Scheme BonsaiSpec.Security BonsaiSpec.Security.Notions
  BonsaiProof.Scheme BonsaiProof.Generic BonsaiProof.Generic.Wots BonsaiProof.StandardModel
  BonsaiProof.StandardModel.Collection BonsaiProof.StandardModel.Wots BonsaiProof.ROM

/-- The weighted count of a list of compression queries. -/
def wtSum (wt : Security.Compression.Query → ℕ) (L : List Security.Compression.Query) : ℕ :=
  (L.map wt).sum

theorem wtSum_le {wt : Security.Compression.Query → ℕ} {W : ℕ} (hW : ∀ x, wt x ≤ W)
    (L : List Security.Compression.Query) : wtSum wt L ≤ W * L.length := by
  induction L with
  | nil => simp [wtSum]
  | cons x L ih =>
    have h := hW x
    simp only [wtSum, List.map_cons, List.sum_cons, List.length_cons] at ih ⊢
    rw [Nat.mul_succ]
    omega

/-- The count of a class is the weighted count of its indicator. -/
theorem wtSum_ind (cls : Security.Compression.Query → Bool)
    (L : List Security.Compression.Query) :
    wtSum (fun x => if cls x = true then 1 else 0) L = L.countP cls := by
  induction L with
  | nil => rfl
  | cons x L ih =>
    simp only [wtSum, List.map_cons, List.sum_cons, List.countP_cons] at ih ⊢
    rw [ih]
    split <;> omega

theorem wtSum_add (w₁ w₂ : Security.Compression.Query → ℕ)
    (L : List Security.Compression.Query) :
    wtSum (fun x => w₁ x + w₂ x) L = wtSum w₁ L + wtSum w₂ L := by
  simp [wtSum, List.sum_map_add]

theorem wtSum_mul (c : ℕ) (w : Security.Compression.Query → ℕ)
    (L : List Security.Compression.Query) : wtSum (fun x => c * w x) L = c * wtSum w L := by
  simp [wtSum, List.sum_map_mul_left]

theorem wtSum_mono {w₁ w₂ : Security.Compression.Query → ℕ} (h : ∀ x, w₁ x ≤ w₂ x)
    (L : List Security.Compression.Query) : wtSum w₁ L ≤ wtSum w₂ L :=
  List.sum_le_sum fun x _ => h x

/-- The expectation of a sum of two counts. -/
theorem tsum_mul_natCast_add {α : Type} (mx : ProbComp α) (f g : α → ℕ) :
    ∑' x, Pr{let u ← mx}[u = x] * ((f x + g x : ℕ) : ℝ≥0∞) =
      ∑' x, Pr{let u ← mx}[u = x] * (f x : ℝ≥0∞) + ∑' x, Pr{let u ← mx}[u = x] * (g x : ℝ≥0∞) := by
  simp only [Nat.cast_add, mul_add]
  exact tsum_add

/-- The expectation of a multiple of a count. -/
theorem tsum_mul_natCast_mul {α : Type} (mx : ProbComp α) (c : ℕ) (f : α → ℕ) :
    ∑' x, Pr{let u ← mx}[u = x] * ((c * f x : ℕ) : ℝ≥0∞) =
      c * ∑' x, Pr{let u ← mx}[u = x] * (f x : ℝ≥0∞) := by
  rw [← ENNReal.tsum_mul_left]
  refine tsum_congr fun x => ?_
  rw [Nat.cast_mul]
  ring

end BonsaiProof.Compression
