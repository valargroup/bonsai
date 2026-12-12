import BonsaiProof.Compression.HopUdCount

/-!
# Weighted counts in the hybrids of SM-UD

The terms that are bounded in one game share the cost of the adversary through one functional of
the recorded compression queries: the sum of the weights of the classes of a query. Its
expectation moves between the hybrids at the cost of the hops, once for the whole functional
and not once for each class.

- `cntW`, `udCountW`: the weighted count of the recorded compression queries, and its
  expectation in hybrid `k + 1`.
- `cntW_ind`, `udCountW_ind`: the count of a class is the weighted count of its indicator.
- `cntW_le`, `udCountW_le`: a weighted count is at most the largest weight times the cost of the
  adversary.
- `prEvent_cntW_outR_le`: the tail of a weighted count in hybrid `k` against hybrid `k + 1`.
- `udCountW_le_succ`, `udCountW_le_add`: the transfer between the hybrids.
-/

open OracleSpec OracleComp ENNReal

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

/-- The weighted count of the recorded compression queries of an output. -/
def cntW (wt : Security.Compression.Query → ℕ) : Option RecOut → ℕ
  | some y => wtSum wt y.2
  | none => 0

theorem cntW_ind (cls : Security.Compression.Query → Bool) (o : Option RecOut) :
    cntW (fun x => if cls x = true then 1 else 0) o = cntO cls o := by
  cases o with
  | none => rfl
  | some y => exact wtSum_ind cls y.2

section Lazy

variable (mode : Mode) (A : Security.Compression.Adversary)

/-- **The weighted count in hybrid `k + 1`**: the expectation of the weighted count of the
recorded compression queries in the ideal end of hybrid `k`. -/
noncomputable def udCountW (k : ℕ) (wt : Security.Compression.Query → ℕ) : ℝ≥0∞ :=
  ∑' o, Pr{let u ← outI mode A k}[u = o] * (cntW wt o : ℝ≥0∞)

theorem udCountW_ind (k : ℕ) (cls : Security.Compression.Query → Bool) :
    udCountW mode A k (fun x => if cls x = true then 1 else 0) = udCount mode A k cls := by
  simp only [udCountW, udCount, cntW_ind]

theorem udCountW_add (k : ℕ) (w₁ w₂ : Security.Compression.Query → ℕ) :
    udCountW mode A k (fun x => w₁ x + w₂ x) = udCountW mode A k w₁ + udCountW mode A k w₂ := by
  rw [udCountW, udCountW, udCountW, ← tsum_mul_natCast_add]
  refine tsum_congr fun o => ?_
  cases o with
  | none => rfl
  | some y => simp only [cntW, wtSum_add]

theorem udCountW_mul (k : ℕ) (c : ℕ) (w : Security.Compression.Query → ℕ) :
    udCountW mode A k (fun x => c * w x) = c * udCountW mode A k w := by
  rw [udCountW, udCountW, ← tsum_mul_natCast_mul]
  refine tsum_congr fun o => ?_
  cases o with
  | none => simp [cntW]
  | some y => simp only [cntW, wtSum_mul]

theorem udCountW_mono (k : ℕ) {w₁ w₂ : Security.Compression.Query → ℕ}
    (h : ∀ x, w₁ x ≤ w₂ x) : udCountW mode A k w₁ ≤ udCountW mode A k w₂ := by
  refine tsum_le_tsum fun o => mul_le_mul_right (Nat.cast_le.2 ?_) _
  cases o with
  | none => exact le_rfl
  | some y => exact wtSum_mono h y.2

/-- A weighted count is at most the largest weight times the cost of the adversary. -/
theorem cntW_le {q qs : ℕ} (hA : A.QueryBound q qs) (k : ℕ)
    {wt : Security.Compression.Query → ℕ} {W : ℕ} (hW : ∀ x, wt x ≤ W) {o : Option RecOut}
    (ho : o ∈ support (outI mode A k)) : cntW wt o ≤ W * q := by
  have hlen := cntO_le mode A hA k (fun _ => true) ho
  cases o with
  | none => exact Nat.zero_le _
  | some y =>
    have h1 : y.2.length ≤ q := by simpa [cntO] using hlen
    exact (wtSum_le hW y.2).trans (Nat.mul_le_mul_left W h1)

theorem udCountW_le {q qs : ℕ} (hA : A.QueryBound q qs) (k : ℕ)
    {wt : Security.Compression.Query → ℕ} {W : ℕ} (hW : ∀ x, wt x ≤ W) :
    udCountW mode A k wt ≤ (W : ℝ≥0∞) * q := by
  refine tsum_prEvent_mul_le_of_forall_mem_support _ fun o ho => ?_
  rw [← Nat.cast_mul, Nat.cast_le]
  exact cntW_le mode A hA k hW ho

/-- **The tail of a weighted count in hybrid `k + 1`**, in the real end of hybrid `k + 1`,
against the ideal end of hybrid `k`: they are equal. -/
theorem prEvent_cntW_outI_eq_outR (k : ℕ) (wt : Security.Compression.Query → ℕ) (j : ℕ) :
    Pr{let o ← outI mode A k}[j < cntW wt o] = Pr{let o ← outR mode A (k + 1)}[j < cntW wt o] := by
  have hl := prEvent_outI_eq_outR mode A k (fun y => decide (j < wtSum wt y.2))
    (by simp [wtSum])
  have conv : ∀ o : Option RecOut,
      ((o.map fun y : RecOut => decide (j < wtSum wt y.2)).getD false = true) ↔
        j < cntW wt o := by
    rintro (_ | y) <;> simp [cntW]
  simpa only [conv] using hl

/-- **The tail of a weighted count in hybrid `k`** is at most its tail in hybrid `k + 1`, plus
the bound of the hop. -/
theorem prEvent_cntW_outR_le (k : ℕ) (wt : Security.Compression.Query → ℕ) (j : ℕ) :
    Pr{let o ← outR mode A k}[j < cntW wt o] ≤
      Pr{let o ← outI mode A k}[j < cntW wt o] + udErr mode A k :=
  prEvent_outR_le mode A k fun o => j < cntW wt o

/-- **A weighted count moves from hybrid `k + 1` to hybrid `k + 2` at the cost of the hop
between them**, once for the whole count. -/
theorem udCountW_le_succ {q qs : ℕ} (hA : A.QueryBound q qs) (k : ℕ)
    {wt : Security.Compression.Query → ℕ} {W : ℕ} (hW : ∀ x, wt x ≤ W) :
    udCountW mode A k wt ≤
      udCountW mode A (k + 1) wt + (W * q : ℕ) * udErr mode A (k + 1) := by
  refine tsum_mul_le_add_of_prEvent_le _ _ _ _ (W * q)
    (fun o ho => cntW_le mode A hA k hW ho) _ fun j => ?_
  rw [prEvent_cntW_outI_eq_outR]
  exact prEvent_cntW_outR_le mode A (k + 1) wt j

/-- A weighted count in hybrid `k + 1` is at most that in hybrid `k + n + 1`, plus the largest
weight times the cost of the adversary times the bounds of the hops between them. -/
theorem udCountW_le_add {q qs : ℕ} (hA : A.QueryBound q qs) (k n : ℕ)
    {wt : Security.Compression.Query → ℕ} {W : ℕ} (hW : ∀ x, wt x ≤ W) :
    udCountW mode A k wt ≤ udCountW mode A (k + n) wt +
      (W * q : ℕ) * ∑ i ∈ Finset.range n, udErr mode A (k + 1 + i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := udCountW_le_succ mode A hA (k + n) hW
    have e : udErr mode A (k + 1 + n) = udErr mode A (k + n + 1) :=
      congrArg (udErr mode A) (by omega)
    rw [Finset.sum_range_succ, e]
    calc udCountW mode A k wt
        ≤ udCountW mode A (k + n) wt +
            (W * q : ℕ) * ∑ i ∈ Finset.range n, udErr mode A (k + 1 + i) := ih
      _ ≤ (udCountW mode A (k + n + 1) wt + (W * q : ℕ) * udErr mode A (k + n + 1)) +
            (W * q : ℕ) * ∑ i ∈ Finset.range n, udErr mode A (k + 1 + i) :=
          add_le_add_left h _
      _ = udCountW mode A (k + n + 1) wt + (W * q : ℕ) *
            (∑ i ∈ Finset.range n, udErr mode A (k + 1 + i) + udErr mode A (k + n + 1)) := by
          ring

end Lazy

end BonsaiProof.Compression
