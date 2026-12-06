module

public import Zpq.FirstVisit

@[expose] public section
namespace Zpq.Game.Selection.Reserve
open ByteTrace Finset
noncomputable section
open scoped Classical

def price (xs : List Binding) (q : ℕ) (k : Binding) : ℕ :=
  if k ∈ xs then (past k xs).length + q else 0

theorem pairStep (n : ℕ) : pairs (n+1) = pairs n + n := by
  unfold pairs
  cases n with
  | zero => decide
  | succ n =>
    simp only [Nat.add_sub_cancel]
    rw [show (n+1+1)*(n+1) = (n+1)*n + 2*(n+1) by ring]
    omega

theorem priceBound (ks : Finset Binding) (q : ℕ) (xs : List Binding) :
    ∑ k ∈ ks, price xs q k ≤ pairs xs.length + xs.length*q := by
  induction xs using List.reverseRecOn with
  | nil => simp [price,pairs]
  | append_singleton xs a ih =>
    have point (k : Binding) : price (xs ++ [a]) q k ≤
        price xs q k + if k = a then xs.length + q else 0 := by
      by_cases old : k ∈ xs
      · simp [price,old,past_old old]
      · by_cases same : k = a
        · subst k; simp [price,old,past_new old]
        · simp [price,old,same]
    refine (sum_le_sum fun k _ => point k).trans ?_
    rw [sum_add_distrib,sum_ite_eq',List.length_append,List.length_singleton,pairStep,Nat.succ_mul]
    split <;> omega

theorem put_put (p : Pool) (i : Cell) (u v : Value i) :
    put i u (put i v p) = put i u p := by
  induction p with
  | nil => simp [put]
  | cons z p ih =>
    obtain ⟨j,a⟩ := z
    by_cases e : j = i
    · subst j; simp [put]
    · simp [put,e,ih]

/-- A path fixes whether a coordinate is visited and its entire past
before it reads that coordinate. Its predictor gets a masked pool. -/
structure Plan (q : ℕ) where
  path : Pool → List Binding
  fixed : ∀ p k v, stamp k (path (replaceRow p k v)) = stamp k (path p)
  predict : Pool → Binding → List Bytes
  budget : ∀ p k, (predict p k).length ≤ q

namespace Plan
variable {q : ℕ} (d : Plan q)

def guesses (p : Pool) (k : Binding) := d.predict (replaceRow p k []) k

def targets (p : Pool) (k : Binding) :=
  (past k (d.path p)).map (row p) ++ d.guesses p k

def Hit (p : Pool) (k : Binding) := k ∈ d.path p ∧ row p k ∈ d.targets p k

def cost (k : Binding) (p : Pool) : ℚ := if d.Hit p k then 1 else 0

theorem fixedHit (p : Pool) (k : Binding) (v : Bytes) :
    d.Hit (replaceRow p k v) k ↔ k ∈ d.path p ∧ v ∈ d.targets p k := by
  have eq := d.fixed p k v
  unfold stamp at eq
  unfold Hit
  by_cases old : k ∈ d.path p
  · rw [ite_eq_left old] at eq
    split at eq
    · next h =>
      have same : (past k (d.path p)).map (row (replaceRow p k v)) =
          (past k (d.path p)).map (row p) :=
        List.map_congr_left fun j hj => row_keep (by rintro rfl; exact past_free _ _ hj) _ _
      have mask : replaceRow (replaceRow p k v) k [] = replaceRow p k [] := put_put _ (cell k) _ _
      simp only [h,old,row_set,targets,Option.some.inj eq,same,guesses,mask]
    · contradiction
  · rw [ite_eq_right old] at eq
    split at eq
    · contradiction
    · next h => simp [h,old]

theorem one (p : Pool) (k : Binding) :
    expect (draw (cell k)) (fun v => d.cost k (replaceRow p k v)) ≤
      (price (d.path p) q k : ℚ) / 2^512 := by
  change expect (sampleBytes 64) (fun v => if d.Hit (replaceRow p k v) k then 1 else 0) ≤ _
  simp_rw [d.fixedHit]
  by_cases old : k ∈ d.path p
  · simp only [old,true_and,price,↓reduceIte]
    refine (hitList _).trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr ?_) (by positivity))
    rw [targets,List.length_append,List.length_map]
    exact Nat.add_le_add_left (d.budget _ _) _
  · simp [old,expect_const,price]

theorem perKey (is : List Cell) (k : Binding) (mem : cell k ∈ is) :
    expect (fill is) (d.cost k) ≤
      expect (fill is) (fun p => (price (d.path p) q k : ℚ) / 2^512) := by
  rw [refresh is (cell k) mem (d.cost k)]
  exact expect_mono _ fun p => d.one p k

theorem onSupport (c : Coins α) {f g : α → ℚ}
    (all : Every (fun x => f x ≤ g x) c) : expect c f ≤ expect c g := by
  induction c with
  | result => exact all
  | draw n k ih =>
    rw [expect,expect]
    exact div_le_div_of_nonneg_right (sum_le_sum fun i _ => ih i (all i)) (by positivity)

theorem bound (is : List Cell) (n : ℕ) (loss : Pool → ℚ)
    (all : Every (fun p => (d.path p).length ≤ n ∧ loss p ≤ 1 ∧
      (0 < loss p → ∃ k, cell k ∈ is ∧ d.Hit p k)) (fill is)) :
    expect (fill is) loss ≤ (pairs n + n*q : ℕ) / (2:ℚ)^512 := by
  let ks := (is.toFinset.image (Function.invFun cell)).filter fun k => cell k ∈ is
  have le : expect (fill is) loss ≤ expect (fill is) (fun p => ∑ k ∈ ks, d.cost k p) := by
    refine onSupport _ (everyMap _ all ?_)
    rintro p ⟨_,one,hit⟩
    have nn (k) (_ : k ∈ ks) : 0 ≤ d.cost k p := by unfold cost; split <;> norm_num
    by_cases pos : 0 < loss p
    · obtain ⟨k,mem,h⟩ := hit pos
      have belongs : k ∈ ks := mem_filter.mpr ⟨mem_image.mpr
        ⟨_,List.mem_toFinset.mpr mem,Function.leftInverse_invFun cell_inj k⟩,mem⟩
      refine one.trans (le_trans ?_ (single_le_sum nn belongs))
      simp [cost,h]
    · exact (le_of_not_gt pos).trans (sum_nonneg nn)
  rw [expectSum] at le
  refine le.trans ((sum_le_sum fun k hk => d.perKey is k (mem_filter.mp hk).2).trans ?_)
  rw [← expectSum]
  refine le_trans ?_ (expect_const (fill is) _).le
  refine onSupport _ (everyMap _ all ?_)
  rintro p ⟨size,_,_⟩
  rw [← sum_div,← Nat.cast_sum]
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine Nat.cast_le.mpr ((priceBound ks q _).trans (Nat.add_le_add ?_ (Nat.mul_le_mul_right _ size)))
  exact Nat.div_le_div_right (Nat.mul_le_mul size (Nat.sub_le_sub_right size 1))

end Plan
end
end Zpq.Game.Selection.Reserve
end
