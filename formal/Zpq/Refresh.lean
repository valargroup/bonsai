module

public import Zpq.ByteFollows

@[expose] public section
namespace Zpq.Game.Selection.Reserve
open ByteTrace Finset
noncomputable section
open scoped Classical

/-- Replace one coordinate in place. Only the first copy is observable. -/
def put (i : Cell) (v : Value i) : Pool → Pool
  | [] => [⟨i,v⟩]
  | ⟨j,u⟩::p => if j = i then ⟨i,v⟩::p else ⟨j,u⟩::put i v p

theorem peek_put (i : Cell) (v : Value i) (p : Pool) : peek (put i v p) i = v := by
  unfold peek
  induction p with
  | nil => simp [put,take,first]
  | cons row p ih =>
    obtain ⟨j,u⟩ := row
    by_cases e : j = i
    · subst j; simp [put,take,first]
    · simp only [put,e,↓reduceIte,take,↓reduceDIte,first_bind,first,ih]

theorem peek_keep {i j : Cell} (e : j ≠ i) (v : Value i) (p : Pool) :
    peek (put i v p) j = peek p j := by
  unfold peek
  induction p with
  | nil => simp [put,take,Ne.symm e,first_bind,first]
  | cons row p ih =>
    obtain ⟨k,u⟩ := row
    by_cases a : k = i
    · subst k; simp [put,take,Ne.symm e,first_bind,first]
    · by_cases b : k = j
      · subst k; simp [put,take,e,first]
      · simp only [put,a,↓reduceIte,take,b,↓reduceDIte,first_bind,first,ih]

theorem refresh (is : List Cell) (i : Cell) (mem : i ∈ is) (f : Pool → ℚ) :
    expect (fill is) f =
      expect (fill is) (fun p => expect (draw i) (fun v => f (put i v p))) := by
  induction is generalizing f with
  | nil => contradiction
  | cons j js ih =>
    by_cases e : j = i
    · subst j
      simp only [fill,expect_bind,expect,put,↓reduceIte,expect_const]
      exact commute _ _ _
    · simp only [fill,expect_bind,expect,put,e,↓reduceIte]
      congr 1
      funext u
      exact ih (by simpa [Ne.symm e] using mem) (fun p => f (⟨j,u⟩::p))

abbrev identityNames : Naming := fun _ => Equiv.refl _

def cell (k : Binding) := Cell.hash .blake2b (privateKey identityNames 1 k)

theorem cell_inj : Function.Injective cell := by
  intro i j e
  exact (private_inj (Cell.hash.inj e).2).2

def replaceRow (p : Pool) (k : Binding) (v : Bytes) := put (cell k) v p
def row (p : Pool) (k : Binding) : Bytes := peek p (cell k)

theorem row_set (p : Pool) (k : Binding) (v : Bytes) : row (replaceRow p k v) k = v :=
  peek_put _ _ _

theorem row_keep {k j : Binding} (ne : j ≠ k) (p : Pool) (v : Bytes) :
    row (replaceRow p k v) j = row p j :=
  peek_keep (i := cell k) (j := cell j) (fun e => ne (cell_inj e)) v p

theorem public_keep (p : Pool) (k : Binding) (v : Bytes) :
    publicPool (replaceRow p k v) = publicPool p := by
  suffices ∀ (i : Cell) (u : Value i), publicCell i = false →
      publicPool (put i u p) = publicPool p from this (cell k) v rfl
  intro i u hi
  change List.filter (fun z => publicCell z.1) (put i u p) =
    List.filter (fun z => publicCell z.1) p
  induction p with
  | nil => simp [put,hi]
  | cons z p ih =>
    obtain ⟨j,a⟩ := z
    by_cases e : j = i
    · subst j; simp [put,hi]
    · simp only [put,e,↓reduceIte,List.filter_cons,ih]

theorem countList (n : ℕ) (l : List Bytes) :
    (univ.filter (fun a : Block n => bytesOf a ∈ l)).card ≤ l.length := by
  refine le_trans ?_ l.toFinset_card_le
  rw [← card_image_of_injective _ (@bytes_inj n)]
  refine card_le_card ?_
  intro y hy
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hy
  exact List.mem_toFinset.mpr (mem_filter.mp ha).2

set_option exponentiation.threshold 512 in
theorem hitList (l : List Bytes) :
    expect (sampleBytes 64) (fun v => if v ∈ l then 1 else 0) ≤ (l.length:ℚ) / 2^512 := by
  rw [bytes_uniform,show (256:ℚ)^64 = 2^512 by norm_num]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one,Nat.cast_le]
  exact countList 64 l

end
end Zpq.Game.Selection.Reserve
end
