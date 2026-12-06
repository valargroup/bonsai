module

public import Zpq.FiniteReserve

@[expose] public section
namespace Zpq.Game.Selection.Reserve
open ByteTrace Finset
noncomputable section
open scoped Classical

theorem zeroEvery (d : Coins α) (f : α → ℚ) (nn : ∀ x, 0 ≤ f x) :
    expect d f = 0 ↔ Every (fun x => f x = 0) d := by
  induction d with
  | result => rfl
  | draw b k ih =>
    have pos (i) (_ : i ∈ univ) : 0 ≤ expect (k i) f :=
      (expect_const (k i) 0).symm.le.trans (expect_mono _ nn)
    rw [expect,Every,div_eq_zero_iff,sum_eq_zero_iff_of_nonneg pos]
    simp [ih]

theorem transfer (a b : Coins α) (law : ∀ f, expect a f = expect b f) (p : α → Prop)
    (h : Every p a) : Every p b := by
  let f := fun x => if p x then (0:ℚ) else 1
  have nn (x) : 0 ≤ f x := by unfold f; split <;> norm_num
  have eq : (fun x => f x = 0) = p := by funext x; simp [f]
  rw [← eq,← zeroEvery b f nn,← law,zeroEvery _ _ nn,eq]
  exact h

theorem everyBind (d : Coins α) (k : α → Coins β) (p : β → Prop) :
    Every p (d.bind k) ↔ Every (fun x => Every p (k x)) d := by
  induction d with
  | result => rfl
  | draw _ _ ih => simp only [Coins.bind,Every,ih]

theorem takeTotal {i : Cell} {is : List Cell} (mem : i ∈ is) :
    Every (fun p => ∃ z, take i p = .result z) (fill is) := by
  induction is with
  | nil => simp at mem
  | cons j js ih =>
    rw [fill,everyBind]
    apply everyMap _ (gathered _ (fun _ => ∅))
    intro v _
    rw [everyBind]
    by_cases eq : j = i
    · subst j
      apply everyMap _ (gathered _ (fun _ => ∅))
      intro p _
      exact ⟨(v,p),by simp [take]⟩
    · apply everyMap _ (ih (by simpa [Ne.symm eq] using mem))
      rintro p ⟨z,ez⟩
      exact ⟨(z.1,⟨j,v⟩::z.2),by simp [take,eq,ez,Coins.bind]⟩

/-- Move a prefilled entry to the front even if the next chosen address
depends on earlier replies. All remaining entries retain their joint law. -/
theorem consume {i : Cell} {is : List Cell} (mem : i ∈ is)
    (k : Value i → Pool → Coins α)
    (next : Every (fun v => Every (fun rest => ∃ x, k v rest = .result x)
      (fill (is.erase i))) (draw i)) :
    Every (fun p => ∃ x, (take i p).bind (fun z => k z.1 z.2) = .result x) (fill is) := by
  let q := fun z : Value i × Pool => ∃ x, k z.1 z.2 = .result x
  let first := (draw i).bind fun v => (fill (is.erase i)).bind fun rest => .result (v,rest)
  have law (f) : expect first f = expect ((fill is).bind (take i)) f := by
    simp only [first,expect_bind,expect]
    exact (takeLaw i is (fun v rest => f (v,rest))).symm
  have h : Every q first := by
    unfold first
    rw [everyBind]
    exact everyMap _ next (fun v hv => (everyBind _ _ _).mpr hv)
  have after := (everyBind _ _ _).mp (transfer _ _ law q h)
  have both (d : Coins Pool) (a b c : Pool → Prop) (ha : Every a d) (hb : Every b d)
      (step : ∀ p, a p → b p → c p) : Every c d := by
    induction d with
    | result => exact step _ ha hb
    | draw _ _ ih => exact fun j => ih j (ha j) (hb j)
  refine both _ _ _ _ (takeTotal mem) after ?_
  rintro p ⟨z,e⟩ h
  rw [e] at h ⊢
  exact h

def Fixed (d : Coins α) := ∃ x, d = .result x

attribute [local irreducible] policy prior blind sampleBytes

theorem fixedPlay (seed : Bytes) (w : Naming) (p : Program α) (h : History) (pos : ℕ)
    (keys : Finset Cell) (is : List Cell) (ready : Ready seed w p h pos keys)
    (sub : ∀ i ∈ keys, i ∈ is) :
    Every (fun pool => Fixed (play (policy seed w) p h pos pool)) (fill is) := by
  induction p generalizing h pos keys is with
  | done x =>
    exact everyMap _ (gathered _ (fun _ => ∅)) (fun _ _ => ⟨(x,h),rfl⟩)
  | bits b k ih =>
    rw [Ready] at ready
    simp only [play,Fixed]
    refine consume (sub _ ready.1) (fun v rest => play (policy seed w) (k v) h (pos+1) rest) ?_
    intro i
    apply ih i _ _ _ _ (ready.2 i)
    intro j hj
    obtain ⟨ne,mem⟩ := mem_erase.mp hj
    exact (List.mem_erase_of_ne ne).mpr (sub j mem)
  | ask c k ih =>
    rw [Ready] at ready
    obtain ⟨fresh,step⟩ := ready
    unfold reply at step
    cases e : prior blind h c with
    | some y =>
      rw [e] at step
      simp only [play,e]
      exact ih y _ _ _ _ step (fun j hj => sub _ (mem_erase.mp hj).2)
    | none =>
      rw [e] at step
      simp only [play,e,Fixed]
      let f := fun v => twist (policy seed w) h c v
      refine consume (sub _ (fresh e))
        (fun v rest => play (policy seed w) (k (f v)) ((c,f v)::h) pos rest) ?_
      have law (g) : expect (sampleBytes c.alg.width) g =
          expect ((sampleBytes c.alg.width).bind (fun v => .result (f v))) g := by
        rw [expect_bind]
        exact (twistLaw _ _ _ g).symm
      have transformed := (everyBind _ _ _).mp (transfer _ _ law _ step)
      refine everyMap (sampleBytes c.alg.width) transformed (fun v hv => ?_)
      apply ih (f v) _ _ _ _ hv
      intro j hj
      obtain ⟨ne,mem⟩ := mem_erase.mp hj
      exact (List.mem_erase_of_ne ne).mpr (sub j mem)

end
end Zpq.Game.Selection.Reserve
end
