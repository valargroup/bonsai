module

public import Zpq.ExceptionCover

@[expose] public section
namespace Zpq.Game.Selection.Reserve
open ByteTrace Coupling
noncomputable section

attribute [local irreducible] outcome scope session sampleBytes traces blind bytePlan

theorem poolBound (mode : Mode) (a : Bytes → Strategy s q) (u l seed : Bytes)
    (hu : u.length = 20) (hl : l.length = 20) (hs : seed.length = 20) :
    let is := (scope seed (session mode a u l seed) [] 0).toList
    expect (fill is) (fun p => exceptionCost (outcome mode a identityNames ⟨u,l,seed,p⟩)) ≤
      (pairs (innerCount mode s q) + innerCount mode s q * q : ℕ) / (2:ℚ)^512 := by
  intro is
  refine (bytePlan mode a u l seed).bound is _ _ (everyMap _ (fillFull is) ?_)
  intro p full
  have valid : Widths ⟨u,l,seed,p⟩ := ⟨hu,hl,hs,full⟩
  refine ⟨?_,?_,fun bad => ?_⟩
  · unfold bytePlan
    exact visitBudget mode a valid
  · unfold exceptionCost
    split <;> norm_num
  · obtain ⟨k,mem,hit⟩ := covered (mode := mode) (a := a) valid bad
    exact ⟨k,Finset.mem_toList.mpr mem,hit⟩

theorem average20 {f : Bytes → ℚ} {bound : ℚ} (h : ∀ x, x.length = 20 → f x ≤ bound) :
    expect (sampleBytes 20) f ≤ bound := by
  refine le_trans ?_ (expect_const (sampleBytes 20) bound).le
  refine Plan.onSupport _ (everyMap _ (hasWidth 20) ?_)
  rintro _ ⟨v,rfl⟩
  exact h _ (bytes_length v)

/-- A verifier contributes one possible inner assignment. Only adversary
calls can make a hidden outer guess. The bound includes failed sessions. -/
theorem byteExceptions (mode : Mode) (a : Bytes → Strategy s q) :
    expect (traces mode a blind) exceptionCost ≤
      (pairs (innerCount mode s q) + innerCount mode s q * q : ℕ) / (2:ℚ)^512 := by
  rw [← outcomeLaw mode a identityNames]
  simp only [sample,seeded,expect_bind,expect]
  exact average20 fun u hu => average20 fun l hl => average20 fun seed hs =>
    poolBound mode a u l seed hu hl hs

theorem selectedReduction (mode : Mode) (a : Bytes → Strategy s q) :
    probability (game mode a blind) ≤ expect (traces mode a blind) residual +
      (q:ℚ) / 2^160 +
      (pairs (innerCount mode s q) + innerCount mode s q * q : ℕ) / (2:ℚ)^512 :=
  (byteReduction mode a).trans (add_le_add_right (byteExceptions mode a) _)

end
end Zpq.Game.Selection.Reserve
end
