module

public import Zpq.LookupWitness

@[expose] public section
namespace Zpq.Game.ByteTrace

def dummy (h : History) (o : Origin) (x : Bytes) : Bool :=
  match o with
  | .adversary pk log | .verifier pk log => !(disclosed h pk log x)
  | _ => false

private theorem notSecret {x : Bytes} (hx : protectedF x = true) : secretF x = false := by
  simp [protectedF,secretF,isF] at *
  rcases hx with ⟨_,h⟩ | ⟨_,h⟩ <;> simp [h]

private theorem shape (h : History) (o : Origin) (x : Bytes) (hx : protectedF x = true) :
    splitKeys h ⟨o,.blake2s,x⟩ = ordinary x ∧
    blind h ⟨o,.blake2s,x⟩ = (if dummy h o x then ordinary x else 6 :: x) := by
  cases o <;> simp [blind,splitKeys,privateCall,dummy,hx,notSecret hx] <;> split <;> simp_all

private theorem other (h : History) (o : Origin) (x y : Bytes)
    (hx : protectedF x = true) (hy : protectedF y ≠ true) :
    splitKeys h ⟨o,.blake2s,y⟩ ≠ ordinary x ∧ splitKeys h ⟨o,.blake2s,y⟩ ≠ 6 :: x := by
  have ne : y ≠ x := by rintro rfl; contradiction
  unfold splitKeys
  split <;> simp [ordinary,ne]

/-- This event names a real, exact public test. The other lookup may be
later in the trace, so no assumption that the signer queried first is needed. -/
def HiddenPair (h : History) : Prop :=
  ∃ b b' o o' x, Occurs h b ⟨o,.blake2s,x⟩ ∧ Occurs b b' ⟨o',.blake2s,x⟩ ∧
    protectedF x = true ∧ dummy b o x ≠ dummy b' o' x

theorem hiddenWitness (h : History) (bad : conflict splitKeys blind h = true) : HiddenPair h := by
  obtain ⟨b,⟨o,a,x⟩,b',⟨o',a',y⟩,oc,od,alg,ne⟩ := conflictWitness _ _ h bad
  change a = a' at alg
  subst a'
  cases a with
  | blake2b | keyed => exact (ne Iff.rfl).elim
  | blake2s =>
    by_cases hx : protectedF x = true
    · obtain ⟨sx,bx⟩ := shape b o x hx
      rw [sx,bx] at ne
      by_cases hy : protectedF y = true
      · obtain ⟨sy,by'⟩ := shape b' o' y hy
        rw [sy,by'] at ne
        by_cases eq : x = y
        · subst y
          exact ⟨b,b',o,o',x,oc,od,hx,fun same => ne (by rw [same]; simp)⟩
        · exact (ne (by split_ifs <;> simp [ordinary,eq])).elim
      · have hy' : blind b' ⟨o',.blake2s,y⟩ = splitKeys b' ⟨o',.blake2s,y⟩ := by simp [blind,hy]
        obtain ⟨s,t⟩ := other b' o' x y hx hy
        exact (ne (by rw [hy']; split <;> simp [Ne.symm s,Ne.symm t])).elim
    · have hx' : blind b ⟨o,.blake2s,x⟩ = splitKeys b ⟨o,.blake2s,x⟩ := by simp [blind,hx]
      rw [hx'] at ne
      by_cases hy : protectedF y = true
      · obtain ⟨sy,by'⟩ := shape b' o' y hy
        obtain ⟨s,t⟩ := other b o y x hy hx
        exact (ne (by rw [sy,by']; split <;> simp [s,t])).elim
      · exact (ne (by simp [blind,hy])).elim

open scoped Classical in
noncomputable def hiddenLoss (mode : Mode) (a : Bytes → Strategy s q) :=
  observe mode a blind (fun z => decide (HiddenPair z.2))

theorem observe_mono (mode : Mode) (a : Bytes → Strategy s q) (r : Route)
    (f g : Bool × History → Bool) (le : ∀ z, f z = true → g z = true) :
    probability (observe mode a r f) ≤ probability (observe mode a r g) := by
  unfold observe seeded probability
  simp only [expect_bind, expect]
  iterate 4 (apply expect_mono; intro x)
  split
  · next eq => simp [le _ eq]
  · split <;> norm_num

theorem hideUntilGuess (mode : Mode) (a : Bytes → Strategy s q) :
    probability (game mode a splitKeys) ≤ probability (game mode a blind) +
      probability (hiddenLoss mode a) := by
  classical
  refine (hideInputs mode a).trans (add_le_add (le_refl _) ?_)
  exact observe_mono mode a blind _ _ fun z hz => decide_eq_true (hiddenWitness z.2 hz)

end Zpq.Game.ByteTrace
end
