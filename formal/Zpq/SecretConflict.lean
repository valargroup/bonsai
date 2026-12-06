module

public import Zpq.KeyLayout

@[expose] public section
namespace Zpq.Game.ByteTrace

/-- A shared physical input crossed the private/public boundary. Either
order is significant, since a raw query can precede the honest call. -/
def SecretPair (h : History) : Prop :=
  ∃ b b' o o' alg x, Occurs h b ⟨o,alg,x⟩ ∧ Occurs b b' ⟨o',alg,x⟩ ∧
    privateCall ⟨o,alg,x⟩ ≠ privateCall ⟨o',alg,x⟩

theorem secretWitness (h : History) (bad : conflict physical splitKeys h = true) :
    SecretPair h := by
  obtain ⟨b,⟨o,a,x⟩,b',⟨o',a',y⟩,oc,od,alg,ne⟩ := conflictWitness _ _ h bad
  change a = a' at alg
  subst a'
  by_cases eq : x = y
  · subst y
    exact ⟨b,b',o,o',a,x,oc,od,fun same => ne (by simp [physical,splitKeys,same])⟩
  · exact (ne (by unfold splitKeys physical; split_ifs <;> simp [ordinary,eq])).elim

open scoped Classical in
noncomputable def secretLoss (mode : Mode) (a : Bytes → Strategy s q) :=
  observe mode a splitKeys (fun z => decide (SecretPair z.2))

theorem replaceUntilGuess (mode : Mode) (a : Bytes → Strategy s q) :
    probability (experiment mode a) ≤ probability (game mode a splitKeys) +
      probability (secretLoss mode a) := by
  classical
  refine (replaceKeys mode a).trans (add_le_add (le_refl _) ?_)
  exact observe_mono mode a splitKeys _ _ fun z hz => decide_eq_true (secretWitness z.2 hz)

theorem twoHops (mode : Mode) (a : Bytes → Strategy s q) :
    probability (experiment mode a) ≤ probability (game mode a blind) +
      probability (hiddenLoss mode a) + probability (secretLoss mode a) :=
  (replaceUntilGuess mode a).trans (add_le_add (hideUntilGuess mode a) (le_refl _))

end Zpq.Game.ByteTrace
end
