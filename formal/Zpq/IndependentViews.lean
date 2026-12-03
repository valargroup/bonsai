module

public import Zpq.Game
public import Zpq.Coverage
public import Mathlib.Tactic

@[expose] public section
namespace Zpq.IndependentViews
open Game

/-- Split a uniform draw on whether it equals a fixed target. -/
def hit (bits : Nat) (target : Fin (2^bits)) (yes no : Coins Bool) : Coins Bool :=
  .draw bits fun x => if x = target then yes else no

private theorem hit_probability (bits : Nat) (target : Fin (2^bits)) (yes no : Coins Bool) :
    probability (hit bits target yes no) =
      probability yes / 2^bits + (1 - 1/(2:ℚ)^bits)*probability no := by
  simp only [hit, probability_draw]
  have split (x : Fin (2^bits)) :
      probability (if x = target then yes else no) =
        (if x = target then probability yes - probability no else 0) + probability no := by
    split <;> simp_all
  simp_rw [split]
  rw [Finset.sum_add_distrib]
  simp
  field_simp
  ring

/-- Run the continuation if one of n independent ten-bit leaf draws matches. -/
def leaf (target : Fin 1024) (cont : Coins Bool) : Nat → Coins Bool
  | 0 => .result false
  | n+1 => hit 10 target cont (leaf target cont n)

private theorem leaf_probability (target : Fin 1024) (cont : Coins Bool) (n : Nat) :
    probability (leaf target cont n) = (1-(1023/1024:ℚ)^n)*probability cont := by
  induction n with
  | zero => simp [leaf]
  | succ n ih => rw [leaf, hit_probability, ih, pow_succ]; ring

/-- Independently check every target tree at the same set of n key hits. -/
def forest (n : Nat) : List (Fin 1024) → Coins Bool
  | [] => .result true
  | x::xs => leaf x (forest n xs) n

private theorem forest_probability (n : Nat) (targets : List (Fin 1024)) :
    probability (forest n targets) = (1-(1023/1024:ℚ)^n)^targets.length := by
  induction targets with
  | nil => simp [forest]
  | cons x xs ih => rw [forest, leaf_probability, ih, List.length_cons, pow_succ']

/-- Draw s independent key indices; at the end sample the leaf coordinates of
the signatures that hit the candidate's key. Unused draws can be omitted. -/
def disclosures {bits : Nat} (key : Fin (2^bits)) (targets : List (Fin 1024)) :
    Nat → Nat → Coins Bool
  | 0, hits => forest hits targets
  | s+1, hits => hit bits key (disclosures key targets s (hits+1)) (disclosures key targets s hits)

private theorem disclosure_probability {bits : Nat} (key : Fin (2^bits)) (targets : List (Fin 1024)) (s n : Nat) :
    probability (disclosures key targets s n) =
      Coverage.avg bits s (fun count => (1-(1023/1024:ℚ)^count)^targets.length) n := by
  induction s generalizing n with
  | zero => exact forest_probability _ _
  | succ s ih =>
    rw [disclosures, hit_probability, ih, ih, Coverage.avg]
    unfold Coverage.p
    ring

/-- Conditioned on a live candidate position, each disclosure draws a live key
and eighteen independent ten-bit leaf coordinates. -/
theorem probability_eq_freshCoverage {bits : Nat} (key : Fin (2^bits))
    (targets : Fin 18 → Fin 1024) (s : Nat) :
    probability (disclosures key (List.ofFn targets) s 0) = Coverage.freshCoverage bits s := by
  simp [disclosure_probability, Coverage.freshCoverage]

/-- A uniform regular candidate must also select zero in the nine omitted bits. -/
theorem regular_probability (key : Fin (2^23)) (targets : Fin 18 → Fin 1024) (s : Nat) :
    probability (hit 9 0 (disclosures key (List.ofFn targets) s 0) (.result false)) =
      Coverage.freshCoverage 23 s / 512 := by
  rw [hit_probability, probability_eq_freshCoverage]
  norm_num

end Zpq.IndependentViews
end
