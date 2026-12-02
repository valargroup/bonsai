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
  simp only [hit, probability]
  have split (x : Fin (2^bits)) :
      probability (if x = target then yes else no) =
        (if x = target then probability yes - probability no else 0) + probability no := by
    split <;> simp_all
  simp_rw [split]
  rw [Finset.sum_add_distrib]
  simp
  field_simp
  ring

/-- Run the continuation if one of n independent nine-bit leaf draws matches. -/
def leaf (target : Fin 512) (cont : Coins Bool) : Nat → Coins Bool
  | 0 => .result false
  | n+1 => hit 9 target cont (leaf target cont n)

private theorem leaf_probability (target : Fin 512) (cont : Coins Bool) (n : Nat) :
    probability (leaf target cont n) = (1-(511/512:ℚ)^n)*probability cont := by
  induction n with
  | zero => simp [leaf, probability]
  | succ n ih => rw [leaf, hit_probability, ih, pow_succ]; ring

/-- Independently check every target tree at the same set of n key hits. -/
def forest (n : Nat) : List (Fin 512) → Coins Bool
  | [] => .result true
  | x::xs => leaf x (forest n xs) n

private theorem forest_probability (n : Nat) (targets : List (Fin 512)) :
    probability (forest n targets) = (1-(511/512:ℚ)^n)^targets.length := by
  induction targets with
  | nil => simp [forest, probability]
  | cons x xs ih => rw [forest, leaf_probability, ih, List.length_cons, pow_succ']

/-- Draw s independent key indices; at the end sample the leaf coordinates of
the signatures that hit the candidate's key. Unused draws can be omitted. -/
def disclosures (key : Fin (2^29)) (targets : List (Fin 512)) :
    Nat → Nat → Coins Bool
  | 0, hits => forest hits targets
  | s+1, hits => hit 29 key (disclosures key targets s (hits+1)) (disclosures key targets s hits)

private theorem disclosure_probability (key : Fin (2^29)) (targets : List (Fin 512)) (s n : Nat) :
    probability (disclosures key targets s n) =
      Coverage.avg s (fun count => (1-(511/512:ℚ)^count)^targets.length) n := by
  induction s generalizing n with
  | zero => exact forest_probability _ _
  | succ s ih =>
    rw [disclosures, hit_probability, ih, ih, Coverage.avg]
    unfold Coverage.p
    ring

/-- Exact probability from individual uniform key, leaf and grinding draws for every
fixed candidate key and leaf vector. This is the independent-view experiment. -/
theorem probability_eq_freshCoverage (key : Fin (2^29)) (targets : Fin 16 → Fin 512) (s : Nat) :
    probability (hit 8 0 (disclosures key (List.ofFn targets) s 0) (.result false)) =
      Coverage.freshCoverage s := by
  rw [hit_probability, disclosure_probability, Coverage.freshCoverage, Coverage.avg_scale]
  norm_num [probability, div_eq_inv_mul]

end Zpq.IndependentViews
end
