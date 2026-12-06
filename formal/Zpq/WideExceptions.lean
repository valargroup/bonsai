module

public import Zpq.WideReply
public import Zpq.Simulation

@[expose] public section
namespace Zpq.Game.Selection
open Finset PrivateProbe ByteTrace
noncomputable section
open scoped Classical

namespace Wide
variable {n b : ℕ}

abbrev Table (n : ℕ) := Fin n → Wide

/-- After fixing other coins, the only observations of the inner table are
releases. Guesses do not branch on a hidden match, even if the row has
already been used internally. Unused slots can be left padded. -/
inductive Schedule (n : ℕ) : ℕ → Type where
  | stop {b : ℕ} : Schedule n b
  | release {b : ℕ} (i : Fin n) (k : Wide → Schedule n b) : Schedule n b
  | guess {b : ℕ} (v : Wide) (k : Schedule n b) : Schedule n (b+1)

/-- A public guess before the first release of coordinate i. -/
def Guessed {b : ℕ} (i : Fin n) (x : Table n) : Schedule n b → Prop
  | .stop => False
  | .release j k => j ≠ i ∧ Guessed i x (k (x j))
  | .guess v k => x i = v ∨ Guessed i x k

/-- Compile the numbered guess to a single adaptive probe. Stop watching
the coordinate as soon as it is made public. -/
def watch {b : ℕ} (i : Fin n) {seen : Finset (Fin n)} (hidden : i ∉ seen) (pos : ℕ) :
    Schedule n b → Probe (Fin n) Wide seen
  | .stop => .skip
  | .release j k =>
    if h : j = i then .skip else
      .release j fun v => watch i (by simp [Ne.symm h,hidden]) pos (k v)
  | .guess v k =>
    match pos with
    | 0 => .test i v hidden
    | p+1 => watch i hidden p k

theorem watched (i : Fin n) (x : Table n) (s : Schedule n b) {seen : Finset (Fin n)}
    (hidden : i ∉ seen) (h : Guessed i x s) :
    ∃ j : Fin b, PrivateProbe.hit (watch i hidden j s) x = 1 := by
  induction s generalizing seen with
  | stop => contradiction
  | release j k ih =>
    obtain ⟨ne,h⟩ := h
    obtain ⟨p,hp⟩ := ih (x j) (seen := insert j seen) (by simp [Ne.symm ne,hidden]) h
    exact ⟨p,by rw [watch,dite_eq_right ne]; exact hp⟩
  | guess v k ih =>
    rcases h with eq | old
    · exact ⟨0,by simp [watch,PrivateProbe.hit,Probe.read,eq]⟩
    · obtain ⟨p,hp⟩ := ih hidden old
      exact ⟨p.succ,by simpa only [Fin.val_succ,watch] using hp⟩

abbrev Pair (n : ℕ) := Σ i : Fin n, Fin i.val

def comparePair (p : Pair n) : Probe (Fin n) Wide ∅ :=
  .release p.1 fun v => .test ⟨p.2.val,by omega⟩ v (by simp [Fin.ext_iff]; omega)

theorem pairCount : Fintype.card (Pair n) = pairs n := by
  simp only [Pair,Fintype.card_sigma,Fintype.card_fin]
  exact (Fin.sum_univ_eq_sum_range id n).trans (sum_range_id n)

theorem compared {x : Table n} (h : ¬ Function.Injective x) :
    ∃ p : Pair n, PrivateProbe.hit (comparePair p) x = 1 := by
  have one (i j : Fin n) (lt : i < j) (eq : x i = x j) :
      ∃ p : Pair n, PrivateProbe.hit (comparePair p) x = 1 :=
    ⟨⟨j,⟨i.val,lt⟩⟩, by simp [comparePair,PrivateProbe.hit,Probe.read,eq]⟩
  unfold Function.Injective at h
  push Not at h
  obtain ⟨i,j,eq,ne⟩ := h
  exact (lt_or_gt_of_ne ne).elim (fun lt => one i j lt eq) (fun lt => one j i lt eq.symm)

abbrev Index (n b : ℕ) := Pair n ⊕ (Fin n × Fin b)

def test (s : Schedule n b) : Index n b → Probe (Fin n) Wide ∅
  | .inl p => comparePair p
  | .inr (i,j) => watch i (by simp) j s

def Bad (s : Schedule n b) (x : Table n) : Prop :=
  ¬ Function.Injective x ∨ ∃ i, Guessed i x s

theorem covered {s : Schedule n b} {x : Table n} (h : Bad s x) :
    ∃ j, PrivateProbe.hit (test s j) x = 1 := by
  rcases h with coll | ⟨i,guess⟩
  · obtain ⟨p,hp⟩ := compared coll
    exact ⟨.inl p,hp⟩
  · obtain ⟨p,hp⟩ := watched i x s (seen := ∅) (by simp) guess
    exact ⟨.inr (i,p),hp⟩

set_option exponentiation.threshold 512 in
theorem bound (s : Schedule n b) :
    (∑ x : Table n, if Bad s x then (1:ℚ) else 0) / Fintype.card (Table n) ≤
      (pairs n + n*b : ℕ) / (2:ℚ)^512 := by
  have point (x : Table n) :
      (if Bad s x then (1:ℚ) else 0) ≤ ∑ j, PrivateProbe.hit (test s j) x := by
    have nn (j) (_ : j ∈ univ) : 0 ≤ PrivateProbe.hit (test s j) x := by
      unfold PrivateProbe.hit
      split <;> (try split) <;> norm_num
    split
    · next h =>
      obtain ⟨j,hj⟩ := covered h
      exact hj.ge.trans (single_le_sum nn (mem_univ j))
    · exact sum_nonneg nn
  have card : Fintype.card Wide = 2^512 := by
    rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin]
    rfl
  refine (div_le_div_of_nonneg_right (sum_le_sum fun x _ => point x) (by positivity)).trans ?_
  rw [sum_comm,sum_div]
  refine (sum_le_sum fun j _ => hiddenGuess (test s j)).trans_eq ?_
  rw [sum_const,card_univ,nsmul_eq_mul,Fintype.card_sum,Fintype.card_prod,
    pairCount,Fintype.card_fin,Fintype.card_fin,card,Nat.cast_pow,Nat.cast_ofNat,mul_one_div]

end Wide
end
end Zpq.Game.Selection
end
