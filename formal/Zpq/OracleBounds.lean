module

public import Zpq.Game
public import Mathlib.Tactic

@[expose] public section
namespace Zpq.Game

open Finset

theorem expect_bind (c : Coins α) (k : α → Coins β) (reward : β → ℚ) :
    expect (c.bind k) reward = expect c (fun x => expect (k x) reward) := by
  induction c with
  | result => rfl
  | draw bits next ih => simp only [Coins.bind, expect, ih]

theorem expect_const (c : Coins α) (v : ℚ) : expect c (fun _ => v) = v := by
  induction c with
  | result => rfl
  | draw bits next ih => simp [expect, ih, mul_div_cancel_left₀]

theorem expect_mono (c : Coins α) {f g : α → ℚ} (h : ∀ x, f x ≤ g x) : expect c f ≤ expect c g := by
  induction c with
  | result x => exact h x
  | draw bits next ih =>
    exact div_le_div_of_nonneg_right (sum_le_sum (fun x _ => ih x)) (by positivity)

theorem expect_add (c : Coins α) (f g : α → ℚ) :
    expect c (fun x => f x + g x) = expect c f + expect c g := by
  induction c with
  | result => rfl
  | draw bits next ih => simp only [expect, ih, sum_add_distrib, add_div]

private theorem prefix_single (width : Nat) (target : Bytes) (enough : target.length ≤ width) :
    expect (sampleBytes width) (fun bs => if bs.take target.length = target then 1 else 0) =
      1 / (256:ℚ)^target.length := by
  induction width generalizing target with
  | zero =>
    have : target = [] := by simpa using enough
    subst target
    simp [sampleBytes, expect]
  | succ n ih =>
    cases target with
    | nil => simpa using expect_const (sampleBytes (n+1)) 1
    | cons byte tail =>
      have small : tail.length ≤ n := by simpa using enough
      let pick : Fin (2^8) := ⟨byte.toNat, byte.toNat_lt_size⟩
      have single (x : Fin (2^8)) :
          expect ((sampleBytes n).bind (fun rest => .result (UInt8.ofNat x.val :: rest)))
            (fun bs => if bs.take (byte::tail).length = byte::tail then 1 else 0) =
          if x = pick then 1/(256:ℚ)^tail.length else 0 := by
        rw [expect_bind]
        simp only [expect, List.length_cons, List.take_succ_cons, List.cons.injEq]
        by_cases hx : x = pick
        · subst x
          simpa [pick] using ih tail small
        · have diff : UInt8.ofNat x.val ≠ byte := by
            intro eq
            apply hx
            apply Fin.ext
            have := congrArg UInt8.toNat eq
            simpa [pick, UInt8.toNat_ofNat, Nat.mod_eq_of_lt x.isLt] using this
          simp only [diff, false_and, ↓reduceIte, hx, expect_const]
      rw [sampleBytes, expect]
      simp_rw [single]
      simp [pow_succ]
      ring

/-- The first twenty bytes of a fresh SHA output hit a preselected set with
probability at most its cardinality divided by 2^160, for either SHA output width. -/
theorem prefix_hit (width : Nat) (hw : 20 ≤ width) (targets : Finset Bytes)
    (sizes : ∀ x ∈ targets, x.length = 20) :
    expect (sampleBytes width) (fun bs => if bs.take 20 ∈ targets then 1 else 0) ≤
      targets.card / (2:ℚ)^160 := by
  induction targets using Finset.induction_on with
  | empty => simp [expect_const]
  | @insert x xs fresh ih =>
    have len := sizes x (mem_insert_self ..)
    have old := ih (fun y hy => sizes y (mem_insert_of_mem hy))
    have one := prefix_single width x (by omega)
    rw [len] at one
    have split (bs : Bytes) : (if bs.take 20 ∈ insert x xs then (1:ℚ) else 0) ≤
        (if bs.take 20 = x then 1 else 0) + (if bs.take 20 ∈ xs then 1 else 0) := by
      simp only [mem_insert]; split_ifs <;> simp_all
    refine (expect_mono _ split).trans ?_
    rw [expect_add, one, card_insert_of_notMem fresh, Nat.cast_add, Nat.cast_one]
    norm_num at old ⊢
    linarith

/-- The target set can depend on every previous signing response, all three hash
tables, the algorithm, and the query being made. It is fixed before the reply. -/
abbrev Targets := Transcript → Tables → Algorithm → Bytes → Finset Bytes

def freshHit (targets : Targets) : HashEvent := fun log state long input output =>
  ((state.entries long).lookup input).isNone && output.take 20 ∈ targets log state long input

def targetGame (mode : Mode) (targets : Targets) (secret prf pk : Bytes) (log : Transcript)
    (a : Strategy s q) : Experiment Bool :=
  playWith mode true (freshHit targets) (fun _ _ _ => pure false) secret prf pk log a

def won (r : Bool × Tables) : ℚ := if r.1 then 1 else 0

private theorem bind_le (c : Coins α) (k : α → Coins β) (reward : β → ℚ) (v : ℚ)
    (h : ∀ x, expect (k x) reward ≤ v) : expect (c.bind k) reward ≤ v := by
  rw [expect_bind, ← expect_const c v]
  exact expect_mono _ h

attribute [local irreducible] Zpq.sign

/-- In q adaptive adversary hash calls interleaved with signing requests, the
probability that a freshly answered call hits any of at most cap prior targets
is at most q * cap / 2^160. Repeated reads return the recorded output. -/
theorem adaptivePrefixBound (mode : Mode) (targets : Targets) (cap : Nat)
    (limit : ∀ log st long input, (targets log st long input).card ≤ cap)
    (sizes : ∀ log st long input, ∀ x ∈ targets log st long input, x.length = 20)
    (secret prf pk : Bytes) (a : Strategy s q) (log : Transcript) (state : Tables) :
    expect ((targetGame mode targets secret prf pk log a).run state)
      (fun r => if r.1 then 1 else 0) ≤ q * (cap:ℚ) / 2^160 := by
  change expect _ won ≤ _
  induction a generalizing log state with
  | finish => change (0:ℚ) ≤ _; positivity
  | coins bits next ih =>
    change (∑ x, expect ((targetGame mode targets secret prf pk log (next x)).run state) won) /
      (2:ℚ)^bits ≤ _
    apply (div_le_iff₀ (by positivity)).mpr
    exact (sum_le_sum (fun x _ => ih x log state)).trans_eq (by simp [mul_comm])
  | @request s q msg next ih =>
    simp only [targetGame, playWith.eq_4, StateT.run, bind, StateT.bind, Bind.bind]
    apply bind_le ((sign mode oracles secret prf pk msg).run state)
    rintro ⟨ans, st⟩
    cases ans with
    | none => change (0:ℚ) ≤ _; positivity
    | some sig => exact ih sig ((msg,sig)::log) st
  | @hash s q long input next ih =>
    simp only [targetGame, playWith.eq_3, StateT.run, bind, StateT.bind, Bind.bind]
    change expect (((query long input).run state).bind _) won ≤ _
    cases found : (state.entries long).lookup input with
    | some reply =>
      simp only [StateT.run, query, found, Coins.bind, freshHit, Option.isNone_some,
        Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      exact (ih reply log state).trans (by push_cast; gcongr; linarith)
    | none =>
      let w := long.width
      let T := targets log state long input
      let residual := (q:ℚ)*cap / 2^160
      rw [expect_bind]
      simp only [StateT.run, query, found, expect_bind, expect, freshHit, Option.isNone_none,
        Bool.true_and, decide_eq_true_eq]
      apply le_trans (b := expect (sampleBytes w) (fun out =>
        (if out.take 20 ∈ T then 1 else 0) + residual))
      · apply expect_mono
        intro out
        by_cases pass : out.take 20 ∈ targets log state long input
        · simp only [T, pass, ↓reduceIte]
          change (1:ℚ) ≤ 1 + residual
          apply le_add_of_nonneg_right
          unfold residual
          positivity
        · simp only [T, pass, ↓reduceIte, zero_add]
          exact ih out log (state.insert long input out)
      rw [expect_add, expect_const]
      have h := prefix_hit w (by cases long <;> decide) T (sizes log state long input)
      have hc : (T.card : ℚ) ≤ cap := by exact_mod_cast limit log state long input
      unfold residual
      push_cast
      linarith

end Zpq.Game
end
