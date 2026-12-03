module

public import Zpq.OracleBounds

@[expose] public section
namespace Zpq.Game

private theorem branch_union (c : Coins α) (a b d : α → Coins (Bool × Tables))
    (h : ∀ x, expect (a x) won ≤ expect (b x) won + expect (d x) won) :
    expect (c.bind a) won ≤ expect (c.bind b) won + expect (c.bind d) won := by
  simp only [expect_bind, ← expect_add]
  exact expect_mono _ h

private theorem won_le_one (c : Coins (Bool × Tables)) : expect c won ≤ 1 := by
  rw [← expect_const c 1]
  apply expect_mono
  rintro ⟨b, _⟩
  cases b <;> norm_num [won]

/-- Run the usual forgery game but award no win if the specified event occurs. -/
def abortOn (mode : Mode) (event : HashEvent) (secret prf pk : Bytes) (log : Transcript) (a : Strategy s q) :=
  playWith mode false event (checkForgery pk) secret prf pk log a

private def detect (mode : Mode) (event : HashEvent) (secret prf pk : Bytes) (log : Transcript) (a : Strategy s q) :=
  playWith mode true event (fun _ _ _ => pure false) secret prf pk log a

attribute [local irreducible] Zpq.sign

private theorem erase_event (mode : Mode) (event : HashEvent) (secret prf pk : Bytes) (a : Strategy s q)
    (log : Transcript) (st : Tables) :
    expect ((play mode secret prf pk log a).run st) won ≤
      expect ((abortOn mode event secret prf pk log a).run st) won +
      expect ((detect mode event secret prf pk log a).run st) won := by
  induction a generalizing log st with
  | finish =>
    change _ ≤ _ + 0
    exact le_add_of_nonneg_right (le_refl 0)
  | coins bits next ih =>
    change (∑ x, expect ((play mode secret prf pk log (next x)).run st) won) / (2:ℚ)^bits ≤
      (∑ x, expect ((abortOn mode event secret prf pk log (next x)).run st) won) / (2:ℚ)^bits +
      (∑ x, expect ((detect mode event secret prf pk log (next x)).run st) won) / (2:ℚ)^bits
    rw [← add_div, ← Finset.sum_add_distrib]
    exact div_le_div_of_nonneg_right (Finset.sum_le_sum (fun x _ => ih x log st)) (by positivity)
  | request msg next ih =>
    simp only [play, abortOn, detect, playWith.eq_4, StateT.run, bind, StateT.bind, Bind.bind]
    apply branch_union ((sign mode oracles secret prf pk msg).run st)
    rintro ⟨ans, after⟩
    cases ans with
    | none => change (0:ℚ) ≤ 0+0; norm_num
    | some sig => exact ih sig ((msg,sig)::log) after
  | hash long input next ih =>
    simp only [play, abortOn, detect, playWith.eq_3, StateT.run, bind, StateT.bind, Bind.bind]
    apply branch_union ((query long input).run st)
    rintro ⟨out, after⟩
    by_cases alarm : event log st long input out = true
    · simp only [alarm, ↓reduceIte]
      exact (won_le_one _).trans_eq (by change (1:ℚ) = 0+1; norm_num)
    · simp only [alarm]
      exact ih out log after

private theorem withKeys_mean (mode : Mode) (body : Bytes → Bytes → Bytes → Experiment Bool) :
    probability (withKeys mode body) =
      expect (generate mode) (fun st => expect ((body st.secret st.prf st.pk).run st.tables) won) := by
  simp only [withKeys, probability, expect_bind, expect]
  rfl

attribute [local irreducible] generate expect playWith

/-- Removing fresh adversary replies that hit at most cap preselected targets
costs at most q * cap / 2^160 in the real adaptive game. This leaves the win
probability of the game with those events removed as an explicit proof obligation. -/
theorem removeFreshHits (mode : Mode) (targets : Bytes → Targets) (cap : Nat)
    (limit : ∀ pk log st long input, (targets pk log st long input).card ≤ cap)
    (sizes : ∀ pk log st long input, ∀ x ∈ targets pk log st long input, x.length = 20)
    (adversary : Bytes → Strategy s q) :
    probability (experiment mode adversary) ≤
      probability (withKeys mode (fun secret prf pk =>
        abortOn mode (freshHit (targets pk)) secret prf pk [] (adversary pk))) + q * (cap : ℚ) / 2^160 := by
  rw [experiment, withKeys_mean mode, withKeys_mean mode, ← expect_const (generate mode) (q * (cap:ℚ) / 2^160),
    ← expect_add]
  apply expect_mono
  intro st
  let a := adversary st.pk
  have charge := adaptivePrefixBound mode (targets st.pk) cap (limit st.pk) (sizes st.pk) st.secret st.prf st.pk a [] st.tables
  change expect ((detect mode (freshHit (targets st.pk)) st.secret st.prf st.pk [] a).run st.tables) won ≤ _ at charge
  have cut := erase_event mode (freshHit (targets st.pk)) st.secret st.prf st.pk a [] st.tables
  exact cut.trans (add_le_add (le_refl _) charge)

end Zpq.Game
end
