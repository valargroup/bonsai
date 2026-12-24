import BonsaiProof.Compression.HiddenStep

/-!
# Events after a draw of secrets, and the union bound over recorded queries

A hop in carried form is `Pr_real[P] ≤ Pr_ideal[P ∨ bad]`, with the union on the right kept as
one event (`prEvent_real_le_carried` of `BonsaiProof/Compression/HiddenInput.lean`): the bad
event is an event of the output of the ideal game and of secrets that the ideal game does not
use. This file has the lemmas that draw these secrets independently of the ideal game, and the
union bound over the recorded queries of a game for a bad event that is a hit of a recorded
query by the secrets.

- `prEvent_bind_le_add_of_support`, `prEvent_bind_le_const_add_of_support`: a pointwise split of
  an event survives a draw.
- `prEvent_draw_le`, `prEvent_bind_le_draw`: the secrets that a real game draws in its course
  are drawn before the ideal game, which does not use them.
- `prEvent_hit_le`: **the union bound in the last game.** A bad event that is a hit of a recorded
  query by the secrets has at most the probability `ε` times the expected number of recorded
  queries of the shape of a hit.
-/

open OracleSpec OracleComp ENNReal

namespace BonsaiProof.Compression

open BonsaiSpec BonsaiSpec.Scheme BonsaiSpec.Security BonsaiSpec.Security.Compression
  BonsaiProof.ROM

/-! ## Events after a draw -/

/-- A pointwise split of an event into two survives a draw. -/
theorem prEvent_bind_le_add_of_support {α : Type} (mx : ProbComp α) (f g k : α → ProbComp Prop)
    (h : ∀ a ∈ support mx, prEvent (f a) ≤ prEvent (g a) + prEvent (k a)) :
    prEvent (mx >>= f) ≤ prEvent (mx >>= g) + prEvent (mx >>= k) := by
  rw [prEvent_bind_eq_tsum_prEvent, prEvent_bind_eq_tsum_prEvent, prEvent_bind_eq_tsum_prEvent,
    ← tsum_add]
  refine tsum_le_tsum fun a => ?_
  by_cases ha : a ∈ support mx
  · rw [← mul_add]
    exact mul_le_mul_right (h a ha) _
  · simp [prEvent_eq_zero_of_not_mem_support mx ha]

/-- A pointwise bound by a constant and an event survives a draw. -/
theorem prEvent_bind_le_const_add_of_support {α : Type} (mx : ProbComp α)
    (f g : α → ProbComp Prop) {C : ℝ≥0∞}
    (h : ∀ a ∈ support mx, prEvent (f a) ≤ C + prEvent (g a)) :
    prEvent (mx >>= f) ≤ C + prEvent (mx >>= g) := by
  have hC := tsum_prEvent_mul_of_const_on_support mx (f := fun _ => C) (fun _ _ => rfl)
  rw [prEvent_bind_eq_tsum_prEvent, prEvent_bind_eq_tsum_prEvent, ← hC, ← tsum_add]
  refine tsum_le_tsum fun a => ?_
  by_cases ha : a ∈ support mx
  · rw [← mul_add]
    exact mul_le_mul_right (h a ha) _
  · simp [prEvent_eq_zero_of_not_mem_support mx ha]

/-- **The secrets of a real game, drawn before the ideal game.** A bound for every value of the
secrets, between the real game with these secrets and the ideal game, which does not use them,
holds for the real game that draws its secrets and the ideal game after an independent draw. -/
theorem prEvent_draw_le {β γ Ω : Type} (ν : ProbComp Ω) (f : Ω → ProbComp β) (g : ProbComp γ)
    (p : β → Prop) (r : Ω → γ → Prop)
    (h : ∀ t, Pr{let y ← f t}[p y] ≤ Pr{let y ← g}[r t y]) :
    Pr{let y ← ν >>= f}[p y] ≤ Pr{let t ← ν; let y ← g}[r t y] := by
  rw [map_bind]
  exact prEvent_bind_mono_of_support ν _ _ fun t _ => h t

/-- **A common first stage before a hop in carried form**: the secrets are drawn before the
first stage of the ideal game. -/
theorem prEvent_bind_le_draw {α β γ Ω : Type} (ν : ProbComp Ω) (mx : ProbComp α)
    (F : α → ProbComp β) (G : α → ProbComp γ) (p : β → Prop) (r : Ω → γ → Prop)
    (h : ∀ a ∈ support mx, Pr{let y ← F a}[p y] ≤ Pr{let t ← ν; let y ← G a}[r t y]) :
    Pr{let y ← mx >>= F}[p y] ≤ Pr{let t ← ν; let y ← mx >>= G}[r t y] := by
  have e : Pr{let t ← ν; let y ← mx >>= G}[r t y] =
      prEvent (mx >>= fun a => ν >>= fun t => (fun y => r t y) <$> G a) := by
    simp only [map_bind]
    exact prEvent_bind_bind_swap ν mx _
  rw [e, map_bind]
  exact prEvent_bind_mono_of_support mx _ _ h

/-! ## The last game -/

/-- **The union bound in the last game.** The output `a` of a game holds a list `L a` of
recorded queries, and the bad event is that the secrets hit one of them. If the secrets, drawn
independently of the game, hit a fixed query with probability at most `ε`, and only queries of
a shape can be hit, the bad event has at most the probability `ε` times the expected number of
recorded queries of the shape. -/
theorem prEvent_hit_le {α β Ω : Type} (ν : ProbComp Ω) (X : ProbComp α) (L : α → List β)
    (hit : Ω → β → Prop) (shape : β → Bool) {ε : ℝ≥0∞}
    (hε : ∀ x, Pr{let t ← ν}[hit t x] ≤ ε) (hshape : ∀ t x, hit t x → shape x = true) :
    Pr{let t ← ν; let a ← X}[∃ x ∈ L a, hit t x] ≤
      ε * ∑' a, Pr{let u ← X}[u = a] * ((L a).countP shape : ℕ) := by
  rw [prEvent_bind_map_swap ν X fun t a => ∃ x ∈ L a, hit t x, prEvent_bind_eq_tsum_prEvent,
    ← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun a => ?_
  rw [mul_left_comm]
  refine mul_le_mul_right ?_ _
  have h := prEvent_exists_mem_list_le ν ((L a).filter fun x => shape x)
    (fun x t => hit t x) (ε := ε) fun x _ => hε x
  rw [← List.countP_eq_length_filter, mul_comm] at h
  refine (prEvent_mono _ _ _ fun t ht => ?_).trans h
  obtain ⟨x, hx, hh⟩ := ht
  exact ⟨x, List.mem_filter.mpr ⟨hx, hshape t x hh⟩, hh⟩

end BonsaiProof.Compression
