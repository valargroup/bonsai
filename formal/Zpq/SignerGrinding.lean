module

public import Zpq.DigestLaw
public import Zpq.Grinding

@[expose] public section
namespace Zpq.Game

variable (mode : Mode)

/-- Conditional mass of a FORS-view event on a fresh passing digest. -/

noncomputable def passingMass (event : List Nat → Nat → Bool) : ℚ :=
  liveMean mode fun leaves key => if event leaves key then 1 else 0

def rate : ℚ := 1 / gateCount mode

private theorem liveMean_const (v : ℚ) : liveMean mode (fun _ _ => v) = v := by
  cases mode <;> simp only [liveMean, mean_const _ (by decide : 0 < 2^23),
    mean_const _ (by decide : 0 < 2^32), mean_const _ (by decide : 0 < 2^180)]

private theorem fresh_step (event : List Nat → Nat → Bool) (c : ℚ) :
    expect (sampleBytes 64) (fun bs =>
      let v := parseDigest bs
      if positionScore mode v.index = 0 then (if event v.leaves v.index then 1 else 0) else c) =
      rate mode * passingMass mode event + (1-rate mode)*c := by
  have split (bs : Bytes) :
      (if positionScore mode (parseDigest bs).index = 0 then (if event (parseDigest bs).leaves (parseDigest bs).index then (1:ℚ) else 0) else c) =
      (if positionScore mode (parseDigest bs).index = 0 then (if event (parseDigest bs).leaves (parseDigest bs).index then 1 else 0) else 0) +
      ((if positionScore mode (parseDigest bs).index = 0 then -c else 0) + c) := by
    split <;> simp_all
  simp_rw [split]
  rw [expect_add, expect_add, expect_const,
    fresh_passing mode (fun leaves key => if event leaves key then 1 else 0),
    fresh_passing mode (fun _ _ => -c), liveMean_const]
  unfold rate passingMass
  ring

abbrev Prepare := Nat → Experiment (Bytes × Bytes)

/-- Follow the real first-passing search until it stops. Report whether it
encounters a previously sampled outer BLAKE2b-512 input, including a query made
during keyed BLAKE2b or the inner digest evaluation of the current trial. -/
def searchReplay (mode : Mode) (prepare : Prepare) : Nat → Nat → Experiment Bool
  | 0, _ => pure false
  | fuel+1, start => fun st => ((prepare start).run st).bind fun ((_,input), after) =>
    if ((after.entries .blake2b).lookup input).isSome then .result (true, after)
    else ((query .blake2b input).run after).bind fun (out, next) =>
      if positionScore mode (parseDigest out).index = 0 then .result (false, next)
      else (searchReplay mode prepare fuel (start+1)).run next

def selected (event : List Nat → Nat → Bool) (result : Option (Bytes × View) × Tables) : ℚ :=
  match result.1 with
  | some (_, v) => if event v.leaves v.index then 1 else 0
  | none => 0

private theorem search_succ (prepare : Prepare) (st : Tables) (n i : Nat)
    (reward : Option (Bytes × View) × Tables → ℚ) :
    expect ((randomizerSearch mode oracles prepare (n+1) i).run st) reward =
      expect ((prepare i).run st) (fun p =>
        expect ((query .blake2b p.1.2).run p.2) (fun ans =>
          let v := parseDigest ans.1
          if positionScore mode v.index = 0 then reward (some (p.1.1, v), ans.2)
          else expect ((randomizerSearch mode oracles prepare n (i+1)).run ans.2) reward)) := by
  simp only [randomizerSearch, firstAccepted, StateT.run, bind, StateT.bind, Bind.bind, expect_bind]
  congr 1
  funext ⟨⟨r, input⟩, st⟩
  congr 1
  funext ⟨bytes, after⟩
  simp only [pure, StateT.pure, Pure.pure, expect, beq_iff_eq]
  split <;> rfl

private theorem replay_succ (prepare : Prepare) (st : Tables) (n i : Nat) :
    expect ((searchReplay mode prepare (n+1) i).run st) won =
      expect ((prepare i).run st) (fun p =>
        if ((p.2.entries .blake2b).lookup p.1.2).isSome then 1 else
        expect ((query .blake2b p.1.2).run p.2) (fun ans =>
          if positionScore mode (parseDigest ans.1).index = 0 then 0 else
          expect ((searchReplay mode prepare n (i+1)).run ans.2) won)) := by
  rw [StateT.run, searchReplay, expect_bind]
  congr 1
  funext ⟨⟨r, input⟩, st⟩
  dsimp only
  split
  · rfl
  · rw [expect_bind]
    congr 1
    funext ⟨bytes, after⟩
    dsimp only
    split <;> rfl

private theorem selected_le_one (event : List Nat → Nat → Bool) (x : Option (Bytes × View) × Tables) :
    selected event x ≤ 1 := by
  obtain ⟨_ | ⟨r,v⟩, st⟩ := x <;> simp [selected]
  split <;> norm_num

private theorem value_le_one (c : Coins (Option (Bytes × View) × Tables)) (event : List Nat → Nat → Bool) :
    expect c (selected event) ≤ 1 := by
  rw [← expect_const c 1]
  exact expect_mono _ (selected_le_one event)

private theorem mass_nonneg (event : List Nat → Nat → Bool) (n : Nat) :
    0 ≤ iidFirstMass (rate mode) (passingMass mode event) n := by
  have hm : 0 ≤ passingMass mode event := by
    cases mode <;> unfold passingMass liveMean mean <;>
      apply div_nonneg _ (by positivity) <;>
      apply Finset.sum_nonneg <;> intro i _ <;>
      apply div_nonneg _ (by positivity) <;>
      apply Finset.sum_nonneg <;> intro j _ <;>
      dsimp only <;> split <;> norm_num
  have positive : 0 ≤ rate mode := by cases mode <;> norm_num [rate, gateCount]
  have miss : 0 ≤ 1-rate mode := by cases mode <;> norm_num [rate, gateCount]
  induction n with
  | zero => rfl
  | succ n ih => rw [iidFirstMass]; positivity

/-- The actual first-passing search, with an arbitrary initial oracle history.
The explicit error is the probability of seeing any cached outer input before
the search stops. The bound is uniform in how keyed BLAKE2b and the inner digest prepare
each trial, and exhaustion contributes zero mass. -/
theorem search_event_bound (prepare : Prepare) (event : List Nat → Nat → Bool)
    (fuel start : Nat) (st : Tables) :
    expect ((randomizerSearch mode oracles prepare fuel start).run st) (selected event) ≤
      iidFirstMass (rate mode) (passingMass mode event) fuel + expect ((searchReplay mode prepare fuel start).run st) won := by
  induction fuel generalizing start st with
  | zero => change (0:ℚ) ≤ 0 + 0; norm_num
  | succ n ih =>
    rw [search_succ, replay_succ, ← expect_const ((prepare start).run st) (iidFirstMass (rate mode) _ (n+1)),
      ← expect_add]
    apply expect_mono
    rintro ⟨⟨r, input⟩, after⟩
    dsimp only
    cases h : (after.entries .blake2b).lookup input with
    | some bytes =>
      simp only [Option.isSome_some, ↓reduceIte]
      apply le_trans (b := 1) _ (le_add_of_nonneg_left (mass_nonneg mode event (n+1)))
      rw [← expect_const ((query .blake2b input).run after) 1]
      apply expect_mono
      rintro ⟨out, next⟩
      split <;> first | exact selected_le_one .. | exact value_le_one ..
    | none =>
      simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
      simp only [StateT.run, query, h, expect_bind, expect]
      let c := iidFirstMass (rate mode) (passingMass mode event) n
      let future := fun out => if positionScore mode (parseDigest out).index = 0 then (0:ℚ) else
        expect ((searchReplay mode prepare n (start+1)).run (after.insert .blake2b input out)) won
      let current := fun out =>
        let v := parseDigest out
        if positionScore mode v.index = 0 then (if event v.leaves v.index then (1:ℚ) else 0) else c
      have cost : expect (sampleBytes 64) current = iidFirstMass (rate mode) (passingMass mode event) (n+1) :=
        fresh_step mode event c
      rw [← cost]
      change _ ≤ expect (sampleBytes 64) current + expect (sampleBytes 64) future
      rw [← expect_add]
      apply expect_mono
      intro out
      dsimp only [current, future]
      split
      · simp [selected]
      · exact ih (start+1) (after.insert .blake2b input out)

/-- A fresh signing request from any table, including prior adversary queries.
The inputs and counter budget here are those of the executable signer. -/
theorem first_randomizer_bound (secret pk msg : Bytes) (st : Tables) (event : List Nat → Nat → Bool) :
    expect ((findRandomizer mode oracles secret pk msg).run st) (selected event) ≤
      (1 - (1-rate mode)^(2^32:Nat)) * passingMass mode event +
      expect ((searchReplay mode (randomizerInput oracles secret pk msg) (2^32) 0).run st) won := by
  rw [← iidFirstMass_exact]
  exact search_event_bound ..

end Zpq.Game
end
