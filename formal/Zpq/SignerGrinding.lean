module

public import Zpq.DigestLaw
public import Zpq.Grinding

@[expose] public section
namespace Zpq.Game

/-- Conditional mass of a FORS-view event on a fresh passing digest. -/
noncomputable def passingMass (event : List Nat → Nat → Bool) : ℚ :=
  mean (2^144) (fun forest => mean (2^29) (fun key => if event (leafCoordinates forest) key then 1 else 0))

private theorem mean_div (n : Nat) (f : Nat → ℚ) (d : ℚ) :
    mean n (fun i => f i/d) = mean n f / d := by
  simp only [mean, ← Finset.sum_div]
  ring

private theorem fresh_step (event : List Nat → Nat → Bool) (c : ℚ) :
    expect (sampleBytes 64) (fun bs =>
      let v := parseDigest bs
      if v.grind = 0 then (if event v.leaves v.index then 1 else 0) else c) =
      passingMass event / 256 + 255/256*c := by
  have split (bs : Bytes) :
      (if (parseDigest bs).grind = 0 then (if event (parseDigest bs).leaves (parseDigest bs).index then (1:ℚ) else 0) else c) =
      (if (parseDigest bs).grind = 0 then (if event (parseDigest bs).leaves (parseDigest bs).index then 1 else 0) else 0) +
      ((if (parseDigest bs).grind = 0 then -c else 0) + c) := by
    split <;> simp_all
  simp_rw [split]
  rw [expect_add, expect_add, expect_const,
    fresh_passing (fun leaves key => if event leaves key then 1 else 0),
    fresh_passing (fun _ _ => -c), mean_div]
  simp only [passingMass, mean_const _ (by decide : 0 < 2^29), mean_const _ (by decide : 0 < 2^144)]
  ring

abbrev Prepare := Nat → Experiment (Bytes × Bytes)

/-- Follow the real first-passing search until it stops. Report whether it
encounters a previously sampled outer SHA-512 input, including a query made
during HMAC or the inner digest evaluation of the current trial. -/
def searchReplay (prepare : Prepare) : Nat → Nat → Experiment Bool
  | 0, _ => pure false
  | fuel+1, start => fun st => ((prepare start).run st).bind fun ((_,input), after) =>
    if ((after.entries true).lookup input).isSome then .result (true, after)
    else ((query true input).run after).bind fun (out, next) =>
      if (parseDigest out).grind = 0 then .result (false, next)
      else (searchReplay prepare fuel (start+1)).run next

def selected (event : List Nat → Nat → Bool) (result : Option (Bytes × View) × Tables) : ℚ :=
  match result.1 with
  | some (_, v) => if event v.leaves v.index then 1 else 0
  | none => 0

private theorem search_succ (prepare : Prepare) (st : Tables) (n i : Nat)
    (reward : Option (Bytes × View) × Tables → ℚ) :
    expect ((randomizerSearch oracles prepare (n+1) i).run st) reward =
      expect ((prepare i).run st) (fun p =>
        expect ((query true p.1.2).run p.2) (fun ans =>
          let v := parseDigest ans.1
          if v.grind = 0 then reward (some (p.1.1, v), ans.2)
          else expect ((randomizerSearch oracles prepare n (i+1)).run ans.2) reward)) := by
  simp only [randomizerSearch, firstAccepted, StateT.run, bind, StateT.bind, Bind.bind, expect_bind]
  congr 1
  funext ⟨⟨r, input⟩, st⟩
  congr 1
  funext ⟨bytes, after⟩
  simp only [pure, StateT.pure, Pure.pure, expect, beq_iff_eq]
  split <;> rfl

private theorem replay_succ (prepare : Prepare) (st : Tables) (n i : Nat) :
    expect ((searchReplay prepare (n+1) i).run st) won =
      expect ((prepare i).run st) (fun p =>
        if ((p.2.entries true).lookup p.1.2).isSome then 1 else
        expect ((query true p.1.2).run p.2) (fun ans =>
          if (parseDigest ans.1).grind = 0 then 0 else
          expect ((searchReplay prepare n (i+1)).run ans.2) won)) := by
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
    0 ≤ iidFirstMass (passingMass event) n := by
  have hm : 0 ≤ passingMass event := by
    unfold passingMass mean
    apply div_nonneg _ (by positivity)
    apply Finset.sum_nonneg
    intro i _
    apply div_nonneg _ (by positivity)
    apply Finset.sum_nonneg
    intro j _
    dsimp only
    split <;> norm_num
  induction n with
  | zero => rfl
  | succ n ih => rw [iidFirstMass]; positivity

/-- The actual first-passing search, with an arbitrary initial oracle history.
The explicit error is the probability of seeing any cached outer input before
the search stops. The bound is uniform in how HMAC and the inner digest prepare
each trial, and exhaustion contributes zero mass. -/
theorem search_event_bound (prepare : Prepare) (event : List Nat → Nat → Bool)
    (fuel start : Nat) (st : Tables) :
    expect ((randomizerSearch oracles prepare fuel start).run st) (selected event) ≤
      iidFirstMass (passingMass event) fuel + expect ((searchReplay prepare fuel start).run st) won := by
  induction fuel generalizing start st with
  | zero => change (0:ℚ) ≤ 0 + 0; norm_num
  | succ n ih =>
    rw [search_succ, replay_succ, ← expect_const ((prepare start).run st) (iidFirstMass _ (n+1)),
      ← expect_add]
    apply expect_mono
    rintro ⟨⟨r, input⟩, after⟩
    dsimp only
    cases h : (after.entries true).lookup input with
    | some bytes =>
      simp only [Option.isSome_some, ↓reduceIte]
      apply le_trans (b := 1) _ (le_add_of_nonneg_left (mass_nonneg event (n+1)))
      rw [← expect_const ((query true input).run after) 1]
      apply expect_mono
      rintro ⟨out, next⟩
      split <;> first | exact selected_le_one .. | exact value_le_one ..
    | none =>
      simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
      simp only [StateT.run, query, h, ↓reduceIte, expect_bind, expect]
      let c := iidFirstMass (passingMass event) n
      let future := fun out => if (parseDigest out).grind = 0 then (0:ℚ) else
        expect ((searchReplay prepare n (start+1)).run (after.insert true input out)) won
      let current := fun out =>
        let v := parseDigest out
        if v.grind = 0 then (if event v.leaves v.index then (1:ℚ) else 0) else c
      have cost : expect (sampleBytes 64) current = iidFirstMass (passingMass event) (n+1) :=
        fresh_step event c
      rw [← cost]
      change _ ≤ expect (sampleBytes 64) current + expect (sampleBytes 64) future
      rw [← expect_add]
      apply expect_mono
      intro out
      dsimp only [current, future]
      split
      · simp [selected]
      · exact ih (start+1) (after.insert true input out)

/-- A fresh signing request from any table, including prior adversary queries.
The inputs and counter budget here are those of the executable signer. -/
theorem first_randomizer_bound (secret pk msg : Bytes) (st : Tables) (event : List Nat → Nat → Bool) :
    expect ((findRandomizer oracles secret pk msg).run st) (selected event) ≤
      (1 - (255/256:ℚ)^(2^32:Nat)) * passingMass event +
      expect ((searchReplay (randomizerInput oracles secret pk msg) (2^32) 0).run st) won := by
  rw [← iidFirstMass_exact]
  exact search_event_bound ..

end Zpq.Game
end
