import BonsaiProof.ROM.HiddenBound
import BonsaiProof.ROM.ForceLabBody
import BonsaiProof.ROM.DeferredPrf

/-!
# The joint bound on the hidden inputs and SK.prf

The hidden inputs (R2: hidden chain values, unrevealed FORS secrets, SK.seed) and SK.prf share one
budget of `q` queries, and the hop for the master key `K` is paid once.

**Statements.**

- `prEvent_hidEvent_or_prf_le_defer`: after the seed derivations, for fixed SK.seed `s` and SK.prf
  `prf`, a query with a hidden honest payload or a query keyed by `prf` is at most a conflict
  under `s`, or a logged query keyed by `prf`, in the oblivious deferred game on the experiment
  over cell operations with SK.seed and SK.prf zero.
- `prEvent_hidEvent_or_prf_tail_le`: after the seed derivations, with SK.seed and SK.prf the
  first 20 bytes of two independent uniform answers, the event has probability at most
  `q / 2^160`.
- `prEvent_hidEvent_or_prf_directRunL_le`, `prEvent_hidEvent_or_prfQueried_le`: on the run of the
  direct finish, at most `q / 2^160 + q / 2^320`; the second summand is the hop for `K`.
- `prEvent_hiddenQueried_or_prfQueried_le`, `prEvent_hiddenWin_or_prfQueried_le`: the two
  hidden-input events, or their winning forms, or a logged query keyed by SK.prf, have
  probability at most `q / 2^160 + q / 2^320 + 1 / 2^1496310`.

**Proof.** A query of F at the address of a secret and a query of BLAKE2b with a 20-byte key are
different points, and each tests at most one hidden value.

- *The hop for `K`* is taken once, for the joint event (`prEvent_logImplQ_force_le_add`). In the
  oblivious run for `K`, SK.seed and SK.prf are the first 20 bytes of two independent uniform
  answers (`run_oblImpl_oblBody`), and the experiment continues on the random oracle
  (`run_oblImpl_tail`).
- *The label games.* For fixed SK.seed and SK.prf, the faithful and the masked game turn a query
  with a hidden honest payload into a conflict, and keep the log (`prEvent_logImplQ_le_faith`,
  `prEvent_faith_le_mask`, `conflict_of_hidEvent`). The masked game is the deferred game and the
  fill (`prEvent_mask_eq_defer`).
- *SK.prf.* The experiment over cell operations with SK.prf `prf` is the one with SK.prf zero,
  forced to `prf` (`exists_force20_labBody`), and the deferred game on it is dominated by the
  oblivious deferred game until a query keyed by `prf` (`dominated_deferPrf`), whose run does not
  depend on `prf`.
- *Counting.* SK.seed and SK.prf are drawn after the oblivious deferred game and the fill, and
  each logged point is charged once (`prEvent_deferPrf_le`).
-/

open OracleSpec OracleComp ENNReal

namespace BonsaiProof.ROM

open BonsaiSpec.Scheme BonsaiSpec.Security.Oracle BonsaiSpec.Security.Games BonsaiProof.Scheme
  BonsaiProof.StandardModel
open BonsaiProof.Scheme.Encodings (zeroNode)

/- The list of all positions has `2^32` entries. No proof here evaluates it. -/
attribute [local irreducible] allPositions

variable {mode : Mode} {A : Adversary} {q qs : ℕ}

/-- A bound between two events after every outcome of a common first stage holds after the
stage. -/
theorem prEvent_bind_mono_of_forall {α β γ : Type} (mx : ProbComp α) (f : α → ProbComp β)
    (g : α → ProbComp γ) (P : α → β → Prop) (Q : α → γ → Prop)
    (h : ∀ a, Pr{let y ← f a}[P a y] ≤ Pr{let y ← g a}[Q a y]) :
    Pr{let a ← mx; let y ← f a}[P a y] ≤ Pr{let a ← mx; let y ← g a}[Q a y] := by
  have hmono := prEvent_bind_le_add_of_forall_le' mx f g (fun _ => (pure () : ProbComp Unit))
    P Q (fun _ _ => False) fun a => (h a).trans le_self_add
  have hzero := prEvent_eq_zero_of_forall_not
    (mx >>= fun _ => (pure () : ProbComp Unit)) (fun _ => False) fun _ => id
  simp only [prEvent_norm] at hmono hzero ⊢
  rw [hzero, add_zero] at hmono
  exact hmono

/-- A bound between two events after every outcome of a common first stage holds after the
stage, for computations of propositions. -/
theorem prEvent_bind_le_bind_prop {α : Type} (mx : ProbComp α) (f g : α → ProbComp Prop)
    (h : ∀ a, prEvent (f a) ≤ prEvent (g a)) : prEvent (mx >>= f) ≤ prEvent (mx >>= g) := by
  have h' := prEvent_bind_mono_of_forall mx f g (fun _ y => y) (fun _ y => y) fun a => by
    simpa only [id_map'] using h a
  simpa only [id_map'] using h'

/-- A conflict does not read the points with a 20-byte key. -/
theorem labConflict_of_mergeCache {S s prf : Node} {main side : hashSpec.QueryCache}
    {lab : LabCache} (h : LabConflict S s (mergeCache key20Class prf main side) lab) :
    LabConflict S s main lab := by
  obtain ⟨A, X, he, hc⟩ := h
  refine ⟨A, X, he, ?_⟩
  rw [mergeCache_apply] at hc
  simpa [key20Class] using hc

/-! ## After the seed derivations -/

/-- **After the seed derivations, for fixed secrets.** A query with a hidden honest payload or a
query keyed by `prf` is at most a conflict under `s`, or a logged query keyed by `prf`, in the
oblivious deferred game on the experiment over cell operations with SK.seed and SK.prf zero,
followed by the fill. -/
theorem prEvent_hidEvent_or_prf_le_defer (mode : Mode) (A : Adversary) (Kl : Vector UInt8 40)
    (S s prf : Node) {c₀ : hashSpec.QueryCache}
    (h₀ : ∀ A X, c₀ (.blake2s noPersonalization (fBytes S A X)) = none)
    (h₂₀ : ∀ t, (key20Class.sec t).isSome = true → c₀ t = none) :
    Pr{let z ← (simulateQ logImplQ (bodyH ownedHashes
        (keyGenTail (ownedHashes .keyGen) mode S s prf) A Kl S)).run (c₀, [])}[
        HidEvent z.1 z.2.1 z.2.2 ∨ SecretQueried key20Class prf z.2.2] ≤
      Pr{let z ← (simulateQ (deferPrfImpl S) (labBody mode A Kl S zeroNode zeroNode)).run
          (((c₀, ∅, []), []), ∅)
         let c ← fillLab z.2.1.1.2.2 z.2.1.1.2.1}[
        LabConflict S s z.2.1.1.1 c ∨ SecretQueried key20Class prf z.2.1.2] := by
  -- the real run, the faithful game and the masked game
  have h1 := prEvent_logImplQ_le_faith S s
    (bodyH ownedHashes (keyGenTail (ownedHashes .keyGen) mode S s prf) A Kl S)
    (fun A _ => h₀ A s) fun z => HidEvent z.1 z.2.1 z.2.2 ∨ SecretQueried key20Class prf z.2.2
  rw [simulateQ_noPost_bodyH, ← simulateQ_faith_labBody] at h1
  have h2 := prEvent_faith_le_mask S s (labBody mode A Kl S s prf)
    ((c₀, ∅, fun _ => false), []) fun z =>
      (HidEvent z.1 (faithMerge S s z.2).1 (faithMerge S s z.2).2 ∨
        SecretQueried key20Class prf (faithMerge S s z.2).2) ∨ LabConflict S s z.2.1.1 z.2.1.2.1
  rw [simulateQ_dropCells_labBody] at h2
  have h3 :
      Pr{let z ← (simulateQ (labImpl S maskOps) (labBody mode A Kl S s prf)).run
            ((c₀, ∅, fun _ => false), [])}[
        ((HidEvent z.1 (faithMerge S s (forgetNames z.2)).1
            (faithMerge S s (forgetNames z.2)).2 ∨
          SecretQueried key20Class prf (faithMerge S s (forgetNames z.2)).2) ∨
          LabConflict S s z.2.1.1 z.2.1.2.1) ∨ LabConflict S s z.2.1.1 z.2.1.2.1] ≤
      Pr{let z ← (simulateQ (labImpl S maskOps) (labBody mode A Kl S zeroNode prf)).run
            ((c₀, ∅, fun _ => false), [])}[
        LabConflict S s z.2.1.1 z.2.1.2.1 ∨ SecretQueried key20Class prf z.2.2] := by
    refine (prEvent_mono_of_support _ _
      (fun z => LabConflict S s z.2.1.1 z.2.1.2.1 ∨ SecretQueried key20Class prf z.2.2)
      fun z hz h => ?_).trans ?_
    · rcases h with ((h | h) | h) | h
      · exact .inl (conflict_of_hidEvent S s prf mode A Kl c₀ hz h)
      · exact .inr h
      · exact .inl h
      · exact .inl h
    · rw [labBody_seed mode A Kl S s zeroNode prf]
      exact (prEvent_run_map_state (labImpl S maskOps) _ _ _ fun st =>
        LabConflict S s st.1.1 st.1.2.1 ∨ SecretQueried key20Class prf st.2).le
  refine h1.trans (h2.trans (h3.trans ?_))
  -- the masked game is the deferred game and the fill
  rw [prEvent_mask_eq_defer S _ c₀ fun st =>
    LabConflict S s st.1.1 st.1.2.1 ∨ SecretQueried key20Class prf st.2]
  -- the experiment with SK.prf `prf` is the forced experiment with SK.prf zero
  obtain ⟨f, hf⟩ := exists_force20_labBody (mode := mode) (A := A) S zeroNode prf zeroNode Kl
  have hrun : (simulateQ (labImpl S deferOps) (labBody mode A Kl S zeroNode prf)).run
        ((c₀, ∅, []), []) >>= (fun z => fillRun z.2) =
      (simulateQ (labImpl S deferOps ∘ₛ forceImpl key20Class prf)
        (labBody mode A Kl S zeroNode zeroNode)).run (mergeD prf (((c₀, ∅, []), []), ∅)) >>=
        (fun z => fillRun z.2) := by
    have hm : mergeD prf ((((c₀, ∅, []), []), ∅) : DState) = ((c₀, ∅, []), []) := by
      have hmc : mergeCache key20Class prf c₀ ∅ = c₀ :=
        mergeCache_empty key20Class fun t ht => h₂₀ t (by simp [ht])
      simp only [mergeD, hmc]
    rw [hm, QueryImpl.simulateQ_compose, hf, simulateQ_map, StateT.run_map, bind_map_left]
  have e1 : ∀ {β γ : Type} (m : ProbComp β) (k : β → ProbComp γ) (E : γ → Prop),
      Pr{let z ← m; let st ← k z}[E st] = Pr{let y ← m >>= k}[E y] := by
    intro β γ m k E
    simp only [prEvent_norm]
  rw [e1, hrun, ← e1]
  -- the oblivious deferred game
  have hdom := (dominated_deferPrf S prf).prEvent_simulateQ_run_bind_le_map_or_bad
    (fun _ _ _ _ _ => trivial) (preservesInv_deferPrf_secretQueried S prf)
    (labBody mode A Kl S zeroNode zeroNode) (((c₀, ∅, []), []), ∅) trivial
    (fun z => fillRun z.2)
    fun st => LabConflict S s st.1.1 st.1.2.1 ∨ SecretQueried key20Class prf st.2
  refine hdom.trans (prEvent_bind_mono_of_forall _ _ _ _ _ fun z => ?_)
  rw [fillRun, prEvent_map]
  refine prEvent_mono _ _ _ fun c h => ?_
  rcases h with (h | h) | h
  · exact .inl (labConflict_of_mergeCache h)
  · exact .inr h
  · exact .inr h

/-- **After the seed derivations**, with SK.seed and SK.prf the first 20 bytes of two independent
uniform answers: a query with a hidden honest payload or a query keyed by SK.prf has probability at
most `q / 2^160`. -/
theorem prEvent_hidEvent_or_prf_tail_le (hA : A.QueryBound q qs) (mode : Mode)
    (Kl : Vector UInt8 40) (S : Node) {c₀ : hashSpec.QueryCache}
    (h₀ : ∀ A X, c₀ (.blake2s noPersonalization (fBytes S A X)) = none)
    (h₂₀ : ∀ t, (key20Class.sec t).isSome = true → c₀ t = none) :
    Pr{let a ← ($ᵗ Vector UInt8 64 : ProbComp (Vector UInt8 64))
       let b ← ($ᵗ Vector UInt8 64 : ProbComp (Vector UInt8 64))
       let z ← (simulateQ logImplQ (bodyH ownedHashes
        (keyGenTail (ownedHashes .keyGen) mode S (first20 a) (first20 b)) A Kl S)).run (c₀, [])}[
        HidEvent z.1 z.2.1 z.2.2 ∨ SecretQueried key20Class (first20 b) z.2.2] ≤
      q / 2 ^ 160 := by
  set U := ($ᵗ Vector UInt8 64 : ProbComp (Vector UInt8 64)) with hU
  set D := (simulateQ (deferPrfImpl S) (labBody mode A Kl S zeroNode zeroNode)).run
    (((c₀, ∅, []), []), ∅) with hD
  let ms : ProbComp (Node × Node) := U >>= fun a => U >>= fun b => pure (first20 a, first20 b)
  have hs : ∀ v, Pr{let x ← ms}[x.1 = v] ≤ 1 / 2 ^ 160 := by
    intro v
    have hsw := prEvent_bind_bind_swap U U fun a _ => pure (first20 a = v)
    have hb := prEvent_bind_le_of_forall_le' U (fun _ => U) (fun _ a => first20 a = v)
      (ε := 1 / 2 ^ 160) fun _ => prEvent_first20_le v
    simp only [prEvent_norm] at hsw hb
    simp only [ms, prEvent_norm, map_bind]
    rw [hsw]
    simpa only [bind_pure_comp] using hb
  have hp : ∀ v, Pr{let x ← ms}[x.2 = v] ≤ 1 / 2 ^ 160 := by
    intro v
    have hb := prEvent_bind_le_of_forall_le' U (fun _ => U) (fun _ b => first20 b = v)
      (ε := 1 / 2 ^ 160) fun _ => prEvent_first20_le v
    simp only [ms, prEvent_norm, map_bind]
    simpa only [bind_pure_comp] using hb
  have hfin := prEvent_deferPrf_le S hs hp (isQueryBoundP_labBody hA mode Kl S zeroNode zeroNode)
    h₀ (oa := labBody mode A Kl S zeroNode zeroNode)
  refine le_trans ?_ hfin
  simp only [ms, prEvent_norm, bind_assoc]
  refine prEvent_bind_le_bind_prop _ _ _ fun a => prEvent_bind_le_bind_prop _ _ _ fun b => ?_
  have h := prEvent_hidEvent_or_prf_le_defer mode A Kl S (first20 a) (first20 b) h₀ h₂₀
  simpa only [prEvent_norm] using h

/-! ## The oblivious run for `K` -/

/-- In the oblivious run for `K`, a query with a hidden honest payload or a query keyed by
SK.prf has probability at most `q / 2^160`. -/
theorem prEvent_hidEvent_or_prf_oblBody_le (hA : A.QueryBound q qs) (mode : Mode)
    (Kl : Vector UInt8 40) (S : Node) :
    Pr{let z ← (simulateQ (oblImpl key40Class) (oblBody mode A Kl S)).run (∅, ∅, [])}[
        HidEvent z.1 z.2.1 z.2.2.2 ∨ SecretQueried key20Class z.1.sk.skPrf z.2.2.2] ≤
      q / 2 ^ 160 := by
  obtain ⟨side, hrun⟩ := run_oblImpl_oblBody mode A Kl S
  rw [hrun]
  refine prEvent_bind_le_of_forall_le _ _ _ fun h => ?_
  have ht := prEvent_hidEvent_or_prf_tail_le hA mode Kl S
    (c₀ := (∅ : hashSpec.QueryCache).cacheQuery Call.paramHash.point h)
    (fun A X => paramCache_F h S A X)
    (fun t ht => paramCache_apply_of_ne h (by
      rintro rfl
      simp [key20Class, Call.point] at ht))
  refine le_trans ?_ ht
  simp only [prEvent_norm]
  refine prEvent_bind_le_bind_prop _ _ _ fun a => prEvent_bind_le_bind_prop _ _ _ fun b => ?_
  rw [run_oblImpl_tail, Functor.map_map]
  refine le_of_eq (prEvent_congr_of_support _ _ _ fun z hz => ?_)
  obtain ⟨-, -, hp⟩ := of_mem_support_run_bodyH_tail hz
  simp only [hp]

/-! ## The run of the direct finish -/

/-- **The run of the direct finish.** A query with a hidden honest payload or a query keyed by
SK.prf has probability at most `q / 2^160 + q / 2^320`. The hop for `K` is paid once. -/
theorem prEvent_hidEvent_or_prf_directRunL_le (hA : A.QueryBound q qs) (mode : Mode) :
    Pr{let z ← directRunL mode A}[
        HidEvent z.1 z.2.1 z.2.2 ∨ SecretQueried key20Class z.1.sk.skPrf z.2.2] ≤
      q / 2 ^ 160 + q / 2 ^ 320 := by
  have hbody : ∀ K S, Pr{let z ← (simulateQ logImplQ (directBody mode A K S)).run (∅, [])}[
        HidEvent z.1 z.2.1 z.2.2 ∨ SecretQueried key20Class z.1.sk.skPrf z.2.2] ≤
      q / 2 ^ 160 +
        Pr{let z ← (simulateQ (oblImpl key40Class) (oblBody mode A K S)).run (∅, ∅, [])}[
          SecretQueried key40Class K z.2.2.2] := by
    intro K S
    rw [instrumentedBody_eq_bodyH, ← simulateQ_force40_bodyH K K S]
    refine (prEvent_logImplQ_force_le_add key40Class K (oblBody mode A K S) (fun _ _ => rfl)
      fun z => HidEvent z.1 z.2.1 z.2.2 ∨ SecretQueried key20Class z.1.sk.skPrf z.2.2).trans
      (add_le_add ?_ le_rfl)
    refine (prEvent_mono _ _ _ fun z hz => ?_).trans
      (prEvent_hidEvent_or_prf_oblBody_le hA mode K S)
    refine hz.imp (fun h => hidEvent_congr (fun x hx => ?_) h) id
    have hsec : key40Class.sec x ≠ some K := by
      cases x with
      | blake2bKey40 K' person i => exact (hx K' person i rfl).elim
      | _ => exact fun e => by cases e
    exact (mergeCache_apply key40Class K z.2.1 z.2.2.1 x).trans
      (ite_eq_right_of_eq_false _ _ (eq_false hsec))
  -- add the draws of `S` and `K`
  have hS : ∀ K, Pr{let S ← ($ᵗ Node : ProbComp Node)
                    let z ← (simulateQ logImplQ (directBody mode A K S)).run (∅, [])}[
                      HidEvent z.1 z.2.1 z.2.2 ∨ SecretQueried key20Class z.1.sk.skPrf z.2.2] ≤
      q / 2 ^ 160 +
        Pr{let S ← ($ᵗ Node : ProbComp Node)
           let z ← (simulateQ (oblImpl key40Class) (oblBody mode A K S)).run (∅, ∅, [])}[
          SecretQueried key40Class K z.2.2.2] := fun K =>
    prEvent_bind_le_const_add _ _ _ _ _ (hbody K)
  have hK := prEvent_bind_le_const_add ($ᵗ Vector UInt8 40 : ProbComp (Vector UInt8 40))
    (fun K => ($ᵗ Node : ProbComp Node) >>= fun S =>
      (simulateQ logImplQ (directBody mode A K S)).run (∅, []))
    (fun K => ($ᵗ Node : ProbComp Node) >>= fun S =>
      (simulateQ (oblImpl key40Class) (oblBody mode A K S)).run (∅, ∅, []))
    (fun _ z => HidEvent z.1 z.2.1 z.2.2 ∨ SecretQueried key20Class z.1.sk.skPrf z.2.2)
    (fun K z => SecretQueried key40Class K z.2.2.2)
    fun K => by simpa only [prEvent_norm] using hS K
  have h320 := prEvent_key40_oblBody_le hA mode
  rw [directRunL_eq]
  simp only [prEvent_norm] at hK h320 ⊢
  exact hK.trans (add_le_add le_rfl h320)

/-- **The run with owners.** A query with a hidden honest payload, or a logged point of BLAKE2b
keyed by SK.prf, has probability at most `q / 2^160 + q / 2^320`. -/
theorem prEvent_hidEvent_or_prfQueried_le (hA : A.QueryBound q qs) (mode : Mode) :
    Pr{let z ← directRunQ mode A}[HidEvent z.1 z.2.1.cache z.2.2 ∨
        ∃ person input, Point.blake2bKey20 z.1.sk.skPrf person input ∈ z.2.2] ≤
      q / 2 ^ 160 + q / 2 ^ 320 := by
  have h := prEvent_hidEvent_or_prf_directRunL_le hA mode
  rw [← map_directRunQ_log, prEvent_map] at h
  simpa only [secretQueried_key20_iff, Prod.map_fst, Prod.map_snd, id] using h

/-- The two hidden-input events, or a logged point keyed by SK.prf, from a bound `η` on the
exhausted counter searches. -/
theorem prEvent_hiddenQueried_or_prfQueried_le_add (hA : A.QueryBound q qs) (mode : Mode)
    {η : ℝ≥0∞}
    (hη : Pr{let z ← directRunQ mode A}[SomeSearchExhausted z.1.S z.2.1.cache] ≤ η) :
    Pr{let z ← directRunQ mode A}[(HiddenChainQueried z ∨ UnrevealedSecretQueried z) ∨
        ∃ person input, Point.blake2bKey20 z.1.sk.skPrf person input ∈ z.2.2] ≤
      q / 2 ^ 160 + q / 2 ^ 320 + η := by
  have himp : ∀ z ∈ support (directRunQ mode A),
      (HiddenChainQueried z ∨ UnrevealedSecretQueried z) ∨
        (∃ person input, Point.blake2bKey20 z.1.sk.skPrf person input ∈ z.2.2) →
      (HidEvent z.1 z.2.1.cache z.2.2 ∨
        ∃ person input, Point.blake2bKey20 z.1.sk.skPrf person input ∈ z.2.2) ∨
        SomeSearchExhausted z.1.S z.2.1.cache := by
    intro z hz h
    rcases h with (h | h) | h
    · exact .inl (.inl (hidEvent_of_hiddenChainQueried hz h))
    · exact (hidEvent_of_unrevealedSecretQueried hz h).imp_left .inl
    · exact .inl (.inr h)
  exact (prEvent_mono_of_support (directRunQ mode A) _ _ himp).trans
    ((prEvent_or_le _ _ _).trans (add_le_add (prEvent_hidEvent_or_prfQueried_le hA mode) hη))

/-- **The hidden inputs and SK.prf together**, in both key modes: a query for a hidden chain
value or for an unrevealed FORS secret, or a logged point keyed by SK.prf, has probability at
most `q / 2^160 + q / 2^320 + 1 / 2^1496310`. Each query is charged once across the hidden
inputs and SK.prf, and the hop for `K` is paid once. -/
theorem prEvent_hiddenQueried_or_prfQueried_le (hA : A.QueryBound q qs) (mode : Mode) :
    Pr{let z ← directRunQ mode A}[(HiddenChainQueried z ∨ UnrevealedSecretQueried z) ∨
        ∃ person input, Point.blake2bKey20 z.1.sk.skPrf person input ∈ z.2.2] ≤
      q / 2 ^ 160 + q / 2 ^ 320 + 1 / 2 ^ exhaustionBits :=
  prEvent_hiddenQueried_or_prfQueried_le_add hA mode
    (prEvent_someSearchExhausted_directRunQ_le mode A)

/-- **The winning events of the hidden inputs and SK.prf together**, in both key modes: the
adversary wins by a hidden chain value or with an unrevealed honest FORS secret, or a hash query
of the adversary or of the final verification is keyed by SK.prf, with probability at most
`q / 2^160 + q / 2^320 + 1 / 2^1496310`. -/
theorem prEvent_hiddenWin_or_prfQueried_le (hA : A.QueryBound q qs) (mode : Mode) :
    Pr{let z ← directRunQ mode A}[
        (ResidualWin .hiddenChainValue (z.1, z.2.1) ∨ UnrevealedWin (z.1, z.2.1)) ∨
          ∃ person input, Point.blake2bKey20 z.1.sk.skPrf person input ∈ z.2.2] ≤
      q / 2 ^ 160 + q / 2 ^ 320 + 1 / 2 ^ exhaustionBits := by
  have himp : ∀ z ∈ support (directRunQ mode A),
      (ResidualWin .hiddenChainValue (z.1, z.2.1) ∨ UnrevealedWin (z.1, z.2.1)) ∨
        (∃ person input, Point.blake2bKey20 z.1.sk.skPrf person input ∈ z.2.2) →
      (HiddenChainQueried z ∨ UnrevealedSecretQueried z) ∨
        ∃ person input, Point.blake2bKey20 z.1.sk.skPrf person input ∈ z.2.2 :=
    fun z hz h => h.imp_left fun h =>
      h.imp (hiddenChainQueried_of_residualWin hz) (unrevealedSecretQueried_of_unrevealedWin hz)
  exact (prEvent_mono_of_support (directRunQ mode A) _ _ himp).trans
    (prEvent_hiddenQueried_or_prfQueried_le hA mode)

end BonsaiProof.ROM
