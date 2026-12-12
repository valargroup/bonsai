import BonsaiProof.Compression.UdTwin
import BonsaiProof.Compression.Recorded

/-!
# SM-UD with a compression oracle, for a second stage with any output

The hop of SM-UD is used twice: for the bit of the adversary, and for the transfer of the counts
of its compression queries between the hybrids. The second use needs the hop for every event of
what a second stage computes. So the experiment is stated here for a second stage with outputs
in any type, and the second stage runs only after a valid first stage: an invalid first stage
gives `none`, in both ends, and the second stage makes no query.

- `UdAdvO β`, `UdAdvO.map`, `UdAdvO.toC`: adversaries with outputs in `β`.
- `bodyO`, `gameRO`, `gameIO`: the experiment from the public seed and its two ends.
- `prEvent_gameRO_le`: the hop, for events of the output and of the logged compression queries
  of the program.
- `gameRO_map`, `gameIO_map`: a function of the output of the second stage.
- `prTrue_evalAt_gameRO`, `prTrue_evalAt_gameIO`: under a table, the two ends for a second stage
  with a bit are the two worlds of SM-UD.
-/

open OracleSpec OracleComp ENNReal

namespace BonsaiProof.Compression

open BonsaiSpec BonsaiSpec.Scheme BonsaiSpec.Security BonsaiSpec.Security.Notions
  BonsaiProof.Scheme BonsaiProof.StandardModel BonsaiProof.StandardModel.Collection
  BonsaiProof.ROM

/-- **An SM-UD adversary with a compression oracle whose second stage has outputs in `β`.** -/
structure UdAdvO (β : Type) where
  State : Type
  pick : OracleComp psSpec State
  out : List (Address × Node) → State → Node → OracleComp xSpec β

namespace UdAdvO

variable {β γ : Type}

/-- A function of the output of the second stage. -/
def map (f : β → γ) (Tw : UdAdvO β) : UdAdvO γ :=
  ⟨Tw.State, Tw.pick, fun l st S => f <$> Tw.out l st S⟩

/-- An adversary whose second stage has a bit, as an SM-UD adversary. -/
def toC (Tw : UdAdvO Bool) : UdAdvC := ⟨Tw.State, Tw.pick, Tw.out⟩

end UdAdvO

section Twin

variable (K : Address → Prop) [DecidablePred K] {β γ : Type}

/-- **The experiment from the public seed.** The second stage runs only after a valid first
stage. -/
def bodyO (S : Node) (Tw : UdAdvO β) : OracleComp (xuSpec K) (Option β) := do
  let z ← (simulateQ (stageU K S) Tw.pick).run ([], [])
  if Valid (tgTweaks z.2.1) z.2.2 = true then some <$> liftU K (Tw.out z.2.1 z.1 S)
  else pure none

/-- **The real end.** -/
def gameRO (Tw : UdAdvO β) : OracleComp xSpec (Option β) := do
  let S ← liftM ($ᵗ Node : ProbComp Node)
  let _ ← probe S
  let T ← liftM ($ᵗ (Address → Node) : ProbComp (Address → Node))
  (simulateQ (udReal K S T) (bodyO K S Tw)).run' fun _ => none

/-- **The ideal end.** -/
def gameIO (Tw : UdAdvO β) : OracleComp xSpec (Option β) := do
  let S ← liftM ($ᵗ Node : ProbComp Node)
  let _ ← probe S
  (simulateQ (udIdeal K S) (bodyO K S Tw)).run' fun _ => none

/-- The honest hashes of the experiment make no compression of the class, if those of the
adversary make none. -/
theorem safe_bodyO (S : Node) {Tw : UdAdvO β}
    (hp : AllQueriesSatisfy Tw.pick (SafeP (udShape K)))
    (hd : ∀ l st, AllQueriesSatisfy (Tw.out l st S) (SafeX (udShape K))) :
    AllQueriesSatisfy (bodyO K S Tw) (SafeXU K (udShape K)) := by
  unfold bodyO
  refine allQueriesSatisfy_bind (hp.simulateQ_run (fun t ht r => ?_) _) fun z => ?_
  · rcases t with t | a | q
    · exact (allQueriesSatisfy_map_iff _ _ _).2
        ((allQueriesSatisfy_query_iff _ _).2 fun p hp' =>
          ht p (congrArg Sum.inl (Sum.inl.inj hp')))
    · refine (allQueriesSatisfy_map_iff _ _ _).2 ?_
      cases hk : kAddr K a with
      | some A =>
        simp only [chalU, hk]
        exact (allQueriesSatisfy_query_iff _ _).2 fun p hp' => by cases hp'
      | none =>
        simp only [chalU, hk]
        exact allQueriesSatisfy_pure _ _
    · exact (allQueriesSatisfy_map_iff _ _ _).2 (safe_evalU K S q)
  · split
    · exact (allQueriesSatisfy_map_iff _ _ _).2 (allQueriesSatisfy_liftU (hd _ _))
    · exact allQueriesSatisfy_pure _ _

/-- **The hop**, for events of the output and of the logged compression queries of the
program. -/
theorem prEvent_gameRO_le {Tw : UdAdvO β} (hp : AllQueriesSatisfy Tw.pick (SafeP (udShape K)))
    (hd : ∀ l st S, AllQueriesSatisfy (Tw.out l st S) (SafeX (udShape K)))
    (P : Option β × List (Bool × Security.Compression.Query) → Prop) :
    Pr{let z ← runO (gameRO K Tw) OwnedCache.empty}[P (z.1, (pF z.2).log)] ≤
      Pr{let z ← runO (gameIO K Tw) OwnedCache.empty}[P (z.1, (pF z.2).log)] +
        1 / 2 ^ 160 * ∑' z, Pr{let u ← runO (gameIO K Tw) OwnedCache.empty}[u = z] *
          ((pF z.2).log.countP fun e => udShape K e.2 : ℕ) := by
  simp only [gameRO, gameIO, runO_bind, runO_liftM, bind_map_left]
  refine prEvent_bind_le_add_tsum _ _ _ _ _ _ _ fun S _ => ?_
  refine prEvent_bind_le_add_tsum _ _ _ _ _ _ _ fun z₁ hz₁ => ?_
  obtain ⟨⟨cv, hcv⟩, hcov⟩ := probe_spec S hz₁
  exact prEvent_udReal_le S (bodyO K S Tw) (safe_bodyO K S hp fun l st => hd l st S) hcv hcov
    (probe_logOutside K S hz₁) P

/-- A pointwise bound by a second event and an expectation over a third computation, after a
first stage. -/
theorem prEvent_bind_le_add_tsum₃ {α β γ δ : Type} (mx : ProbComp α) (f : α → ProbComp β)
    (g : α → ProbComp γ) (k : α → ProbComp δ) (p : β → Prop) (r : γ → Prop) (ε : ℝ≥0∞)
    (φ : δ → ℝ≥0∞)
    (h : ∀ a ∈ support mx, Pr{let y ← f a}[p y] ≤
      Pr{let y ← g a}[r y] + ε * ∑' y, Pr{let u ← k a}[u = y] * φ y) :
    Pr{let y ← mx >>= f}[p y] ≤
      Pr{let y ← mx >>= g}[r y] + ε * ∑' y, Pr{let u ← mx >>= k}[u = y] * φ y := by
  rw [prEvent_bind_eq_tsum, prEvent_bind_eq_tsum, tsum_prEvent_bind_mul,
    ← ENNReal.tsum_mul_left, ← tsum_add]
  refine tsum_le_tsum fun a => ?_
  by_cases ha : a ∈ support mx
  · rw [mul_left_comm ε, ← mul_add]
    exact mul_le_mul_right (h a ha) _
  · simp [prEvent_eq_zero_of_not_mem_support _ ha]

/-- **The reverse direction of the hop**, for events of the output and of the logged
compression queries of the program: the ideal end is at most the real end plus `2^-160` times
the class count of the ideal end. -/
theorem prEvent_gameIO_le {Tw : UdAdvO β} (hp : AllQueriesSatisfy Tw.pick (SafeP (udShape K)))
    (hd : ∀ l st S, AllQueriesSatisfy (Tw.out l st S) (SafeX (udShape K)))
    (P : Option β × List (Bool × Security.Compression.Query) → Prop) :
    Pr{let z ← runO (gameIO K Tw) OwnedCache.empty}[P (z.1, (pF z.2).log)] ≤
      Pr{let z ← runO (gameRO K Tw) OwnedCache.empty}[P (z.1, (pF z.2).log)] +
        1 / 2 ^ 160 * ∑' z, Pr{let u ← runO (gameIO K Tw) OwnedCache.empty}[u = z] *
          ((pF z.2).log.countP fun e => udShape K e.2 : ℕ) := by
  simp only [gameRO, gameIO, runO_bind, runO_liftM, bind_map_left]
  refine prEvent_bind_le_add_tsum₃ _ _ _ _ _ _ _ _ fun S _ => ?_
  refine prEvent_bind_le_add_tsum₃ _ _ _ _ _ _ _ _ fun z₁ hz₁ => ?_
  obtain ⟨⟨cv, hcv⟩, hcov⟩ := probe_spec S hz₁
  exact prEvent_udIdeal_le S (bodyO K S Tw) (safe_bodyO K S hp fun l st => hd l st S) hcv hcov
    (probe_logOutside K S hz₁) P

/-! ## A function of the output -/

theorem bodyO_map (f : β → γ) (S : Node) (Tw : UdAdvO β) :
    bodyO K S (Tw.map f) = Option.map f <$> bodyO K S Tw := by
  unfold bodyO UdAdvO.map
  rw [map_bind]
  refine bind_congr fun z => ?_
  split
  · simp only [MonadHom.mmap_map, Functor.map_map]
    rfl
  · simp

theorem gameIO_map (f : β → γ) (Tw : UdAdvO β) :
    gameIO K (Tw.map f) = Option.map f <$> gameIO K Tw := by
  unfold gameIO
  simp only [bodyO_map, simulateQ_map, StateT.run'_eq, StateT.run_map, map_bind,
    Functor.map_map]

theorem gameRO_map (f : β → γ) (Tw : UdAdvO β) :
    gameRO K (Tw.map f) = Option.map f <$> gameRO K Tw := by
  unfold gameRO
  simp only [bodyO_map, simulateQ_map, StateT.run'_eq, StateT.run_map, map_bind,
    Functor.map_map]

end Twin

/-! ## Under a table -/

section Table

variable {K : Address → Prop} [DecidablePred K] (g : Table) (S : Node)

/-- The experiment of an SM-UD adversary, with the first stage run apart. -/
theorem run'_bodyU (ansX : KAddr K → OracleComp xSpec Node) (Tw : UdAdvC) :
    (simulateQ (udGen K S ansX) (bodyU K S Tw)).run' (fun _ => none) =
      (simulateQ (udGen K S ansX) ((simulateQ (stageU K S) Tw.pick).run ([], []))).run
        (fun _ => none) >>= fun w =>
          (fun bit => bit && Valid (tgTweaks w.1.2.1) w.1.2.2) <$>
            Tw.distinguish w.1.2.1 w.1.1 S := by
  unfold bodyU
  rw [StateT.run'_eq, simulateQ_bind, StateT.run_bind, map_bind]
  refine bind_congr fun w => ?_
  rw [simulateQ_bind, StateT.run_bind, run_simulateQ_udGen_liftU, bind_map_left, map_bind]
  simp only [simulateQ_pure, StateT.run_pure, map_pure, bind_pure_comp]

/-- The experiment with the second stage after a valid first stage, with the first stage run
apart. -/
theorem run'_bodyO {β : Type} (ansX : KAddr K → OracleComp xSpec Node) (Tw : UdAdvO β) :
    (simulateQ (udGen K S ansX) (bodyO K S Tw)).run' (fun _ => none) =
      (simulateQ (udGen K S ansX) ((simulateQ (stageU K S) Tw.pick).run ([], []))).run
        (fun _ => none) >>= fun w =>
          if Valid (tgTweaks w.1.2.1) w.1.2.2 = true then some <$> Tw.out w.1.2.1 w.1.1 S
          else pure none := by
  unfold bodyO
  rw [StateT.run'_eq, simulateQ_bind, StateT.run_bind, map_bind]
  refine bind_congr fun w => ?_
  split
  · rw [simulateQ_map, StateT.run_map, run_simulateQ_udGen_liftU]
    simp only [Functor.map_map]
  · simp

/-- Under a table, the experiment with the second stage after a valid first stage returns `true`
with the probability of the experiment of SM-UD. -/
theorem evalAt_bodyO_evalDistEq (ansX : KAddr K → OracleComp xSpec Node) (Tw : UdAdvO Bool) :
    simulateQ (evalAt g) ((fun o : Option Bool => o.getD false) <$>
        (simulateQ (udGen K S ansX) (bodyO K S Tw)).run' fun _ => none) =ᵈ
      simulateQ (evalAt g) ((simulateQ (udGen K S ansX) (bodyU K S Tw.toC)).run' fun _ => none) := by
  rw [run'_bodyU, run'_bodyO, map_bind, simulateQ_bind, simulateQ_bind]
  refine EvalDistEq.bind_right _ fun w => ?_
  change _ =ᵈ simulateQ (evalAt g) ((fun bit => bit && Valid (tgTweaks w.1.2.1) w.1.2.2) <$>
    Tw.out w.1.2.1 w.1.1 S)
  cases hv : Valid (tgTweaks w.1.2.1) w.1.2.2
  · simp only [Bool.false_eq_true, ↓reduceIte, map_pure, Option.getD_none, simulateQ_pure,
      Bool.and_false, simulateQ_map]
    exact (OracleComp.EvalDistEq.map_const _ false).symm
  · simp only [↓reduceIte, Functor.map_map, Option.getD_some, Bool.and_true, id_map']
    exact EvalDistEq.rfl

variable (K)

/-- **Under a table, the ideal end with a bit is the ideal world of SM-UD.** -/
theorem prTrue_evalAt_gameIO (Tw : UdAdvO Bool) (hK : AllQueriesSatisfy Tw.pick (InKp K)) :
    prTrue (simulateQ (evalAt g) ((fun o : Option Bool => o.getD false) <$> gameIO K Tw)) =
      prTrue (smUd (collection (hashesAt g)) (memberF (hashesAt g)) false (Tw.toC.at g)) := by
  rw [← prTrue_evalAt_udGameI g Tw.toC hK]
  refine EvalDistEq.prEvent_eq ?_ _
  unfold gameIO udGameI
  simp only [map_bind, simulateQ_bind, simulateQ_evalAt_liftM, simulateQ_evalAt_probe, pure_bind,
    udIdeal_eq]
  exact EvalDistEq.bind_right _ fun S => evalAt_bodyO_evalDistEq g S _ Tw

/-- **Under a table, the real end with a bit is the real world of SM-UD.** -/
theorem prTrue_evalAt_gameRO (Tw : UdAdvO Bool) (hK : AllQueriesSatisfy Tw.pick (InKp K)) :
    prTrue (simulateQ (evalAt g) ((fun o : Option Bool => o.getD false) <$> gameRO K Tw)) =
      prTrue (smUd (collection (hashesAt g)) (memberF (hashesAt g)) true (Tw.toC.at g)) := by
  rw [← prTrue_evalAt_udGameR g Tw.toC hK]
  refine EvalDistEq.prEvent_eq ?_ _
  unfold gameRO udGameR
  simp only [map_bind, simulateQ_bind, simulateQ_evalAt_liftM, simulateQ_evalAt_probe, pure_bind,
    udReal_eq]
  exact EvalDistEq.bind_right _ fun S => EvalDistEq.bind_right _ fun T =>
    evalAt_bodyO_evalDistEq g S _ Tw

end Table

/-! ## The log of the ideal end -/

/-- A query of a first stage is no compression query. -/
def NoDirP : psSpec.Domain → Prop := fun t => ∀ x, t ≠ .inl (.inr (.inr x))

/-- A query of the experiment is no compression query. -/
def NoDirU (K : Address → Prop) : (xuSpec K).Domain → Prop :=
  fun t => ∀ x, t ≠ .inl (.inr (.inr x))

/-- A query of a program is no compression query. -/
def NoDirX : xSpec.Domain → Prop := fun t => isDirect t = false

theorem noDir_honQ (p : Point) : AllQueriesSatisfy (honQ p) NoDirX :=
  (allQueriesSatisfy_query_iff _ _).2 rfl

theorem noDir_liftM {α : Type} (p : ProbComp α) :
    AllQueriesSatisfy (liftM p : OracleComp xSpec α) NoDirX := by
  induction p using OracleComp.inductionOn with
  | pure a => exact allQueriesSatisfy_pure _ _
  | query_bind n k ih =>
    rw [liftM_bind]
    refine allQueriesSatisfy_bind ?_ ih
    change AllQueriesSatisfy (liftM (xSpec.query (.inl n))) NoDirX
    exact (allQueriesSatisfy_query_iff _ _).2 rfl

/-- A program without compression queries logs none. -/
theorem clsCount_le_of_noDir (cls : Security.Compression.Query → Bool) {α : Type}
    {P : OracleComp xSpec α} (h : AllQueriesSatisfy P NoDirX) {s : OCache} {z : α × OCache}
    (hz : z ∈ support (runO P s)) : clsCount cls z.2 ≤ clsCount cls s := by
  induction P using OracleComp.inductionOn generalizing s with
  | pure a =>
    simp only [runO, simulateQ_pure, StateT.run_pure, support_pure,
      Set.mem_singleton_iff] at hz
    rw [hz]
  | query_bind t k ih =>
    rw [allQueriesSatisfy_query_bind_iff] at h
    rw [runO_bind, mem_support_bind_iff] at hz
    obtain ⟨y, hy, hz⟩ := hz
    refine (ih y.1 (h.2 y.1) hz).trans ((clsCount_query cls t s hy).trans (le_of_eq ?_))
    have ht : isDirect t = false := h.1
    rcases t with n | p | x
    · rfl
    · rfl
    · cases ht

section Log

variable (K : Address → Prop) [DecidablePred K] {β : Type}

omit [DecidablePred K] in
theorem allQ_liftU_noDir {α : Type} {x : OracleComp xSpec α} (h : AllQueriesSatisfy x NoDirX) :
    AllQueriesSatisfy (liftU K x) (NoDirU K) := by
  change AllQueriesSatisfy (liftM x : OracleComp (xuSpec K) α) _
  induction x using OracleComp.inductionOn with
  | pure a => exact allQueriesSatisfy_pure _ _
  | query_bind t k ih =>
    rw [allQueriesSatisfy_query_bind_iff] at h
    rw [liftM_bind]
    refine allQueriesSatisfy_bind ?_ fun u => ih u (h.2 u)
    change AllQueriesSatisfy (liftM ((xuSpec K).query (.inl t))) _
    refine (allQueriesSatisfy_query_iff _ _).2 fun x hx => ?_
    have ht : isDirect t = false := h.1
    cases Sum.inl.inj hx
    cases ht

theorem noDir_evalU (S : Node) (q : Notions.Query) :
    AllQueriesSatisfy (evalU K S q) (NoDirU K) := by
  cases q with
  | F a x =>
    cases hk : kAddr K a with
    | some A =>
      simp only [evalU, hk]
      exact (allQueriesSatisfy_query_iff _ _).2 fun x hx => by cases hx
    | none =>
      simp only [evalU, hk]
      exact allQ_liftU_noDir K (noDir_honQ _)
  | G a V c => exact allQ_liftU_noDir K (noDir_honQ _)
  | H a L R => exact allQ_liftU_noDir K (noDir_honQ _)
  | T a X =>
    exact allQ_liftU_noDir K ((allQueriesSatisfy_map_iff _ _ _).2 (noDir_honQ _))

/-- The first stage of the experiment makes no compression query, if the first stage of the
adversary makes none. -/
theorem noDir_stage (S : Node) {Tw : UdAdvO β} (hp : AllQueriesSatisfy Tw.pick NoDirP) :
    AllQueriesSatisfy ((simulateQ (stageU K S) Tw.pick).run ([], [])) (NoDirU K) := by
  refine hp.simulateQ_run (fun t ht r => ?_) _
  rcases t with t | a | q
  · exact (allQueriesSatisfy_map_iff _ _ _).2
      ((allQueriesSatisfy_query_iff _ _).2 fun x hx => ht x (congrArg Sum.inl (Sum.inl.inj hx)))
  · refine (allQueriesSatisfy_map_iff _ _ _).2 ?_
    cases hk : kAddr K a with
    | some A =>
      simp only [chalU, hk]
      exact (allQueriesSatisfy_query_iff _ _).2 fun x hx => by cases hx
    | none =>
      simp only [chalU, hk]
      exact allQueriesSatisfy_pure _ _
  · exact (allQueriesSatisfy_map_iff _ _ _).2 (noDir_evalU K S q)

variable {K}

omit [DecidablePred K] in
/-- An end of the hop passes no compression query on, if the answers to the challenges make
none. -/
theorem noDir_udGen (S : Node) (ansX : KAddr K → OracleComp xSpec Node)
    (hans : ∀ A, AllQueriesSatisfy (ansX A) NoDirX) {α : Type} {x : OracleComp (xuSpec K) α}
    (hx : AllQueriesSatisfy x (NoDirU K)) (m : Marks (KAddr K)) :
    AllQueriesSatisfy ((simulateQ (udGen K S ansX) x).run m) NoDirX := by
  refine hx.simulateQ_run (fun t ht m => ?_) m
  rcases t with t | A | q
  · refine (allQueriesSatisfy_map_iff _ _ _).2 ((allQueriesSatisfy_query_iff _ _).2 ?_)
    rcases t with n | p | x
    · rfl
    · rfl
    · exact absurd rfl (ht x)
  · change AllQueriesSatisfy (if m A = none then
      (fun y => (y, Function.update m A (some true))) <$> ansX A else pure (junkN, m)) _
    split
    · exact (allQueriesSatisfy_map_iff _ _ _).2 (hans A)
    · exact allQueriesSatisfy_pure _ _
  · change AllQueriesSatisfy (if m q.1 = some true then pure (junkN, m)
      else (fun y => (y, Function.update m q.1 (some false))) <$> hashesX.F S q.1.1 q.2) _
    split
    · exact allQueriesSatisfy_pure _ _
    · exact (allQueriesSatisfy_map_iff _ _ _).2 (noDir_honQ _)

variable (K)

/-- **The run of the ideal end**: before the second stage no compression query of the program
is logged, and the second stage runs from that state, or not at all. -/
theorem mem_support_runO_gameIO {Tw : UdAdvO β} (hp : AllQueriesSatisfy Tw.pick NoDirP)
    {z : Option β × OCache} (hz : z ∈ support (runO (gameIO K Tw) OwnedCache.empty)) :
    ∃ s₂ : OCache, (∀ cls, clsCount cls s₂ = 0) ∧ (z = (none, s₂) ∨
      ∃ l st S y, z.1 = some y ∧ (y, z.2) ∈ support (runO (Tw.out l st S) s₂)) := by
  unfold gameIO at hz
  simp only [runO_bind, runO_liftM, bind_map_left, mem_support_bind_iff] at hz
  obtain ⟨S, -, y₁, hy₁, hz⟩ := hz
  have h1 : ∀ cls, clsCount cls y₁.2 = 0 := fun cls =>
    Nat.le_zero.1 (clsCount_le_of_noDir cls (noDir_honQ _) hy₁)
  rw [udIdeal_eq, run'_bodyO, runO_bind, mem_support_bind_iff] at hz
  obtain ⟨w, hw, hz⟩ := hz
  have h2 : ∀ cls, clsCount cls w.2 = 0 := fun cls =>
    Nat.le_zero.1 ((clsCount_le_of_noDir cls (noDir_udGen S _ (fun _ => noDir_liftM _)
      (noDir_stage K S hp) _) hw).trans (h1 cls).le)
  refine ⟨w.2, h2, ?_⟩
  split at hz
  · rw [runO_map, support_map] at hz
    obtain ⟨u, hu, rfl⟩ := hz
    exact .inr ⟨_, _, _, u.1, rfl, hu⟩
  · simp only [runO, simulateQ_pure, StateT.run_pure, support_pure,
      Set.mem_singleton_iff] at hz
    exact .inl hz

end Log

end BonsaiProof.Compression
