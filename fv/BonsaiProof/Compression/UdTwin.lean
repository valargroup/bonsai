import BonsaiProof.Compression.UdGuard
import BonsaiProof.Compression.HopSeedBound

/-!
# SM-UD of F for an adversary with a compression oracle

An SM-UD adversary with a compression oracle (`UdAdvC`): its first stage queries the challenge
oracle, the collection oracle and the oracles of the proof, and its second stage is a program
over the oracles of the proof. For a table `g`, `UdAdvC.at g` is the SM-UD adversary that
answers the oracles of the proof by `g`.

- `stageU K S`, `bodyU K S Tw`: the experiment of SM-UD from the public seed as a program over
  `xuSpec K`: a challenge at an address of `K` is a challenge of
  `BonsaiProof/Compression/HopUd.lean`, a collection query of F at an address of `K` is a public
  evaluation, and every other collection query is an honest hash.
- `udGameR K Tw`, `udGameI K Tw`: the two ends, after an honest hash under the public seed.
- `safePtU_F`, `safePtU_H`, `safePtU_G`, `safe_bodyU`: the honest hashes of the experiment make
  no compression of the class, if those of the adversary make none.
- `prEvent_udGameR_le`, `prTrue_udGameR_le`: **the hop with a lazily sampled compression
  function**: `Pr[udGameR] ≤ Pr[udGameI] + classCount (udShape K) udGameI / 2^160`.
-/

open OracleSpec OracleComp ENNReal

namespace BonsaiProof.Compression

open BonsaiSpec BonsaiSpec.Scheme BonsaiSpec.Concrete.Blake2 BonsaiSpec.Security
  BonsaiSpec.Security.Compression BonsaiSpec.Security.Notions BonsaiProof.Scheme
  BonsaiProof.StandardModel BonsaiProof.ROM

/-! ## The roles outside the class -/

section Class

variable {K : Address → Prop}

theorem udShape_of_not_final {x : Input UInt32} (h : x.f = false) :
    udShape K (.blake2s x) = false := by
  rw [udShape]
  simp [h]

theorem udShape_of_counter_ne {x : Input UInt32} (h : x.t ≠ counter 106) :
    udShape K (.blake2s x) = false := by
  rw [udShape]
  simp [h]

theorem udShape_blake2b (y : Input UInt64) : udShape K (.blake2b y) = false := by
  rw [udShape]

/-- F at an address outside `K` makes no compression of the class. -/
theorem safePtU_F (S : Node) (A : Address) (X : Node) (hA : ¬ K A) :
    SafePt (udShape K) (Call.F S A X).point := by
  change AllQueriesSatisfy (tagged true ((Hashes.compression :
    Hashes (OracleComp Security.Compression.gameSpec)).F S A X)) _
  rw [F_compression]
  refine safe_two _ _ _ (udShape_of_not_final rfl) fun h => ?_
  rw [udShape]
  simp only [Bool.true_and, decide_true, decide_eq_false_iff_not]
  rintro ⟨A', X', hm⟩
  have hF := F_final_inj (S := S) hm
  injection hF with _ hA' _
  exact hA (hA' ▸ A'.2)

/-- H makes no compression of the class: its final compression has the counter 126. -/
theorem safePtU_H (S : Node) (A : Address) (L R : Node) :
    SafePt (udShape K) (Call.H S A L R).point := by
  change AllQueriesSatisfy (tagged true ((Hashes.compression :
    Hashes (OracleComp Security.Compression.gameSpec)).H S A L R)) _
  rw [H_compression]
  exact safe_two _ _ _ (udShape_of_not_final rfl) fun h => udShape_of_counter_ne counter_126_ne

/-- G makes no compression of the class: its final compression has the counter 66. -/
theorem safePtU_G (S : Node) (A : Address) (V : Node) (c : UInt32) :
    SafePt (udShape K) (Call.G S A V c).point := by
  change AllQueriesSatisfy (tagged true ((Hashes.compression :
    Hashes (OracleComp Security.Compression.gameSpec)).G S A V c)) _
  rw [G_compression]
  exact safe_two _ _ _ (udShape_of_not_final rfl) fun h => udShape_of_counter_ne counter_66_ne

theorem safeX_honQ {cls : Security.Compression.Query → Bool} {p : Point} (hp : SafePt cls p) :
    AllQueriesSatisfy (honQ p) (SafeX cls) := safe_honQ hp

/-- A program over the oracles of the proof whose honest hashes are at safe points, among the
challenges. -/
theorem allQueriesSatisfy_liftU {cls : Security.Compression.Query → Bool} {α : Type}
    {x : OracleComp xSpec α} (h : AllQueriesSatisfy x (SafeX cls)) :
    AllQueriesSatisfy (liftU K x) (SafeXU K cls) := by
  change AllQueriesSatisfy (liftM x : OracleComp (xuSpec K) α) _
  induction x using OracleComp.inductionOn with
  | pure a => exact allQueriesSatisfy_pure _ _
  | query_bind t k ih =>
    rw [allQueriesSatisfy_query_bind_iff] at h
    rw [liftM_bind]
    refine allQueriesSatisfy_bind ?_ fun u => ih u (h.2 u)
    change AllQueriesSatisfy (liftM ((xuSpec K).query (.inl t))) _
    exact (allQueriesSatisfy_query_iff _ _).2 fun p hp => h.1 p (Sum.inl.inj hp)

end Class

/-! ## Adversaries with a compression oracle -/

/-- The oracles of a first stage with a compression oracle: the oracles of the proof, the
challenge oracle and the collection oracle. -/
abbrev psSpec := xSpec + ((Address →ₒ Node) + (Notions.Query →ₒ Node))

/-- **An SM-UD adversary with a compression oracle.** -/
structure UdAdvC where
  State : Type
  pick : OracleComp psSpec State
  distinguish : List (Address × Node) → State → Node → OracleComp xSpec Bool

/-- An honest hash of a first stage is at a safe point. -/
def SafeP (cls : Security.Compression.Query → Bool) : psSpec.Domain → Prop :=
  fun t => ∀ p, t = .inl (.inr (.inl p)) → SafePt cls p

section Twin

variable (K : Address → Prop) [DecidablePred K]

variable {K} in
theorem not_of_kAddr_none {a : Address} (h : kAddr K a = none) : ¬ K a := fun hK => by
  simp only [kAddr, hK, ↓reduceDIte] at h
  cases h

/-- A challenge of the first stage: a challenge of the hop at an address of `K`. -/
def chalU (a : Address) : OracleComp (xuSpec K) Node :=
  match kAddr K a with
  | some A => liftM ((xuSpec K).query (.inr (.inl A)))
  | none => pure zeroNode

/-- A collection query of the first stage: a public evaluation for F at an address of `K`, and
an honest hash otherwise. -/
def evalU (S : Node) : Notions.Query → OracleComp (xuSpec K) Node
  | .F a x =>
    match kAddr K a with
    | some A => liftM ((xuSpec K).query (.inr (.inr (A, x))))
    | none => liftU K (hashesX.F S a x)
  | .G a V c => liftU K (hashesX.G S a V c)
  | .H a L R => liftU K (hashesX.H S a L R)
  | .T a X => liftU K (hashesX.T S a X)

/-- **The oracles of the first stage**, with the record of SM-UD. -/
def stageU (S : Node) : QueryImpl psSpec (StateT UdRec (OracleComp (xuSpec K))) :=
  ⟨fun t => match t with
    | .inl t => StateT.mk fun r => (fun u => (u, r)) <$> liftM ((xuSpec K).query (.inl t))
    | .inr (.inl a) => StateT.mk fun r =>
        (fun y : Node => (y, (r.1 ++ [(a, y)], r.2))) <$> chalU K a
    | .inr (.inr q) => StateT.mk fun r =>
        (fun y : Node => (y, (r.1, r.2 ++ [q.tweak]))) <$> evalU K S q⟩

/-- **The experiment of SM-UD from the public seed.** -/
def bodyU (S : Node) (Tw : UdAdvC) : OracleComp (xuSpec K) Bool := do
  let z ← (simulateQ (stageU K S) Tw.pick).run ([], [])
  let bit ← liftU K (Tw.distinguish z.2.1 z.1 S)
  pure (bit && Valid (tgTweaks z.2.1) z.2.2)

/-- **The real end**: the challenges are F of the values of a uniform table. -/
def udGameR (Tw : UdAdvC) : OracleComp xSpec Bool := do
  let S ← liftM ($ᵗ Node : ProbComp Node)
  let _ ← probe S
  let T ← liftM ($ᵗ (Address → Node) : ProbComp (Address → Node))
  (simulateQ (udReal K S T) (bodyU K S Tw)).run' fun _ => none

/-- **The ideal end**: the challenges are uniform nodes. -/
def udGameI (Tw : UdAdvC) : OracleComp xSpec Bool := do
  let S ← liftM ($ᵗ Node : ProbComp Node)
  let _ ← probe S
  (simulateQ (udIdeal K S) (bodyU K S Tw)).run' fun _ => none

/-! ## The honest hashes of the experiment -/

theorem safe_evalU (S : Node) (q : Notions.Query) :
    AllQueriesSatisfy (evalU K S q) (SafeXU K (udShape K)) := by
  cases q with
  | F a x =>
    cases hk : kAddr K a with
    | some A =>
      simp only [evalU, hk]
      exact (allQueriesSatisfy_query_iff _ _).2 fun p hp => by cases hp
    | none =>
      simp only [evalU, hk]
      exact allQueriesSatisfy_liftU (safeX_honQ (safePtU_F S a x (not_of_kAddr_none hk)))
  | G a V c => exact allQueriesSatisfy_liftU (safeX_honQ (safePtU_G S a V c))
  | H a L R => exact allQueriesSatisfy_liftU (safeX_honQ (safePtU_H S a L R))
  | T a X =>
    refine allQueriesSatisfy_liftU ((allQueriesSatisfy_map_iff _ _ _).2 (safeX_honQ ?_))
    exact safePt_blake2b udShape_blake2b _ fun _ _ h => by cases h

/-- **The honest hashes of the experiment make no compression of the class**, if those of the
adversary make none. -/
theorem safe_bodyU (S : Node) {Tw : UdAdvC} (hp : AllQueriesSatisfy Tw.pick (SafeP (udShape K)))
    (hd : ∀ l st, AllQueriesSatisfy (Tw.distinguish l st S) (SafeX (udShape K))) :
    AllQueriesSatisfy (bodyU K S Tw) (SafeXU K (udShape K)) := by
  unfold bodyU
  refine allQueriesSatisfy_bind (hp.simulateQ_run (fun t ht r => ?_) _) fun z =>
    allQueriesSatisfy_bind (allQueriesSatisfy_liftU (hd _ _)) fun _ =>
      allQueriesSatisfy_pure _ _
  rcases t with t | a | q
  · exact (allQueriesSatisfy_map_iff _ _ _).2
      ((allQueriesSatisfy_query_iff _ _).2 fun p hp' => ht p (congrArg Sum.inl (Sum.inl.inj hp')))
  · refine (allQueriesSatisfy_map_iff _ _ _).2 ?_
    cases hk : kAddr K a with
    | some A =>
      simp only [chalU, hk]
      exact (allQueriesSatisfy_query_iff _ _).2 fun p hp' => by cases hp'
    | none =>
      simp only [chalU, hk]
      exact allQueriesSatisfy_pure _ _
  · exact (allQueriesSatisfy_map_iff _ _ _).2 (safe_evalU K S q)

/-! ## The hop -/

omit [DecidablePred K] in
/-- After the honest hash under the public seed, the logged points of the class are compression
queries of the program: there is none. -/
theorem probe_logOutside (S : Node) {z : Node × OCache}
    (hz : z ∈ support (runO (probe S) OwnedCache.empty)) : LogOutside (udShape K) z.2 :=
  logOutside_runO (safeX_honQ (safePtU_H S _ _ _)) hz

/-- **The hop of SM-UD with a lazily sampled compression function**, for events of the output
and the logged compression queries of the program. -/
theorem prEvent_udGameR_le {Tw : UdAdvC} (hp : AllQueriesSatisfy Tw.pick (SafeP (udShape K)))
    (hd : ∀ l st S, AllQueriesSatisfy (Tw.distinguish l st S) (SafeX (udShape K)))
    (P : Bool × List (Bool × Security.Compression.Query) → Prop) :
    Pr{let z ← runO (udGameR K Tw) OwnedCache.empty}[P (z.1, (pF z.2).log)] ≤
      Pr{let z ← runO (udGameI K Tw) OwnedCache.empty}[P (z.1, (pF z.2).log)] +
        1 / 2 ^ 160 * ∑' z, Pr{let u ← runO (udGameI K Tw) OwnedCache.empty}[u = z] *
          ((pF z.2).log.countP fun e => udShape K e.2 : ℕ) := by
  simp only [udGameR, udGameI, runO_bind, runO_liftM, bind_map_left]
  refine prEvent_bind_le_add_tsum _ _ _ _ _ _ _ fun S _ => ?_
  refine prEvent_bind_le_add_tsum _ _ _ _ _ _ _ fun z₁ hz₁ => ?_
  obtain ⟨⟨cv, hcv⟩, hcov⟩ := probe_spec S hz₁
  exact prEvent_udReal_le S (bodyU K S Tw) (safe_bodyU K S hp fun l st => hd l st S) hcv hcov
    (probe_logOutside K S hz₁) P

/-- **The hop of SM-UD with a lazily sampled compression function.** The real end returns `true`
with at most the probability of the ideal end, plus `2^-160` times the class count of the ideal
end. -/
theorem prTrue_udGameR_le {Tw : UdAdvC} (hp : AllQueriesSatisfy Tw.pick (SafeP (udShape K)))
    (hd : ∀ l st S, AllQueriesSatisfy (Tw.distinguish l st S) (SafeX (udShape K))) :
    prTrue ((simulateQ implR (udGameR K Tw)).run' ∅) ≤
      prTrue ((simulateQ implR (udGameI K Tw)).run' ∅) +
        1 / 2 ^ 160 * classCount (udShape K) (udGameI K Tw) := by
  have hcount : classCount (udShape K) (udGameI K Tw) =
      ∑' z, Pr{let u ← runO (udGameI K Tw) OwnedCache.empty}[u = z] *
        (((pF z.2).log.countP fun e => udShape K e.2 : ℕ) : ℝ≥0∞) :=
    tsum_congr fun z => by rw [freshClassCount_pF]
  rw [prTrue, prTrue, prEvent_implR_eq, prEvent_implR_eq, hcount]
  exact prEvent_udGameR_le K hp hd fun y => y.1 = true

end Twin

/-! ## Under a table -/

/-- Three handlers in a row, the first two with a state, as one handler with the two states. -/
def flat3 {ι₁ ι₂ ι₃ : Type} {spec₁ : OracleSpec ι₁} {spec₂ : OracleSpec ι₂}
    {spec₃ : OracleSpec ι₃} {σ₁ σ₂ : Type}
    (h₁ : QueryImpl spec₁ (StateT σ₁ (OracleComp spec₂)))
    (h₂ : QueryImpl spec₂ (StateT σ₂ (OracleComp spec₃))) (h₃ : QueryImpl spec₃ ProbComp) :
    QueryImpl spec₁ (StateT (σ₁ × σ₂) ProbComp) :=
  ⟨fun t => StateT.mk fun s => (fun z => (z.1.1, (z.1.2, z.2))) <$>
    simulateQ h₃ ((simulateQ h₂ ((h₁ t).run s.1)).run s.2)⟩

theorem run_flat3 {ι₁ ι₂ ι₃ : Type} {spec₁ : OracleSpec ι₁} {spec₂ : OracleSpec ι₂}
    {spec₃ : OracleSpec ι₃} {σ₁ σ₂ α : Type}
    (h₁ : QueryImpl spec₁ (StateT σ₁ (OracleComp spec₂)))
    (h₂ : QueryImpl spec₂ (StateT σ₂ (OracleComp spec₃))) (h₃ : QueryImpl spec₃ ProbComp)
    (oa : OracleComp spec₁ α) (s₁ : σ₁) (s₂ : σ₂) :
    simulateQ h₃ ((simulateQ h₂ ((simulateQ h₁ oa).run s₁)).run s₂) =
      (fun z => ((z.1, z.2.1), z.2.2)) <$> (simulateQ (flat3 h₁ h₂ h₃) oa).run (s₁, s₂) := by
  induction oa using OracleComp.inductionOn generalizing s₁ s₂ with
  | pure a => simp
  | query_bind t k ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, map_bind]
    change _ = ((fun z => (z.1.1, (z.1.2, z.2))) <$>
      simulateQ h₃ ((simulateQ h₂ ((h₁ t).run s₁)).run s₂)) >>= _
    rw [bind_map_left]
    exact bind_congr fun z => ih z.1.1 z.1.2 z.2

/-- The oracles of a first stage with the oracles of the proof answered by the table `g`. -/
def atImpl (g : Table) : QueryImpl psSpec (OracleComp udStage) :=
  ⟨fun t => match t with
    | .inl t => liftM (evalAt g t)
    | .inr (.inl a) => liftM (udStage.query (.inr (.inl a)))
    | .inr (.inr q) => liftM (udStage.query (.inr (.inr q)))⟩

/-- **The SM-UD adversary for the table `g`.** -/
def UdAdvC.at (Tw : UdAdvC) (g : Table) : UdAdversary Node Notions.Query Address Node where
  State := Tw.State
  pick := simulateQ (atImpl g) Tw.pick
  distinguish l st S := simulateQ (evalAt g) (Tw.distinguish l st S)

/-- An honest hash under a table. -/
theorem simulateQ_evalAt_hashesX (g : Table) (p : Point) :
    simulateQ (evalAt g) (hashesX.query p) = (pure ((hashesAt g).query p).run : ProbComp _) :=
  congrArg (fun Hm : Hashes ProbComp => Hm.query p) (map_hashesX g)

section Table

variable (K : Address → Prop) [DecidablePred K] (g : Table) (S : Node)

/-- An end of the hop with the answer `ansX` to a challenge at an unmarked address. -/
def udGen (ansX : KAddr K → OracleComp xSpec Node) : QueryImpl (xuSpec K) (MU K) :=
  ⟨fun t => match t with
    | .inl t => StateT.mk fun m => (fun a => (a, m)) <$> liftM (xSpec.query t)
    | .inr (.inl A) => StateT.mk fun m =>
        if m A = none then (fun y => (y, Function.update m A (some true))) <$> ansX A
        else pure (junkN, m)
    | .inr (.inr q) => pubU K S q⟩

omit [DecidablePred K] in
theorem udReal_eq (T : Address → Node) :
    udReal K S T = udGen K S fun A => hashesX.F S A.1 (T A.1) := rfl

omit [DecidablePred K] in
theorem udIdeal_eq :
    udIdeal K S = udGen K S fun _ => (liftM ($ᵗ Node : ProbComp Node) : OracleComp xSpec Node) :=
  rfl

variable {K}

omit [DecidablePred K] in
theorem run_simulateQ_udGen_liftU (ansX : KAddr K → OracleComp xSpec Node) {α : Type}
    (x : OracleComp xSpec α) (m : Marks (KAddr K)) :
    (simulateQ (udGen K S ansX) (liftU K x)).run m = (fun u => (u, m)) <$> x := by
  change (simulateQ (udGen K S ansX) (liftM x : OracleComp (xuSpec K) α)).run m = _
  induction x using OracleComp.inductionOn generalizing m with
  | pure a => simp
  | query_bind t k ih =>
    rw [liftM_bind, simulateQ_bind, StateT.run_bind, map_bind]
    change (simulateQ (udGen K S ansX) (liftM ((xuSpec K).query (.inl t)))).run m >>= _ = _
    rw [simulateQ_spec_query]
    change ((fun a => (a, m)) <$> liftM (xSpec.query t)) >>= _ = _
    rw [bind_map_left]
    exact bind_congr fun u => ih u m

theorem run_simulateQ_gStage_liftM (H : Hashes Id) (ans : KAddr K → ProbComp Node)
    (out : Address → ProbComp Node) {α : Type} (p : ProbComp α) (s : GuardState K) :
    (simulateQ (gStage H K S ans out) (liftM p : OracleComp udStage α)).run s =
      (fun u => (u, s)) <$> p := by
  induction p using OracleComp.inductionOn generalizing s with
  | pure a => simp
  | query_bind n k ih =>
    rw [liftM_bind, simulateQ_bind, StateT.run_bind, map_bind]
    change (simulateQ (gStage H K S ans out) (liftM (udStage.query (.inl n)))).run s >>= _ = _
    rw [simulateQ_spec_query]
    change ((fun u => (u, s)) <$> (liftM (unifSpec.query n) : ProbComp _)) >>= _ = _
    rw [bind_map_left]
    exact bind_congr fun u => ih u s

/-- **One query of the first stage under a table**: the oracles of the first stage, an end of the
hop and the table are the guarded oracles of the standard model. -/
theorem flat_stage (ansX : KAddr K → OracleComp xSpec Node) (t : psSpec.Domain)
    (s : GuardState K) :
    (flat3 (stageU K S) (udGen K S ansX) (evalAt g) t).run s =
      (simulateQ (gStage (hashesAt g) K S (fun A => simulateQ (evalAt g) (ansX A))
        fun _ => pure zeroNode) (atImpl g t)).run s := by
  change (fun z => (z.1.1, (z.1.2, z.2))) <$> simulateQ (evalAt g)
    ((simulateQ (udGen K S ansX) ((stageU K S t).run s.1)).run s.2) = _
  rcases t with t | a | q
  · change (fun z => (z.1.1, (z.1.2, z.2))) <$> simulateQ (evalAt g)
      ((simulateQ (udGen K S ansX) ((fun u => (u, s.1)) <$>
        liftM ((xuSpec K).query (.inl t)))).run s.2) =
      (simulateQ (gStage (hashesAt g) K S _ _) (liftM (evalAt g t))).run s
    rw [run_simulateQ_gStage_liftM, simulateQ_map, simulateQ_spec_query, StateT.run_map]
    change (fun z => (z.1.1, (z.1.2, z.2))) <$> simulateQ (evalAt g)
      ((fun z => ((z.1, s.1), z.2)) <$> (fun a => (a, s.2)) <$> liftM (xSpec.query t)) = _
    rw [simulateQ_map, simulateQ_map, simulateQ_spec_query]
    simp only [Functor.map_map]
  · change (fun z => (z.1.1, (z.1.2, z.2))) <$> simulateQ (evalAt g)
      ((simulateQ (udGen K S ansX) ((fun y : Node => (y, (s.1.1 ++ [(a, y)], s.1.2))) <$>
        chalU K a)).run s.2) =
      (simulateQ (gStage (hashesAt g) K S _ _) (liftM (udStage.query (.inr (.inl a))))).run s
    rw [simulateQ_spec_query, gStage_chal, simulateQ_map, StateT.run_map]
    unfold gChal chalU
    cases hk : kAddr K a with
    | none => simp
    | some A =>
      simp only [simulateQ_spec_query]
      change (fun z => (z.1.1, (z.1.2, z.2))) <$> simulateQ (evalAt g)
        ((fun z : Node × Marks (KAddr K) => ((z.1, (s.1.1 ++ [(a, z.1)], s.1.2)), z.2)) <$>
          (if s.2 A = none then (fun y => (y, Function.update s.2 A (some true))) <$> ansX A
            else pure (junkN, s.2))) = _
      by_cases hm : s.2 A = none
      · simp [hm, Functor.map_map]
      · simp [hm]
  · change (fun z => (z.1.1, (z.1.2, z.2))) <$> simulateQ (evalAt g)
      ((simulateQ (udGen K S ansX) ((fun y : Node => (y, (s.1.1, s.1.2 ++ [q.tweak]))) <$>
        evalU K S q)).run s.2) =
      (simulateQ (gStage (hashesAt g) K S _ _) (liftM (udStage.query (.inr (.inr q))))).run s
    rw [simulateQ_spec_query, gStage_coll, simulateQ_map, StateT.run_map]
    have hlift : ∀ (y : OracleComp xSpec Node) (v : Node),
        simulateQ (evalAt g) y = pure v → kOf K q = none → Notions.Query.eval (hashesAt g) S q = v →
        (fun z => (z.1.1, (z.1.2, z.2))) <$> simulateQ (evalAt g)
          ((fun z : Node × Marks (KAddr K) => ((z.1, (s.1.1, s.1.2 ++ [q.tweak])), z.2)) <$>
            (simulateQ (udGen K S ansX) (liftU K y)).run s.2) =
          (gColl (hashesAt g) K S q).run s := fun y v hy hk hv => by
      rw [run_simulateQ_udGen_liftU]
      simp [gColl, hk, hv, hy, Functor.map_map]
    cases q with
    | F a x =>
      cases hk : kAddr K a with
      | none =>
        simp only [evalU, hk]
        exact hlift _ _ (simulateQ_evalAt_hashesX g _) hk rfl
      | some A =>
        obtain rfl := kAddr_some hk
        simp only [evalU, hk, simulateQ_spec_query]
        change (fun z => (z.1.1, (z.1.2, z.2))) <$> simulateQ (evalAt g)
          ((fun z : Node × Marks (KAddr K) =>
            ((z.1, (s.1.1, s.1.2 ++ [(Notions.Query.F A.1 x).tweak])), z.2)) <$>
              (if s.2 A = some true then pure (junkN, s.2)
                else (fun y => (y, Function.update s.2 A (some false))) <$>
                  hashesX.F S A.1 x)) = _
        have hF : simulateQ (evalAt g) (hashesX.F S A.1 x) =
            pure ((hashesAt g).F S A.1 x).run := simulateQ_evalAt_hashesX g _
        have hk' : kOf K (Notions.Query.F A.1 x) = some A := hk
        by_cases hm : s.2 A = some true
        · simp [gColl, hk', hm]
        · simp [gColl, hk', hm, hF, Functor.map_map, Notions.Query.eval]
    | G a V c => exact hlift _ _ (simulateQ_evalAt_hashesX g _) rfl rfl
    | H a L R => exact hlift _ _ (simulateQ_evalAt_hashesX g _) rfl rfl
    | T a X =>
      refine hlift _ _ ?_ rfl rfl
      have h := map_T (simulateQ' (evalAt g)) hashesX S a X
      rw [map_hashesX] at h
      exact h

/-- **The first stage under a table.** -/
theorem simulateQ_evalAt_stage (ansX : KAddr K → OracleComp xSpec Node) {α : Type}
    (oa : OracleComp psSpec α) (r : UdRec) (m : Marks (KAddr K)) :
    simulateQ (evalAt g) ((simulateQ (udGen K S ansX) ((simulateQ (stageU K S) oa).run r)).run m) =
      (fun z => ((z.1, z.2.1), z.2.2)) <$>
        (simulateQ (gStage (hashesAt g) K S (fun A => simulateQ (evalAt g) (ansX A))
          fun _ => pure zeroNode) (simulateQ (atImpl g) oa)).run (r, m) := by
  rw [run_flat3, ← QueryImpl.simulateQ_compose]
  refine congrArg (fun impl : QueryImpl psSpec (StateT (GuardState K) ProbComp) =>
    (fun z => ((z.1, z.2.1), z.2.2)) <$> (simulateQ impl oa).run (r, m)) ?_
  ext t : 1
  exact StateT.ext fun s => flat_stage g S ansX t s

/-- The challenges of a first stage with a compression oracle are at addresses of `K`. -/
def InKp (K : Address → Prop) : psSpec.Domain → Prop := fun t => ∀ a, t = .inr (.inl a) → K a

omit [DecidablePred K] in
theorem at_pick_inK {Tw : UdAdvC} (hK : AllQueriesSatisfy Tw.pick (InKp K)) :
    AllQueriesSatisfy (Tw.at g).pick (InK K) := by
  refine hK.simulateQ fun t ht => ?_
  rcases t with t | a | q
  · change AllQueriesSatisfy (liftM (evalAt g t) : OracleComp udStage _) _
    generalize evalAt g t = p
    induction p using OracleComp.inductionOn with
    | pure a => exact allQueriesSatisfy_pure _ _
    | query_bind n k ih =>
      rw [liftM_bind]
      refine allQueriesSatisfy_bind ?_ ih
      change AllQueriesSatisfy (liftM (udStage.query (.inl n))) _
      exact (allQueriesSatisfy_query_iff _ _).2 fun a h => by cases h
  · exact (allQueriesSatisfy_query_iff _ _).2 fun a' h => by
      cases h
      exact ht a rfl
  · exact (allQueriesSatisfy_query_iff _ _).2 fun a' h => by cases h

/-- **The experiment from the public seed under a table.** -/
theorem simulateQ_evalAt_bodyU (ansX : KAddr K → OracleComp xSpec Node) (Tw : UdAdvC) :
    simulateQ (evalAt g) ((simulateQ (udGen K S ansX) (bodyU K S Tw)).run' fun _ => none) =
      (simulateQ (gStage (hashesAt g) K S (fun A => simulateQ (evalAt g) (ansX A))
        fun _ => pure zeroNode) (Tw.at g).pick).run (([], []), fun _ => none) >>= fun z =>
          (Tw.at g).distinguish z.2.1.1 z.1 S >>= fun bit =>
            pure (bit && Valid (tgTweaks z.2.1.1) z.2.1.2) := by
  have h1 : (simulateQ (udGen K S ansX) (bodyU K S Tw)).run' (fun _ => none) =
      (simulateQ (udGen K S ansX) ((simulateQ (stageU K S) Tw.pick).run ([], []))).run
        (fun _ => none) >>= fun w =>
          (fun bit => bit && Valid (tgTweaks w.1.2.1) w.1.2.2) <$>
            Tw.distinguish w.1.2.1 w.1.1 S := by
    unfold bodyU
    rw [StateT.run'_eq, simulateQ_bind, StateT.run_bind, map_bind]
    refine bind_congr fun w => ?_
    rw [simulateQ_bind, StateT.run_bind, run_simulateQ_udGen_liftU, bind_map_left, map_bind]
    simp only [simulateQ_pure, StateT.run_pure, map_pure, bind_pure_comp]
  rw [h1, simulateQ_bind, simulateQ_evalAt_stage, bind_map_left]
  refine bind_congr fun z => ?_
  simp only [simulateQ_map, UdAdvC.at, bind_pure_comp]

/-- **Under a table, the ideal end is the ideal world of SM-UD** for the adversary of the
table. -/
theorem prTrue_evalAt_udGameI (Tw : UdAdvC) (hK : AllQueriesSatisfy Tw.pick (InKp K)) :
    prTrue (simulateQ (evalAt g) (udGameI K Tw)) =
      prTrue (smUd (collection (hashesAt g)) (memberF (hashesAt g)) false (Tw.at g)) := by
  rw [prTrue, prTrue, prTrue_smUd_eq_guardExp (K := K) _ _ _ (at_pick_inK g hK)]
  unfold udGameI guardRun
  simp only [simulateQ_bind, simulateQ_evalAt_liftM, simulateQ_evalAt_probe, pure_bind,
    udIdeal_eq, simulateQ_evalAt_bodyU]
  rfl

/-- **Under a table, the real end is the real world of SM-UD** for the adversary of the
table. -/
theorem prTrue_evalAt_udGameR (Tw : UdAdvC) (hK : AllQueriesSatisfy Tw.pick (InKp K)) :
    prTrue (simulateQ (evalAt g) (udGameR K Tw)) =
      prTrue (smUd (collection (hashesAt g)) (memberF (hashesAt g)) true (Tw.at g)) := by
  rw [prTrue, prTrue, prTrue_smUd_eq_guardExp (K := K) _ _ _ (at_pick_inK g hK)]
  unfold udGameR guardRun
  simp only [simulateQ_bind, simulateQ_evalAt_liftM, simulateQ_evalAt_probe, pure_bind,
    udReal_eq, simulateQ_evalAt_bodyU]
  refine EvalDistEq.prEvent_eq (EvalDistEq.bind_right _ fun S => ?_) _
  have h := gFresh_evalDistEq_table (K := K) (hashesAt g) S
    (fun z : (Tw.at g).State × GuardState K =>
      (Tw.at g).distinguish z.2.1.1 z.1 S >>= fun bit =>
        (pure (bit && Valid (tgTweaks z.2.1.1) z.2.1.2) : ProbComp Bool))
    (Tw.at g).pick (([], []), fun _ => none)
  refine EvalDistEq.trans ?_ h.symm
  refine EvalDistEq.bind_right _ fun T => ?_
  have e : (fun A : KAddr K => simulateQ (evalAt g) (hashesX.F S A.1 (T A.1))) =
      fun A : KAddr K => (pure ((hashesAt g).F S A.1 (T A.1)).run : ProbComp Node) :=
    funext fun A => simulateQ_evalAt_hashesX g _
  rw [e]
  exact EvalDistEq.rfl

end Table

/-! ## The hop for the averages -/

/-- **SM-UD of F in the compression model.** For an adversary with a compression oracle whose
challenges are at addresses of `K` and whose honest hashes make no compression of the class, the
average of the real world over the tables is at most the average of the ideal world, plus
`2^-160` times the class count of the ideal end. -/
theorem ud_hop (K : Address → Prop) [DecidablePred K] (Tw : UdAdvC)
    (hK : AllQueriesSatisfy Tw.pick (InKp K))
    (hp : AllQueriesSatisfy Tw.pick (SafeP (udShape K)))
    (hd : ∀ l st S, AllQueriesSatisfy (Tw.distinguish l st S) (SafeX (udShape K))) :
    avg (fun g => prTrue (smUd (collection (hashesAt g)) (memberF (hashesAt g)) true
        (Tw.at g))) ≤
      avg (fun g => prTrue (smUd (collection (hashesAt g)) (memberF (hashesAt g)) false
        (Tw.at g))) + 1 / 2 ^ 160 * classCount (udShape K) (udGameI K Tw) := by
  have eR : avg (fun g => prTrue (smUd (collection (hashesAt g)) (memberF (hashesAt g)) true
      (Tw.at g))) = prTrue ((simulateQ implR (udGameR K Tw)).run' ∅) := by
    rw [prTrue, ← avg_evalAt]
    exact avg_congr fun g => (prTrue_evalAt_udGameR g Tw hK).symm
  have eI : avg (fun g => prTrue (smUd (collection (hashesAt g)) (memberF (hashesAt g)) false
      (Tw.at g))) = prTrue ((simulateQ implR (udGameI K Tw)).run' ∅) := by
    rw [prTrue, ← avg_evalAt]
    exact avg_congr fun g => (prTrue_evalAt_udGameI g Tw hK).symm
  rw [eR, eI]
  exact prTrue_udGameR_le K hp hd

/-! ## The chain addresses of a step -/

/-- The chain addresses of step `k`: the challenge addresses of hybrid `k`. -/
def stepK (k : ℕ) (a : Address) : Prop := a.type = .chain ∧ a.c = k.toUInt32

instance (k : ℕ) : DecidablePred (stepK k) := fun a =>
  inferInstanceAs (Decidable (a.type = .chain ∧ a.c = k.toUInt32))

theorem stepK_chainStep (p : Position) (c k : ℕ) : stepK k (p.chainStep c k) := ⟨rfl, rfl⟩

/-- **The classes of the hops of different steps are disjoint.** -/
theorem udShape_stepK_disjoint {k k' : ℕ} (hk : k < 2 ^ 32) (hk' : k' < 2 ^ 32) (hne : k ≠ k')
    (x : Security.Compression.Query) (h : udShape (stepK k) x = true) :
    udShape (stepK k') x = false := by
  cases x with
  | blake2b y => exact udShape_blake2b y
  | blake2s y =>
    rw [udShape] at h ⊢
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨-, A, X, hm⟩ := h
    simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
    refine .inr ?_
    rintro ⟨A', X', hm'⟩
    have hF := F_final_inj (S := zeroNode) (hm.symm.trans hm')
    injection hF with _ hA _
    have hc : k.toUInt32 = k'.toUInt32 := by rw [← A.2.2, ← A'.2.2, hA]
    have := congrArg UInt32.toNat hc
    simp only [Nat.toUInt32_eq, UInt32.toNat_ofNat'] at this
    omega

end BonsaiProof.Compression
