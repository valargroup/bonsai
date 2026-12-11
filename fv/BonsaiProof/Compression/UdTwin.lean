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

end BonsaiProof.Compression
