import BonsaiProof.Compression.WotsSafe
import BonsaiProof.Compression.UdOut
import BonsaiProof.Compression.Recorded

/-!
# The class counts of the hybrids of SM-UD

The bound of the hop of hybrid `k` is `2^-160` times a class count in its ideal end, which is the
game of hybrid `k + 1`. The six hops and the terms of the last hybrid share the cost of the
adversary only if their classes are counted in one game. This file moves the count of a class
from hybrid `k + 1` to hybrid `k + 2`, at the cost of the hop between them.

The ideal end of hop `k` and the real end of hop `k + 1` are two programs for one game. Their
class counts are compared through what the second stage returns: it records its compression
queries (`recd`), and under every table both ends are the game of hybrid `k + 1` with that second
stage (`prEvent_smUd_udRed_fin`). The second stage runs only after a first stage that is valid in
the game of D2 (`gvU`), and in the experiment only after a first stage that is valid in SM-UD
(`bodyO`), so an invalid first stage costs nothing in either count.

- `Natural.fst_run_logging`, `isQueryBoundP_udDist`: the second stage makes at most as many
  compression queries as the adversary costs.
- `gvU`, `udOut`, `udTwO`: the adversary with the recorded second stage.
- `smUd_congr_dist`, `hybFin`, `prTrue_smUd_udTwO`, `prTrue_smUd_fst`: under a table.
- `outI`, `outR`, `cntO`, `udErr`, `udCount`: the two ends with a lazily sampled compression
  function, the bound of a hop and the count of a class in a hybrid.
- `prEvent_outI_eq_outR`: the ideal end of hop `k` is the real end of hop `k + 1`.
- `prEvent_outR_le`: the hop for every event of the recorded second stage.
- `classCount_gameIO_le`, `udErr_le_udCount`, `udCount_le_succ`, `udCount_le_add`: the transfer.
- `hop_ud_rec`: **`Hops.ud k` with the bound `udErr`.**
- `sum_udCount_le`: classes share the cost of the adversary in one hybrid.
- `sum_udErr_le`: **the six hops bound themselves**, `X ≤ a + 5 t X`.
-/

open OracleSpec OracleComp ENNReal

namespace BonsaiProof.Compression

open BonsaiSpec BonsaiSpec.Scheme BonsaiSpec.Security BonsaiSpec.Security.Notions
  BonsaiProof.Scheme BonsaiProof.Generic BonsaiProof.Generic.Wots BonsaiProof.StandardModel
  BonsaiProof.StandardModel.Collection BonsaiProof.StandardModel.Wots BonsaiProof.ROM

/- Unfolding the first stage of `redWots` evaluates the sampler of a table of all addresses. -/
attribute [local irreducible] Wots.choose

/-! ## The compression queries of the second stage -/

section Logging

variable {m : Type → Type} [Monad m] [LawfulMonad m]

/-- The logged run of a program over the hash oracles returns the value of its run. -/
theorem fst_run_simulateQ_logging (Hm : Hashes m) {α : Type}
    (P : OracleComp Oracle.hashSpec α) (log : Array Scheme.Query) :
    Prod.fst <$> (simulateQ (⟨fun p => Hm.logging.query p⟩ :
      QueryImpl Oracle.hashSpec (StateT (Array Scheme.Query) m)) P).run log =
      simulateQ (⟨fun p => Hm.query p⟩ : QueryImpl Oracle.hashSpec m) P := by
  induction P using OracleComp.inductionOn generalizing log with
  | pure a => simp
  | query_bind t k ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, map_bind]
    change (Hm.logging.query t).run log >>= _ = Hm.query t >>= _
    rw [logging_run, bind_assoc]
    simp only [pure_bind]
    exact bind_congr fun u => ih u _

/-- **The logged run of a function of the specification returns its value**, in every monad. -/
theorem Natural.fst_run_logging {α : Type}
    {g : (m : Type → Type) → [Monad m] → Hashes m → m α} (hg : Natural g) (Hm : Hashes m)
    (log : Array Scheme.Query) :
    Prod.fst <$> (g (StateT (Array Scheme.Query) m) Hm.logging).run log = g m Hm := by
  have e1 := hg.simulateQ_oracle_hash (n := m) ⟨fun p => Hm.query p⟩
  have e2 := hg.simulateQ_oracle_hash (n := StateT (Array Scheme.Query) m)
    ⟨fun p => Hm.logging.query p⟩
  have e1' : Hashes.ofImpl (⟨fun p => Hm.query p⟩ : QueryImpl Oracle.hashSpec m) = Hm := rfl
  have e2' : Hashes.ofImpl (⟨fun p => Hm.logging.query p⟩ :
      QueryImpl Oracle.hashSpec (StateT (Array Scheme.Query) m)) = Hm.logging := rfl
  rw [e1'] at e1
  rw [e2'] at e2
  rw [← e1, ← e2]
  exact fst_run_simulateQ_logging Hm _ log

end Logging

theorem okRoles_true (S : Node) : OkRoles (fun _ => True) S :=
  ⟨fun _ _ _ => trivial, fun _ _ _ => trivial, fun _ _ _ => trivial, fun _ _ => trivial⟩

/-- **The compression queries of the second stage** are at most the cost of the adversary. -/
theorem isQueryBoundP_udDist {A : Security.Compression.Adversary} {q qs : ℕ}
    (hA : A.QueryBound q qs) (mode : Mode) (l : List (Address × Node)) (st : UdSt) (S : Node) :
    IsQueryBoundP (udDist mode A l st S) (isDirect · = true) q := by
  rw [← direct_iff]
  unfold udDist
  refine direct.zero_bind (direct.rootX (fun p _ => direct_hashesX p) mode S st.1.1
    (okRoles_true S)) fun root => ?_
  let b := direct.stateT prfSpec.QueryCache
  have hC : (@Hashes.compression (StateT prfSpec.QueryCache (OracleComp xSpec)) _
      ⟨fun x => (liftM (compX x) : StateT prfSpec.QueryCache (OracleComp xSpec) _)⟩) =
      hashesC.map (MonadHom.ofLift (OracleComp xSpec)
        (StateT prfSpec.QueryCache (OracleComp xSpec))) :=
    (compression_map _ ⟨fun x => compX x⟩ _ fun _ => rfl).symm
  have h := b.forgeVerify ⟨fun t => liftM (unifX t)⟩ ⟨fun x => liftM (compX x)⟩
    (sgnX mode S st.1.1 root) (fun t => direct.stateT_liftM (direct_unifX t))
    (fun x => direct.stateT_liftM (direct_compX x))
    (fun M => direct.sgnX (fun p _ => direct_hashesX p) (fun x => direct_liftM x) mode S st.1.1
      root M (okRoles_true S))
    (hA.comp (keyOf (seeds0 mode S) root).publicKey.encode)
    (fun z v => (z, v)) ∅
  rw [hC] at h
  simp only [← map_verifyMsg, StateT.run_bind, StateT.run_map] at h
  rw [direct_iff] at h ⊢
  rw [← isQueryBoundP_map_iff _ (fun _ => ()) _, map_bind] at h ⊢
  refine IsQueryBoundP.bind_mono_right h fun z _ k hk => ?_
  rw [isQueryBoundP_map_iff] at hk ⊢
  rw [isQueryBoundP_map_iff] at hk
  change IsQueryBoundP ((liftM (verifyMsg hashesC (keyOf (seeds0 mode S) root).publicKey.encode
    z.1.1.1 z.1.1.2) : StateT prfSpec.QueryCache (OracleComp xSpec) Bool).run z.2) _ k at hk
  rw [StateT.run_liftM, bind_pure_comp, isQueryBoundP_map_iff, ← Natural.fst_run_logging
    (g := fun _ _ H => verifyMsg H (keyOf (seeds0 mode S) root).publicKey.encode z.1.1.1 z.1.1.2)
    ⟨fun F H => map_verifyMsg F H _ _ _⟩ hashesC #[], isQueryBoundP_map_iff] at hk
  rw [bind_pure_comp, isQueryBoundP_map_iff]
  exact hk

/-! ## The adversary with the recorded second stage -/

/-- The condition of D2 on a first stage does not depend on the hash family. -/
theorem gameValid_congr (H H' : Hashes Id) (s : List TwEntry) (c : List Tweak) :
    (wots H').GameValid s c = (wots H).GameValid s c := rfl

/-- Whether a first stage is valid in the game of D2. -/
noncomputable def gvU (st : UdSt) : Bool := (wots hash₀).GameValid st.2.1 st.2.2

/-- The bit of a second stage and its compression queries. -/
abbrev RecOut := Bool × List Security.Compression.Query

/-- **The second stage with its recorded compression queries.** It runs only after a first stage
that is valid in the game of D2. -/
noncomputable def udOut (mode : Mode) (A : Security.Compression.Adversary)
    (l : List (Address × Node)) (st : UdSt) (S : Node) : OracleComp xSpec RecOut :=
  if gvU st = true then recd (udDist mode A l st S) else pure (false, [])

/-- **The SM-UD adversary of hybrid `k` with the recorded second stage.** -/
noncomputable def udTwO (k : ℕ) (mode : Mode) (A : Security.Compression.Adversary) :
    UdAdvO RecOut :=
  ⟨UdSt, simulateQ embP (udPick₀ k mode), udOut mode A⟩

theorem udDist_nil (mode : Mode) (A : Security.Compression.Adversary)
    (l : List (Address × Node)) (st : UdSt) (S : Node) :
    udDist mode A l st S = udDist mode A [] st S := by
  unfold udDist
  rfl

theorem safe_udOut {cls : Security.Compression.Query → Bool} (mode : Mode)
    (A : Security.Compression.Adversary) (l : List (Address × Node)) (st : UdSt) (S : Node)
    (h : SafeRoles cls S) : AllQueriesSatisfy (udOut mode A l st S) (SafeX cls) := by
  unfold udOut
  split
  · exact allQ_run_recImpl (safe_udDist mode A l st S h) []
  · exact allQueriesSatisfy_pure _ _

/-! ## Under a table: the game of a hybrid with any second stage -/

/-- Two SM-UD adversaries with one first stage and second stages that are equal in distribution
have the same experiment, in distribution. -/
theorem smUd_congr_dist (H : Hashes Id) (real : Bool) {St : Type}
    (pick : OracleComp udStage St) (d d' : List (Address × Node) → St → Node → ProbComp Bool)
    (h : ∀ l st p, d l st p =ᵈ d' l st p) :
    smUd (collection H) (memberF H) real ⟨St, pick, d⟩ =ᵈ
      smUd (collection H) (memberF H) real ⟨St, pick, d'⟩ := by
  unfold smUd
  refine EvalDistEq.bind_right _ fun p => EvalDistEq.bind_right _ fun z => ?_
  obtain ⟨st, tg, co⟩ := z
  exact (h _ _ _).bind_left _

/-- The game of hybrid `h` at the hash family of a table, with the second stage `fin` after the
first stage of the adversary of T6-B. -/
noncomputable def hybFin (g : Table) (mode : Mode) (A : Security.Compression.Adversary) (h : ℕ)
    (fin : UdSt → Node → ProbComp Bool) : ProbComp Bool := do
  let p ← $ᵗ Node
  let w ← (simulateQ (stageOracles ((wots (hashesAt g)).signOracle (startAt h) p)
    (wots (hashesAt g)).coll p) (wotsAdv mode A g).choose).run ([], [])
  fin w p >>= fun b => pure (b && (wots (hashesAt g)).GameValid w.2.1 w.2.2)

/-- **Under a table, the SM-UD experiment of the adversary with a function of the recorded
second stage is the game of a hybrid with that function**: of hybrid `k` in the real world and
of hybrid `k + 1` in the ideal world. -/
theorem prTrue_smUd_udTwO (g : Table) (k : ℕ) (real : Bool) (mode : Mode)
    (A : Security.Compression.Adversary) (E : RecOut → Bool) (hE : E (false, []) = false) :
    prTrue (smUd (collection (hashesAt g)) (memberF (hashesAt g)) real
        (((udTwO k mode A).map E).toC.at g)) =
      prTrue (hybFin g mode A (if real then k else k + 1) fun st S =>
        E <$> simulateQ (evalAt g) (recd (udDist mode A [] st S))) := by
  have hfin := prEvent_smUd_udRed_fin (wots (hashesAt g)) (wots_lawful _) k real (wotsAdv mode A g)
    (fun st S => E <$> simulateQ (evalAt g) (recd (udDist mode A [] st S)))
  have hp : simulateQ (atImpl g) (simulateQ embP (udPick₀ k mode)) =
      ((wots (hashesAt g)).udRed k (wotsAdv mode A g)).pick :=
    (simulateQ_atImpl_embP g _).trans (udRed_pick (hashesAt g) k mode (stdAdv g A)).symm
  have h : ∀ (p p' : OracleComp udStage UdSt)
      (d : List (Address × Node) → UdSt → Node → ProbComp Bool), p = p' →
      (⟨UdSt, p, d⟩ : UdAdversary Node Notions.Query Address Node) = ⟨UdSt, p', d⟩ := by
    rintro _ _ _ rfl
    rfl
  have e : ((udTwO k mode A).map E).toC.at g =
      ⟨UdSt, ((wots (hashesAt g)).udRed k (wotsAdv mode A g)).pick,
        fun l st S => simulateQ (evalAt g) (E <$> udOut mode A l st S)⟩ :=
    h (simulateQ (atImpl g) (simulateQ embP (udPick₀ k mode)))
      ((wots (hashesAt g)).udRed k (wotsAdv mode A g)).pick
      (fun l st S => simulateQ (evalAt g) (E <$> udOut mode A l st S)) hp
  have key : prTrue (smUd (collection (hashesAt g)) (memberF (hashesAt g)) real
        ⟨UdSt, ((wots (hashesAt g)).udRed k (wotsAdv mode A g)).pick,
          fun l st S => simulateQ (evalAt g) (E <$> udOut mode A l st S)⟩) =
      prTrue (smUd (collection (hashesAt g)) (memberF (hashesAt g)) real
        ⟨UdSt, ((wots (hashesAt g)).udRed k (wotsAdv mode A g)).pick,
          fun _ st S => (E <$> simulateQ (evalAt g) (recd (udDist mode A [] st S))) >>= fun b =>
            pure (b && (wots (hashesAt g)).GameValid st.2.1 st.2.2)⟩) := by
    refine (smUd_congr_dist (hashesAt g) real _ _ _ fun l st p => ?_).prEvent_eq _
    rw [show (wots (hashesAt g)).GameValid st.2.1 st.2.2 = gvU st from
      gameValid_congr hash₀ (hashesAt g) st.2.1 st.2.2]
    unfold udOut
    cases hv : gvU st
    · simp only [Bool.false_eq_true, ↓reduceIte, map_pure, simulateQ_pure, hE, Bool.and_false]
      exact (OracleComp.EvalDistEq.bind_const _ _).symm
    · simp only [↓reduceIte, simulateQ_map, Bool.and_true, bind_pure]
      rw [udDist_nil]
  have k2 := key.trans hfin
  have e2 := congrArg (fun adv => prTrue (smUd (collection (hashesAt g)) (memberF (hashesAt g))
    real adv)) e
  exact e2.trans k2

theorem evalDistEq_of_eq {α : Type} {a b : ProbComp α} (h : a = b) : a =ᵈ b := by
  rw [h]

/-- Under a table, the SM-UD experiment of the adversary with the bit of the recorded second
stage is the SM-UD experiment of the adversary of T6-B. -/
theorem prTrue_smUd_fst (g : Table) (k : ℕ) (real : Bool) (mode : Mode)
    (A : Security.Compression.Adversary) :
    prTrue (smUd (collection (hashesAt g)) (memberF (hashesAt g)) real
        (((udTwO k mode A).map Prod.fst).toC.at g)) =
      prTrue (smUd (collection (hashesAt g)) (memberF (hashesAt g)) real
        ((wots (hashesAt g)).udRed k (wotsAdv mode A g))) := by
  have hp : simulateQ (atImpl g) (simulateQ embP (udPick₀ k mode)) =
      ((wots (hashesAt g)).udRed k (wotsAdv mode A g)).pick :=
    (simulateQ_atImpl_embP g _).trans (udRed_pick (hashesAt g) k mode (stdAdv g A)).symm
  have h : ∀ (p p' : OracleComp udStage UdSt)
      (d : List (Address × Node) → UdSt → Node → ProbComp Bool), p = p' →
      (⟨UdSt, p, d⟩ : UdAdversary Node Notions.Query Address Node) = ⟨UdSt, p', d⟩ := by
    rintro _ _ _ rfl
    rfl
  have e : ((udTwO k mode A).map Prod.fst).toC.at g =
      ⟨UdSt, ((wots (hashesAt g)).udRed k (wotsAdv mode A g)).pick,
        fun l st S => simulateQ (evalAt g) (Prod.fst <$> udOut mode A l st S)⟩ :=
    h (simulateQ (atImpl g) (simulateQ embP (udPick₀ k mode)))
      ((wots (hashesAt g)).udRed k (wotsAdv mode A g)).pick
      (fun l st S => simulateQ (evalAt g) (Prod.fst <$> udOut mode A l st S)) hp
  have key : prTrue (smUd (collection (hashesAt g)) (memberF (hashesAt g)) real
        ⟨UdSt, ((wots (hashesAt g)).udRed k (wotsAdv mode A g)).pick,
          fun l st S => simulateQ (evalAt g) (Prod.fst <$> udOut mode A l st S)⟩) =
      prTrue (smUd (collection (hashesAt g)) (memberF (hashesAt g)) real
        ⟨UdSt, ((wots (hashesAt g)).udRed k (wotsAdv mode A g)).pick,
          ((wots (hashesAt g)).udRed k (wotsAdv mode A g)).distinguish⟩) := by
    refine (smUd_congr_dist (hashesAt g) real _ _ _ fun l st p => ?_).prEvent_eq _
    unfold udOut
    cases hv : gvU st
    · have hd := udRed_distinguish (hashesAt g) k mode (stdAdv g A) l st p
      have hgv : (wots (hashesAt g)).GameValid st.2.1 st.2.2 = false :=
        (gameValid_congr hash₀ (hashesAt g) st.2.1 st.2.2).trans hv
      simp only [udFin, hgv, Bool.and_false] at hd
      have hd' : ((wots (hashesAt g)).udRed k (wotsAdv mode A g)).distinguish l st p =ᵈ
          (pure false : ProbComp Bool) := by
        rw [show ((wots (hashesAt g)).udRed k (wotsAdv mode A g)).distinguish l st p = _ from hd]
        exact OracleComp.EvalDistEq.map_const _ false
      simp only [Bool.false_eq_true, ↓reduceIte, map_pure, simulateQ_pure]
      exact hd'.symm
    · simp only [↓reduceIte]
      rw [fst_recd]
      exact evalDistEq_of_eq (simulateQ_evalAt_udDist g k mode A l st p)
  have heta : (⟨UdSt, ((wots (hashesAt g)).udRed k (wotsAdv mode A g)).pick,
      ((wots (hashesAt g)).udRed k (wotsAdv mode A g)).distinguish⟩ :
      UdAdversary Node Notions.Query Address Node) =
      (wots (hashesAt g)).udRed k (wotsAdv mode A g) :=
    h ((wots (hashesAt g)).udRed k (wotsAdv mode A g)).pick
      ((wots (hashesAt g)).udRed k (wotsAdv mode A g)).pick
      ((wots (hashesAt g)).udRed k (wotsAdv mode A g)).distinguish rfl
  exact (congrArg (fun adv => prTrue (smUd (collection (hashesAt g)) (memberF (hashesAt g)) real
    adv)) e).trans (key.trans (congrArg (fun adv => prTrue (smUd (collection (hashesAt g))
      (memberF (hashesAt g)) real adv)) heta))

/-! ## The lazy runs -/

/-- The output of a program with a lazily sampled compression function is the output of its run
with the log. -/
theorem run'_implR_eq {α : Type} (oa : OracleComp xSpec α) :
    (simulateQ implR oa).run' ∅ = Prod.fst <$> runO oa OwnedCache.empty := by
  have h := map_runO oa OwnedCache.empty
  rw [StateT.run'_eq, show (∅ : Security.Compression.compSpec.QueryCache) =
    (OwnedCache.empty : OCache).cache from rfl, ← h, Functor.map_map]
  rfl

theorem prTrue_implR_map {α : Type} (f : α → Bool) (G : OracleComp xSpec α) :
    prTrue ((simulateQ implR (f <$> G)).run' ∅) =
      Pr{let o ← (simulateQ implR G).run' ∅}[f o = true] := by
  rw [prTrue, run'_implR_eq, run'_implR_eq, runO_map]
  simp only [Functor.map_map]

section Lazy

variable (mode : Mode) (A : Security.Compression.Adversary)

/-- The output of the ideal end of hybrid `k` with a lazily sampled compression function. -/
noncomputable def outI (k : ℕ) : ProbComp (Option RecOut) :=
  (simulateQ implR (gameIO (stepK k) (udTwO k mode A))).run' ∅

/-- The output of the real end of hybrid `k` with a lazily sampled compression function. -/
noncomputable def outR (k : ℕ) : ProbComp (Option RecOut) :=
  (simulateQ implR (gameRO (stepK k) (udTwO k mode A))).run' ∅

/-- The recorded compression queries of a class in an output. -/
def cntO (cls : Security.Compression.Query → Bool) : Option RecOut → ℕ
  | some y => y.2.countP cls
  | none => 0

/-- **The bound of the hop of hybrid `k`**: `2^-160` times the class count of its ideal end. -/
noncomputable def udErr (k : ℕ) : ℝ≥0∞ :=
  1 / 2 ^ 160 * classCount (udShape (stepK k)) (gameIO (stepK k) (udTwO k mode A))

/-- **The count of a class in hybrid `k + 1`**: the expected number of recorded compression
queries of the class in the ideal end of hybrid `k`. -/
noncomputable def udCount (k : ℕ) (cls : Security.Compression.Query → Bool) : ℝ≥0∞ :=
  ∑' o, Pr{let u ← outI mode A k}[u = o] * (cntO cls o : ℝ≥0∞)

theorem udTwO_noDir (k : ℕ) : AllQueriesSatisfy (udTwO k mode A).pick NoDirP := by
  change AllQueriesSatisfy (simulateQ embP (udPick₀ k mode)) _
  refine (allQ_udPick₀ k mode).simulateQ fun t _ => ?_
  rcases t with n | a | q <;>
    exact (allQueriesSatisfy_query_iff _ _).2 fun x h => by cases h

/-- **The ideal end of hybrid `k` and the real end of hybrid `k + 1` have the same recorded
second stage**: both are the game of hybrid `k + 1` under every table. -/
theorem prEvent_outI_eq_outR (k : ℕ) (E : RecOut → Bool) (hE : E (false, []) = false) :
    Pr{let o ← outI mode A k}[(o.map E).getD false = true] =
      Pr{let o ← outR mode A (k + 1)}[(o.map E).getD false = true] := by
  have h1 := prTrue_implR_map (fun o : Option RecOut => (o.map E).getD false)
    (gameIO (stepK k) (udTwO k mode A))
  have h2 := prTrue_implR_map (fun o : Option RecOut => (o.map E).getD false)
    (gameRO (stepK (k + 1)) (udTwO (k + 1) mode A))
  rw [outI, outR, ← h1, ← h2, prTrue, prTrue, ← avg_evalAt, ← avg_evalAt]
  refine avg_congr fun g => ?_
  have eI : (fun o : Option RecOut => (o.map E).getD false) <$>
      gameIO (stepK k) (udTwO k mode A) =
      (fun o : Option Bool => o.getD false) <$> gameIO (stepK k) ((udTwO k mode A).map E) := by
    rw [gameIO_map, Functor.map_map]
  have eR : (fun o : Option RecOut => (o.map E).getD false) <$>
      gameRO (stepK (k + 1)) (udTwO (k + 1) mode A) =
      (fun o : Option Bool => o.getD false) <$>
        gameRO (stepK (k + 1)) ((udTwO (k + 1) mode A).map E) := by
    rw [gameRO_map, Functor.map_map]
  rw [eI, eR]
  have e1 := prTrue_smUd_udTwO g k false mode A E hE
  have e2 := prTrue_smUd_udTwO g (k + 1) true mode A E hE
  simp only [Bool.false_eq_true, ↓reduceIte] at e1 e2
  exact (prTrue_evalAt_gameIO (stepK k) g _ (udTw_inK k mode A)).trans (e1.trans (e2.symm.trans
    (prTrue_evalAt_gameRO (stepK (k + 1)) g _ (udTw_inK (k + 1) mode A)).symm))

/-- **The hop of hybrid `k` for the recorded second stage**, for every event of its output. -/
theorem prEvent_outR_le (k : ℕ) (P : Option RecOut → Prop) :
    Pr{let o ← outR mode A k}[P o] ≤ Pr{let o ← outI mode A k}[P o] + udErr mode A k := by
  have h := prEvent_gameRO_le (stepK k) (Tw := udTwO k mode A) (udTw_safeP _ k mode A)
    (fun l st S => safe_udOut mode A l st S (safeRoles_stepK k S)) (fun y => P y.1)
  rw [outR, outI, prEvent_implR_eq, prEvent_implR_eq, udErr, classCount]
  simpa only [freshClassCount_pF] using h

/-- The run of the ideal end of hybrid `k`: its logged compression queries of a class are at
most the recorded ones, and the recorded ones are at most the cost of the adversary. -/
theorem outI_spec {q qs : ℕ} (hA : A.QueryBound q qs) (k : ℕ)
    (cls : Security.Compression.Query → Bool) {z : Option RecOut × OCache}
    (hz : z ∈ support (runO (gameIO (stepK k) (udTwO k mode A)) OwnedCache.empty)) :
    clsCount cls z.2 ≤ cntO cls z.1 ∧ cntO cls z.1 ≤ q := by
  obtain ⟨s₂, h0, hz' | ⟨l, st, S, y, hy, hsup⟩⟩ :=
    mem_support_runO_gameIO (stepK k) (udTwO_noDir mode A k) hz
  · rw [hz']
    exact ⟨(h0 cls).le, Nat.zero_le _⟩
  · have hc : cntO cls z.1 = y.2.countP cls := by rw [hy]; rfl
    rw [hc]
    change (y, z.2) ∈ support (runO (udOut mode A l st S) s₂) at hsup
    unfold udOut at hsup
    split at hsup
    · have h1 := count_le_of_mem_support_runO_rec cls _ [] s₂ hsup
      have h2 := length_le_of_mem_support_runO_rec (isQueryBoundP_udDist hA mode l st S) [] s₂
        hsup
      have h3 := List.countP_le_length (p := cls) (l := y.2)
      simp only [List.countP_nil, List.length_nil, h0 cls, add_zero, zero_add] at h1 h2
      exact ⟨h1, h3.trans h2⟩
    · simp only [runO, simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff,
        Prod.mk.injEq] at hsup
      rw [hsup.1, hsup.2]
      exact ⟨(h0 cls).le, Nat.zero_le _⟩

/-- **The class count of the ideal end of hybrid `k` is at most the count of the class in
hybrid `k + 1`.** -/
theorem classCount_gameIO_le {q qs : ℕ} (hA : A.QueryBound q qs) (k : ℕ)
    (cls : Security.Compression.Query → Bool) :
    classCount cls (gameIO (stepK k) (udTwO k mode A)) ≤ udCount mode A k cls := by
  rw [udCount, outI, run'_implR_eq, tsum_prEvent_map_mul, classCount]
  refine tsum_prEvent_mul_le_tsum_of_support _ fun z hz => ?_
  rw [freshClassCount_pF]
  exact Nat.cast_le.2 (outI_spec mode A hA k cls hz).1

theorem udErr_le_udCount {q qs : ℕ} (hA : A.QueryBound q qs) (k : ℕ) :
    udErr mode A k ≤ 1 / 2 ^ 160 * udCount mode A k (udShape (stepK k)) :=
  mul_le_mul_right (classCount_gameIO_le mode A hA k _) _

/-- A recorded count is at most the cost of the adversary. -/
theorem cntO_le {q qs : ℕ} (hA : A.QueryBound q qs) (k : ℕ)
    (cls : Security.Compression.Query → Bool) {o : Option RecOut}
    (ho : o ∈ support (outI mode A k)) : cntO cls o ≤ q := by
  rw [outI, run'_implR_eq, support_map] at ho
  obtain ⟨z, hz, rfl⟩ := ho
  exact (outI_spec mode A hA k cls hz).2

/-- **The count of a class moves from hybrid `k + 1` to hybrid `k + 2` at the cost of the hop
between them.** -/
theorem udCount_le_succ {q qs : ℕ} (hA : A.QueryBound q qs) (k : ℕ)
    (cls : Security.Compression.Query → Bool) :
    udCount mode A k cls ≤ udCount mode A (k + 1) cls + q * udErr mode A (k + 1) := by
  refine tsum_mul_le_add_of_prEvent_le _ _ _ _ q (fun o ho => cntO_le mode A hA k cls ho) _
    fun j => ?_
  have hl := prEvent_outI_eq_outR mode A k (fun y => decide (j < y.2.countP cls)) (by simp)
  have hh := prEvent_outR_le mode A (k + 1) (fun o => j < cntO cls o)
  have conv : ∀ o : Option RecOut,
      ((o.map fun y : RecOut => decide (j < y.2.countP cls)).getD false = true) ↔
        j < cntO cls o := by
    rintro (_ | y) <;> simp [cntO]
  simp only [conv] at hl
  rw [hl]
  exact hh

/-- The count of a class in hybrid `k + 1` is at most its count in hybrid `k + n + 1`, plus the
cost of the adversary times the bounds of the hops between them. -/
theorem udCount_le_add {q qs : ℕ} (hA : A.QueryBound q qs) (k n : ℕ)
    (cls : Security.Compression.Query → Bool) :
    udCount mode A k cls ≤ udCount mode A (k + n) cls +
      q * ∑ i ∈ Finset.range n, udErr mode A (k + 1 + i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := udCount_le_succ mode A hA (k + n) cls
    have e : udErr mode A (k + 1 + n) = udErr mode A (k + n + 1) :=
      congrArg (udErr mode A) (by omega)
    rw [Finset.sum_range_succ, e]
    calc udCount mode A k cls
        ≤ udCount mode A (k + n) cls + q * ∑ i ∈ Finset.range n, udErr mode A (k + 1 + i) := ih
      _ ≤ (udCount mode A (k + n + 1) cls + q * udErr mode A (k + n + 1)) +
            q * ∑ i ∈ Finset.range n, udErr mode A (k + 1 + i) := add_le_add_left h _
      _ = udCount mode A (k + n + 1) cls +
            q * (∑ i ∈ Finset.range n, udErr mode A (k + 1 + i) + udErr mode A (k + n + 1)) := by
          ring

/-- **`Hops.ud k`, with the recorded second stage**: the hop of hybrid `k` with the bound
`udErr`. -/
theorem hop_ud_rec (k : ℕ) :
    avg (fun g => prTrue (smUd (collection (hashesAt g)) (memberF (hashesAt g)) true
        ((wots (hashesAt g)).udRed k (wotsAdv mode A g)))) ≤
      avg (fun g => prTrue (smUd (collection (hashesAt g)) (memberF (hashesAt g)) false
        ((wots (hashesAt g)).udRed k (wotsAdv mode A g)))) + udErr mode A k := by
  have eR : avg (fun g => prTrue (smUd (collection (hashesAt g)) (memberF (hashesAt g)) true
      ((wots (hashesAt g)).udRed k (wotsAdv mode A g)))) =
      Pr{let o ← outR mode A k}[(o.map Prod.fst).getD false = true] := by
    have h := prTrue_implR_map (fun o : Option RecOut => (o.map Prod.fst).getD false)
      (gameRO (stepK k) (udTwO k mode A))
    rw [outR, ← h, prTrue, ← avg_evalAt]
    refine avg_congr fun g => ?_
    have e : (fun o : Option RecOut => (o.map Prod.fst).getD false) <$>
        gameRO (stepK k) (udTwO k mode A) = (fun o : Option Bool => o.getD false) <$>
          gameRO (stepK k) ((udTwO k mode A).map Prod.fst) := by
      rw [gameRO_map, Functor.map_map]
    rw [e]
    exact ((prTrue_evalAt_gameRO (stepK k) g _ (udTw_inK k mode A)).trans
      (prTrue_smUd_fst g k true mode A)).symm
  have eI : avg (fun g => prTrue (smUd (collection (hashesAt g)) (memberF (hashesAt g)) false
      ((wots (hashesAt g)).udRed k (wotsAdv mode A g)))) =
      Pr{let o ← outI mode A k}[(o.map Prod.fst).getD false = true] := by
    have h := prTrue_implR_map (fun o : Option RecOut => (o.map Prod.fst).getD false)
      (gameIO (stepK k) (udTwO k mode A))
    rw [outI, ← h, prTrue, ← avg_evalAt]
    refine avg_congr fun g => ?_
    have e : (fun o : Option RecOut => (o.map Prod.fst).getD false) <$>
        gameIO (stepK k) (udTwO k mode A) = (fun o : Option Bool => o.getD false) <$>
          gameIO (stepK k) ((udTwO k mode A).map Prod.fst) := by
      rw [gameIO_map, Functor.map_map]
    rw [e]
    exact ((prTrue_evalAt_gameIO (stepK k) g _ (udTw_inK k mode A)).trans
      (prTrue_smUd_fst g k false mode A)).symm
  rw [eR, eI]
  exact prEvent_outR_le mode A k _

/-- **Classes share the cost of the adversary in one hybrid.** For classes with weights whose
sum at every compression query is at most `W`, the weighted counts in hybrid `k + 1` add up to at
most `W * q`. -/
theorem sum_udCount_le {q qs : ℕ} (hA : A.QueryBound q qs) (k : ℕ)
    (l : List ((Security.Compression.Query → Bool) × ℕ)) (W : ℕ)
    (hW : ∀ x, (l.map fun cw => if cw.1 x = true then cw.2 else 0).sum ≤ W) :
    (l.map fun cw => (cw.2 : ℝ≥0∞) * udCount mode A k cw.1).sum ≤ (W : ℝ≥0∞) * q := by
  have e : (l.map fun cw => (cw.2 : ℝ≥0∞) * udCount mode A k cw.1).sum =
      ∑' o, Pr{let u ← outI mode A k}[u = o] *
        (l.map fun cw : (Security.Compression.Query → Bool) × ℕ => (cw.2 : ℝ≥0∞) *
          (cntO cw.1 o : ℝ≥0∞)).sum := by
    rw [tsum_mul_list_sum]
    refine congrArg List.sum (List.map_congr_left fun cw _ => ?_)
    rw [udCount, ← ENNReal.tsum_mul_left]
    exact tsum_congr fun z => mul_left_comm _ _ _
  rw [e]
  refine tsum_prEvent_mul_le_of_forall_mem_support _ fun o ho => ?_
  have hlen := cntO_le mode A hA k (fun _ => true) ho
  have hn : (l.map fun cw : (Security.Compression.Query → Bool) × ℕ => (cw.2 : ℝ≥0∞) *
      (cntO cw.1 o : ℝ≥0∞)).sum =
      (((l.map fun cw : (Security.Compression.Query → Bool) × ℕ =>
        cw.2 * cntO cw.1 o).sum : ℕ) : ℝ≥0∞) := by
    rw [Nat.cast_list_sum, List.map_map]
    refine congrArg List.sum (List.map_congr_left fun cw _ => ?_)
    simp
  rw [hn, ← Nat.cast_mul, Nat.cast_le]
  refine le_trans ?_ (Nat.mul_le_mul_left W hlen)
  cases o with
  | none => simp [cntO]
  | some y =>
    have h := sum_weighted_countP_le y.2 (fun _ => true) l W hW
    simpa [cntO] using h

/-- **The hops of the six hybrids bound themselves.** Their sum is at most `2^-160` times the
counts of their classes in the last hybrid, plus `5 q / 2^160` times their sum: the class of hop
`k` is counted in hybrid `k + 1`, and its count moves to the last hybrid at the cost of the hops
after it. -/
theorem sum_udErr_le {q qs : ℕ} (hA : A.QueryBound q qs) :
    ∑ k ∈ Finset.range 6, udErr mode A k ≤
      1 / 2 ^ 160 * ∑ k ∈ Finset.range 6, udCount mode A 5 (udShape (stepK k)) +
        5 * ((q : ℝ≥0∞) * (1 / 2 ^ 160)) * ∑ k ∈ Finset.range 6, udErr mode A k := by
  have hk : ∀ k ∈ Finset.range 6, udErr mode A k ≤
      1 / 2 ^ 160 * udCount mode A 5 (udShape (stepK k)) +
        ((q : ℝ≥0∞) * (1 / 2 ^ 160)) *
          (if k < 5 then ∑ i ∈ Finset.range 6, udErr mode A i else 0) := fun k hk => by
    have hk6 : k < 6 := Finset.mem_range.1 hk
    have h1 := udErr_le_udCount mode A hA k
    have h2 := udCount_le_add mode A hA k (5 - k) (udShape (stepK k))
    rw [show k + (5 - k) = 5 from by omega] at h2
    refine h1.trans ((mul_le_mul_right h2 _).trans ?_)
    rw [mul_add]
    refine add_le_add le_rfl ?_
    rw [← mul_assoc, mul_comm (1 / 2 ^ 160 : ℝ≥0∞) (q : ℝ≥0∞)]
    refine mul_le_mul_right ?_ _
    by_cases h5 : k < 5
    · simp only [h5, ↓reduceIte]
      have hs := Finset.sum_range_add (fun i => udErr mode A i) (k + 1) (5 - k)
      rw [show k + 1 + (5 - k) = 6 from by omega] at hs
      rw [hs]
      exact le_add_self
    · rw [show 5 - k = 0 from by omega]
      simp
  refine (Finset.sum_le_sum hk).trans (le_of_eq ?_)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  congr 1
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num
  ring

end Lazy

end BonsaiProof.Compression
