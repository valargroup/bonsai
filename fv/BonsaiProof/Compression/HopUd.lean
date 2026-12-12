import BonsaiProof.Compression.HiddenStep
import BonsaiProof.Compression.KeyedHop
import BonsaiProof.Compression.HonestShape

/-!
# SM-UD of F in the compression model

The hop of SM-UD for F under a public seed, for a program with a compression oracle.

A program over `xuSpec K` makes honest hashes and compression queries, asks for challenges at
addresses of a set `K` and for public evaluations of F at these addresses. The two ends of the
hop are two handlers of the challenges, over the oracles of the proof and the marks of
`BonsaiProof/Compression/HiddenStep.lean`:

- `udReal S T`: the challenge at an unmarked address `A` is F of the secret `T A`, by an honest
  hash;
- `udIdeal S`: it is a fresh uniform node.

A challenge at a marked address and a public evaluation at a challenged address are answered
with `junkN`.

- `evalDistEq_map_run_simulateQ_of_inv`: state projection in distribution under an invariant.
- `wrapU`, `udPt`: the program over single compressions, and the point of a challenge.
- `real_evalDistEqU`, `ideal_evalDistEqU`: the two ends are the real and the ideal run of
  `HiddenStep.lean`, on the output, the table, the log entries of the compression queries of the
  program, and the marks.
- `udShape K`: the class of the hop.
- `prEvent_udReal_le`: **the hop**, from a state that holds the chaining value after the seed
  block, for a program whose honest hashes make no compression of the class. An event of the
  output and the logged compression queries in the real end is at most the event in the ideal
  end, plus `2^-160` times the expected number of logged compression queries of the class in the
  ideal end.
-/

open OracleSpec OracleComp ENNReal

namespace BonsaiProof.Compression

open BonsaiSpec BonsaiSpec.Scheme BonsaiSpec.Concrete.Blake2 BonsaiSpec.Security
  BonsaiSpec.Security.Compression BonsaiSpec.Security.Notions BonsaiProof.Scheme
  BonsaiProof.StandardModel BonsaiProof.ROM

/-! ## State projection under an invariant -/

/-- State projection in distribution under an invariant of the first handler. -/
theorem evalDistEq_map_run_simulateQ_of_inv {ι : Type} {spec : OracleSpec ι} {σ₁ σ₂ α : Type}
    (impl₁ : QueryImpl spec (StateT σ₁ ProbComp)) (impl₂ : QueryImpl spec (StateT σ₂ ProbComp))
    (inv : σ₁ → Prop) (proj : σ₁ → σ₂)
    (hinv : ∀ t s, inv s → ∀ y ∈ support ((impl₁ t).run s), inv y.2)
    (hproj : ∀ t s, inv s → Prod.map id proj <$> (impl₁ t).run s =ᵈ (impl₂ t).run (proj s))
    (oa : OracleComp spec α) (s : σ₁) (hs : inv s) :
    Prod.map id proj <$> (simulateQ impl₁ oa).run s =ᵈ (simulateQ impl₂ oa).run (proj s) := by
  induction oa using OracleComp.inductionOn generalizing s with
  | pure x => simp
  | query_bind t oa ih =>
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query,
      OracleQuery.cont_query, id_map, StateT.run_bind, map_bind]
    refine (EvalDistEq.bind_congr_of_support ((impl₁ t).run s)
      (fun x hx => ih x.1 x.2 (hinv t s hs x hx))).trans ?_
    rw [show ((impl₁ t).run s >>= fun x => (simulateQ impl₂ (oa x.1)).run (proj x.2))
          = ((Prod.map id proj <$> (impl₁ t).run s) >>= fun x =>
              (simulateQ impl₂ (oa x.1)).run x.2) from by
      rw [bind_map_left]; rfl]
    exact (hproj t s hs).bind_left _

/-! ## The lazily sampled compression function, with and without the honest log -/

/-- A run with the log reads the log of the honest compressions only to extend it. -/
theorem runO_pF {α : Type} (x : OracleComp xSpec α) (s : OCache) :
    Prod.map id pF <$> runO x s = Prod.map id pF <$> runO x (pF s) :=
  run_ownedRomImpl_pF _ s

theorem peekS_pF (y : Input UInt32) (s : OCache) :
    (fun z => (z.1, pF z.2)) <$> peekS y s = (fun z => (z.1, pF z.2)) <$> peekS y (pF s) := by
  cases hc : s.cache (.blake2s y) with
  | some u =>
    rw [peekS_of_some hc, peekS_of_some (s := pF s) hc]
    simp only [map_pure, pF_pF]
  | none =>
    rw [peekS_of_none hc, peekS_of_none (s := pF s) hc]
    simp only [Functor.map_map]
    refine congrArg (· <$> _) (funext fun u => ?_)
    simp [pF, List.filter_filter]

/-- **An honest hash F**, from a table that holds the chaining value after the seed block: one
lookup at the final compression, and no log entry of a compression query of the program. -/
theorem runO_F_pF (S : Node) (A : Address) (x : Node) {cv : Vector UInt32 8} {s : OCache}
    (hcv : s.cache (.blake2s (seedQuery S)) = some cv) :
    Prod.map id pF <$> runO (hashesX.F S A x) s =
      (fun z => (first20s z.1, pF z.2)) <$>
        peekS ⟨cv, block (A.encode ++ x.toArray) 0, counter 106, true⟩ s := by
  have e : runO (hashesX.F S A x) s = (simulateQ (ownedRomImpl Bool compSpec)
      (tagged true ((Hashes.compression :
        Hashes (OracleComp Security.Compression.gameSpec)).F S A x))).run s :=
    runO_query _ s
  have hq : ∀ y : Input UInt32, simulateQ compSpec.romImpl
      (compressS y : OracleComp Security.Compression.gameSpec _) =
      compSpec.randomOracle (.blake2s y) := fun y => simulateQ_spec_query _ _
  have h1 : (compSpec.randomOracle (.blake2s (seedQuery S))).run s.cache =
      pure (cv, s.cache) :=
    QueryImpl.withCaching_run_some (uniformSampleImpl (spec := compSpec)) hcv
  have h2 : (simulateQ compSpec.romImpl
      ((Hashes.compression : Hashes (OracleComp Security.Compression.gameSpec)).F S A x)).run
        s.cache = (fun z => (first20s z.1, z.2)) <$> (compSpec.randomOracle
          (.blake2s ⟨cv, block (A.encode ++ x.toArray) 0, counter 106, true⟩)).run s.cache := by
    rw [F_compression]
    simp only [simulateQ_bind, simulateQ_pure, hq]
    refine (StateT.run_bind _ _ s.cache).trans ((congrArg (· >>= _) h1).trans ?_)
    refine (pure_bind _ _).trans ?_
    change ((compSpec.randomOracle (.blake2s ⟨cv, block (A.encode ++ x.toArray) 0,
      counter 106, true⟩) >>= fun y => pure (first20s y) :
        StateT compSpec.QueryCache ProbComp Node)).run s.cache = _
    rw [StateT.run_bind]
    simp only [StateT.run_pure, bind_pure_comp]
  rw [e, run_tagged_pF, h2, peekS]
  simp only [Functor.map_map]
  rfl

/-! ## The programs of the hop -/

section Ud

variable (K : Address → Prop)

/-- The addresses of the challenges. -/
abbrev KAddr : Type := {A : Address // K A}

/-- The challenges and the public evaluations of F at the addresses of `K`, as nodes. -/
abbrev udN : OracleSpec (KAddr K ⊕ KAddr K × Node) :=
  (KAddr K →ₒ Node) + (KAddr K × Node →ₒ Node)

/-- The oracles of the proof, the challenges and the public evaluations. -/
abbrev xuSpec := xSpec + udN K

/-- A computation over the oracles of the proof, among the challenges. -/
def liftU : OracleComp xSpec →ᵐ OracleComp (xuSpec K) := MonadHom.ofLift _ _

/-- The point of the challenge at the address `A` with the hidden input `x`: the final
compression of F at the chaining value `cv`. -/
def udPt (cv : Vector UInt32 8) (A : KAddr K) (x : Node) : Input UInt32 :=
  ⟨cv, block (A.1.encode ++ x.toArray) 0, counter 106, true⟩

/-- The program over single compressions. -/
def wrapU : QueryImpl (xuSpec K) (OracleComp (osSpec (KAddr K) Node)) :=
  ⟨fun t => match t with
    | .inl t => liftM (rhoO t)
    | .inr (.inl A) => first20s <$> liftM ((osSpec (KAddr K) Node).query (.inr (.inl A)))
    | .inr (.inr q) => first20s <$> liftM ((osSpec (KAddr K) Node).query (.inr (.inr q)))⟩

/-- The answer to a refused query, as a node. -/
def junkN : Node := first20s junkS

/-- The monad of the two ends: the marks of the addresses, over the oracles of the proof. -/
abbrev MU := StateT (Marks (KAddr K)) (OracleComp xSpec)

/-- A public evaluation, in both ends: F by an honest hash, unless the address was challenged. -/
def pubU (S : Node) (q : KAddr K × Node) : MU K Node :=
  StateT.mk fun m =>
    if m q.1 = some true then pure (junkN, m)
    else (fun y => (y, Function.update m q.1 (some false))) <$> hashesX.F S q.1.1 q.2

/-- **The real end**: the challenge at an unmarked address `A` is F of the secret `T A`. -/
def udReal (S : Node) (T : Address → Node) : QueryImpl (xuSpec K) (MU K) :=
  ⟨fun t => match t with
    | .inl t => StateT.mk fun m => (fun a => (a, m)) <$> liftM (xSpec.query t)
    | .inr (.inl A) => StateT.mk fun m =>
        if m A = none then
          (fun y => (y, Function.update m A (some true))) <$> hashesX.F S A.1 (T A.1)
        else pure (junkN, m)
    | .inr (.inr q) => pubU K S q⟩

/-- **The ideal end**: the challenge at an unmarked address is a fresh uniform node. -/
def udIdeal (S : Node) : QueryImpl (xuSpec K) (MU K) :=
  ⟨fun t => match t with
    | .inl t => StateT.mk fun m => (fun a => (a, m)) <$> liftM (xSpec.query t)
    | .inr (.inl A) => StateT.mk fun m =>
        if m A = none then
          (fun y => (y, Function.update m A (some true))) <$>
            (liftM ($ᵗ Node : ProbComp Node) : OracleComp xSpec Node)
        else pure (junkN, m)
    | .inr (.inr q) => pubU K S q⟩

/-! ## The handlers of `HiddenStep.lean` on a program without challenges -/

variable {K}

theorem run_simulateQ_realS_liftM {I Sct : Type} [DecidableEq I] (pt : I → Sct → Input UInt32)
    (sec : I → Sct) {α : Type} (x : OracleComp oSpec α) (st : OCache × Marks I) :
    (simulateQ (realS pt sec) (liftM x : OracleComp (osSpec I Sct) α)).run st =
      (fun z => (z.1, (z.2, st.2))) <$> (simulateQ (ownedRomImpl Bool compSpec) x).run st.1 := by
  have e : simulateQ (realS pt sec) (liftM x : OracleComp (osSpec I Sct) α) =
      simulateQ (⟨fun t => realS pt sec (.inl t)⟩ :
        QueryImpl oSpec (StateT (OCache × Marks I) ProbComp)) x :=
    QueryImpl.simulateQ_liftM_eq_of_query _ _ (fun t => simulateQ_spec_query _ (Sum.inl t)) x
  rw [e]
  clear e
  induction x using OracleComp.inductionOn generalizing st with
  | pure a => simp
  | query_bind t k ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
    change (realS pt sec (.inl t)).run st >>= _ = _
    rw [realS_run_inl]
    refine (bind_map_left _ _ _).trans ((bind_congr fun z => ?_).trans (map_bind _ _ _).symm)
    exact ih z.1 (z.2, st.2)

theorem run_simulateQ_idealS_liftM {I Sct : Type} [DecidableEq I] (pt : I → Sct → Input UInt32)
    {α : Type} (x : OracleComp oSpec α) (st : StepState I) :
    (simulateQ (idealS pt) (liftM x : OracleComp (osSpec I Sct) α)).run st =
      (fun z => (z.1, ((z.2, st.1.2), st.2))) <$>
        (simulateQ (ownedRomImpl Bool compSpec) x).run st.1.1 := by
  have e : simulateQ (idealS pt) (liftM x : OracleComp (osSpec I Sct) α) =
      simulateQ (⟨fun t => idealS pt (.inl t)⟩ :
        QueryImpl oSpec (StateT (StepState I) ProbComp)) x :=
    QueryImpl.simulateQ_liftM_eq_of_query _ _ (fun t => simulateQ_spec_query _ (Sum.inl t)) x
  rw [e]
  clear e
  induction x using OracleComp.inductionOn generalizing st with
  | pure a => simp
  | query_bind t k ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
    change (idealS (Sct := Sct) pt (.inl t)).run st >>= _ = _
    rw [idealS_run_inl]
    refine (bind_map_left _ _ _).trans ((bind_congr fun z => ?_).trans (map_bind _ _ _).symm)
    exact ih z.1 ((z.2, st.1.2), st.2)

/-! ## The two ends over single compressions -/

/-- The state of an end without the log entries of the honest compressions. -/
def pFm (st : OCache × Marks (KAddr K)) : OCache × Marks (KAddr K) := (pF st.1, st.2)

/-- The state of the ideal run as a state of the ideal end. -/
def projU (st : StepState (KAddr K)) : OCache × Marks (KAddr K) := (pF st.1.1, st.2)

/-- A step of an end reads the log of the honest compressions only to extend it. -/
theorem prodImpl_pFm (inner : QueryImpl (xuSpec K) (MU K)) (t : (xuSpec K).Domain)
    (st : OCache × Marks (KAddr K)) :
    Prod.map id pFm <$> (prodImpl inner t).run st =
      Prod.map id pFm <$> (prodImpl inner t).run (pFm st) := by
  change Prod.map id pFm <$> (fun z => (z.1.1, (z.2, z.1.2))) <$> runO ((inner t).run st.2) st.1 =
    Prod.map id pFm <$> (fun z => (z.1.1, (z.2, z.1.2))) <$> runO ((inner t).run st.2) (pF st.1)
  have h := congrArg (fun p => (fun z : (_ × Marks (KAddr K)) × OCache =>
    (z.1.1, (z.2, z.1.2))) <$> p) (runO_pF ((inner t).run st.2) st.1)
  simp only [Functor.map_map, Prod.map_apply, Prod.map_fst, Prod.map_snd, id_eq, pFm] at h ⊢
  exact h

/-- The handler of an end with the log entries of the compression queries of the program
only. -/
noncomputable def midU (inner : QueryImpl (xuSpec K) (MU K)) :
    QueryImpl (xuSpec K) (StateT (OCache × Marks (KAddr K)) ProbComp) :=
  ⟨fun t => StateT.mk fun st => Prod.map id pFm <$> (prodImpl inner t).run st⟩

theorem run_prodImpl_xSpec (inner : QueryImpl (xuSpec K) (MU K))
    (hin : ∀ t m, (inner (.inl t)).run m = (fun a => (a, m)) <$> liftM (xSpec.query t))
    (t : xSpec.Domain) (st : OCache × Marks (KAddr K)) :
    (prodImpl inner (.inl t)).run st =
      (fun z => (z.1, (z.2, st.2))) <$> (simulateQ (ownedRomImpl Bool compSpec) (rhoO t)).run
        st.1 := by
  change (fun z => (z.1.1, (z.2, z.1.2))) <$> runO ((inner (.inl t)).run st.2) st.1 = _
  rw [hin, runO_map, runO_query]
  simp only [Functor.map_map]

/-- A public evaluation in an end, from a table that holds the chaining value after the seed
block. -/
theorem run_prodImpl_pubU (S : Node) (q : KAddr K × Node) {cv : Vector UInt32 8}
    (st : OCache × Marks (KAddr K)) (hcv : st.1.cache (.blake2s (seedQuery S)) = some cv) :
    (fun z : (Node × Marks (KAddr K)) × OCache => (z.1.1, (pF z.2, z.1.2))) <$>
        runO ((pubU K S q).run st.2) st.1 =
      if st.2 q.1 = some true then pure (junkN, (pF st.1, st.2))
      else (fun z => (first20s z.1, (pF z.2, Function.update st.2 q.1 (some false)))) <$>
        peekS (udPt K cv q.1 q.2) st.1 := by
  change _ <$> runO (if st.2 q.1 = some true then pure (junkN, st.2)
    else (fun y => (y, Function.update st.2 q.1 (some false))) <$> hashesX.F S q.1.1 q.2) st.1 = _
  split_ifs with h
  · rw [runO_pure]
    rfl
  · rw [runO_map, Functor.map_map]
    have e := congrArg (fun p => (fun z : Node × OCache =>
      (z.1, (z.2, Function.update st.2 q.1 (some false)))) <$> p) (runO_F_pF S q.1.1 q.2 hcv)
    simp only [Functor.map_map, Prod.map_fst, Prod.map_snd, id_eq, udPt] at e ⊢
    exact e

variable (K) in
/-- The table holds the chaining value `cv` after the seed block of `S`. -/
def HasCv (S : Node) (cv : Vector UInt32 8) (s : OCache) : Prop :=
  s.cache (.blake2s (seedQuery S)) = some cv

theorem hasCv_of_peekS {S : Node} {cv : Vector UInt32 8} {y : Input UInt32} {s : OCache}
    (hs : s.cache (.blake2s (seedQuery S)) = some cv) {z : Vector UInt32 8 × OCache}
    (hz : z ∈ support (peekS y s)) : z.2.cache (.blake2s (seedQuery S)) = some cv := by
  rcases peekS_cases hz with h | ⟨hn, u, h⟩
  · rwa [h]
  · rw [h]
    have hne : Security.Compression.Query.blake2s (seedQuery S) ≠ .blake2s y := fun e => by
      rw [← e, hs] at hn
      cases hn
    exact (QueryCache.cacheQuery_of_ne (spec := compSpec) _ (t := .blake2s y) u hne).trans hs

theorem hasCv_of_ownedRomImpl {S : Node} {cv : Vector UInt32 8} {α : Type}
    (y : OracleComp oSpec α) {s : OCache}
    (hs : s.cache (.blake2s (seedQuery S)) = some cv) {z : α × OCache}
    (hz : z ∈ support ((simulateQ (ownedRomImpl Bool compSpec) y).run s)) :
    z.2.cache (.blake2s (seedQuery S)) = some cv :=
  (le_of_mem_support_run _ hz).2 hs

/-! ### The real end -/

section Real

variable (S : Node) (T : Address → Node) (cv : Vector UInt32 8)

theorem real_stepU (t : (xuSpec K).Domain) (st : OCache × Marks (KAddr K))
    (hcv : st.1.cache (.blake2s (seedQuery S)) = some cv) :
    Prod.map id pFm <$> ((realS (udPt K cv) (fun A => T A.1) ∘ₛ wrapU K) t).run st =
      (midU (udReal K S T) t).run (pFm st) := by
  have hcv' : (pF st.1).cache (.blake2s (seedQuery S)) = some cv := hcv
  change _ = Prod.map id pFm <$> (prodImpl (udReal K S T) t).run (pFm st)
  rcases t with t | A | q
  · rw [run_prodImpl_xSpec _ (fun _ _ => rfl)]
    change Prod.map id pFm <$> (simulateQ (realS (udPt K cv) fun A => T A.1)
      (liftM (rhoO t))).run st = _
    rw [run_simulateQ_realS_liftM]
    have h := congrArg (fun p => (fun z : _ × OCache => (z.1, (z.2, st.2))) <$> p)
      (run_ownedRomImpl_pF (rhoO t) st.1)
    simp only [Functor.map_map, Prod.map_apply, Prod.map_fst, Prod.map_snd, id_eq, pFm] at h ⊢
    exact h
  · change Prod.map id pFm <$> (simulateQ (realS (udPt K cv) fun A => T A.1)
        (first20s <$> liftM ((osSpec (KAddr K) Node).query (.inr (.inl A))))).run st =
      Prod.map id pFm <$> (fun z => (z.1.1, (z.2, z.1.2))) <$>
        runO (if st.2 A = none then
          (fun y => (y, Function.update st.2 A (some true))) <$> hashesX.F S A.1 (T A.1)
        else pure (junkN, st.2)) (pF st.1)
    rw [simulateQ_map, simulateQ_spec_query, StateT.run_map, realS_run_hid]
    split_ifs with h
    · rw [runO_map]
      have e := congrArg (fun p => (fun z : Node × OCache =>
        (z.1, (z.2, Function.update st.2 A (some true)))) <$> p) (runO_F_pF S A.1 (T A.1) hcv')
      simp only [Functor.map_map, Prod.map_apply, Prod.map_fst, Prod.map_snd, id_eq, pFm] at e ⊢
      refine Eq.trans ?_ e.symm
      have e2 := congrArg (fun p => (fun z : Vector UInt32 8 × OCache =>
        (first20s z.1, (z.2, Function.update st.2 A (some true)))) <$> p)
        (peekS_pF (udPt K cv A (T A.1)) st.1)
      simp only [Functor.map_map, udPt] at e2 ⊢
      exact e2
    · rw [runO_pure]
      simp only [map_pure, Prod.map_apply, id_eq, pFm, pF_pF]
      rfl
  · have e := run_prodImpl_pubU (K := K) S q (pFm st) hcv'
    change Prod.map id pFm <$> (simulateQ (realS (udPt K cv) fun A => T A.1)
        (first20s <$> liftM ((osSpec (KAddr K) Node).query (.inr (.inr q))))).run st =
      Prod.map id pFm <$> (fun z => (z.1.1, (z.2, z.1.2))) <$>
        runO ((pubU K S q).run st.2) (pF st.1)
    rw [Functor.map_map]
    refine Eq.trans ?_ e.symm
    rw [simulateQ_map, simulateQ_spec_query, StateT.run_map, realS_run_pub]
    change _ = if st.2 q.1 = some true then pure (junkN, (pF (pF st.1), st.2))
      else (fun z => (first20s z.1, (pF z.2, Function.update st.2 q.1 (some false)))) <$>
        peekS (udPt K cv q.1 q.2) (pF st.1)
    split_ifs with h
    · simp only [map_pure, Prod.map_apply, id_eq, pFm, pF_pF]
      rfl
    · have e2 := congrArg (fun p => (fun z : Vector UInt32 8 × OCache =>
        (first20s z.1, (z.2, Function.update st.2 q.1 (some false)))) <$> p)
        (peekS_pF (udPt K cv q.1 q.2) st.1)
      simp only [Functor.map_map, Prod.map_apply, id_eq, pFm] at e2 ⊢
      exact e2

theorem realS_wrapU_hasCv (t : (xuSpec K).Domain) (st : OCache × Marks (KAddr K))
    (hcv : st.1.cache (.blake2s (seedQuery S)) = some cv)
    (z : (xuSpec K).Range t × (OCache × Marks (KAddr K)))
    (hz : z ∈ support (((realS (udPt K cv) (fun A => T A.1) ∘ₛ wrapU K) t).run st)) :
    z.2.1.cache (.blake2s (seedQuery S)) = some cv := by
  rcases t with t | A | q
  · change z ∈ support ((simulateQ (realS (udPt K cv) fun A => T A.1)
      (liftM (rhoO t))).run st) at hz
    rw [run_simulateQ_realS_liftM, support_map] at hz
    obtain ⟨y, hy, rfl⟩ := hz
    exact hasCv_of_ownedRomImpl _ hcv hy
  · change z ∈ support ((simulateQ (realS (udPt K cv) fun A => T A.1)
      (first20s <$> liftM ((osSpec (KAddr K) Node).query (.inr (.inl A))))).run st) at hz
    rw [simulateQ_map, simulateQ_spec_query, StateT.run_map, realS_run_hid] at hz
    split_ifs at hz with h
    · simp only [Functor.map_map, support_map, Set.mem_image] at hz
      obtain ⟨y, hy, rfl⟩ := hz
      exact hasCv_of_peekS hcv hy
    · simp only [map_pure, support_pure, Set.mem_singleton_iff] at hz
      rw [hz]
      exact hcv
  · change z ∈ support ((simulateQ (realS (udPt K cv) fun A => T A.1)
      (first20s <$> liftM ((osSpec (KAddr K) Node).query (.inr (.inr q))))).run st) at hz
    rw [simulateQ_map, simulateQ_spec_query, StateT.run_map, realS_run_pub] at hz
    split_ifs at hz with h
    · simp only [map_pure, support_pure, Set.mem_singleton_iff] at hz
      rw [hz]
      exact hcv
    · simp only [Functor.map_map, support_map, Set.mem_image] at hz
      obtain ⟨y, hy, rfl⟩ := hz
      exact hasCv_of_peekS hcv hy

/-- **The real end over single compressions.** -/
theorem real_evalDistEqU {α : Type} (x : OracleComp (xuSpec K) α) (s : OCache)
    (m : Marks (KAddr K)) (hcv : s.cache (.blake2s (seedQuery S)) = some cv) :
    (fun z : α × (OCache × Marks (KAddr K)) => (z.1, pFm z.2)) <$>
        (simulateQ (realS (udPt K cv) fun A => T A.1) (simulateQ (wrapU K) x)).run (s, m) =ᵈ
      (fun z : (α × Marks (KAddr K)) × OCache => (z.1.1, (pF z.2, z.1.2))) <$>
        runO ((simulateQ (udReal K S T) x).run m) s := by
  have h₁ := OracleComp.map_run_simulateQ_eq_of_query_map_eq_inv'
    (realS (udPt K cv) (fun A => T A.1) ∘ₛ wrapU K) (midU (udReal K S T))
    (fun st => st.1.cache (.blake2s (seedQuery S)) = some cv) pFm
    (fun t st hst z hz => realS_wrapU_hasCv S T cv t st hst z hz)
    (fun t st hst => real_stepU S T cv t st hst) x (s, m) hcv
  have h₂ := OracleComp.map_run_simulateQ_eq_of_query_map_eq (prodImpl (udReal K S T))
    (midU (udReal K S T)) pFm (fun t st => prodImpl_pFm _ t st) x (s, m)
  rw [QueryImpl.simulateQ_compose] at h₁
  rw [run_prodImpl, Functor.map_map] at h₂
  have h := h₁.trans h₂.symm
  change Prod.map id pFm <$> _ =ᵈ _
  rw [h]
  exact EvalDistEq.rfl

end Real

/-! ### The ideal end -/

section Ideal

variable (S : Node) (cv : Vector UInt32 8)

theorem ideal_stepU (t : (xuSpec K).Domain) (st : StepState (KAddr K))
    (hcv : st.1.1.cache (.blake2s (seedQuery S)) = some cv) :
    Prod.map id projU <$> ((idealS (Sct := Node) (udPt K cv) ∘ₛ wrapU K) t).run st =ᵈ
      (midU (udIdeal K S) t).run (projU st) := by
  have hcv' : (pF st.1.1).cache (.blake2s (seedQuery S)) = some cv := hcv
  change _ =ᵈ Prod.map id pFm <$> (prodImpl (udIdeal K S) t).run (projU st)
  rcases t with t | A | q
  · rw [run_prodImpl_xSpec _ (fun _ _ => rfl)]
    change Prod.map id projU <$> (simulateQ (idealS (Sct := Node) (udPt K cv))
      (liftM (rhoO t))).run st =ᵈ _
    rw [run_simulateQ_idealS_liftM]
    have h := congrArg (fun p => (fun z : _ × OCache => (z.1, (z.2, st.2))) <$> p)
      (run_ownedRomImpl_pF (rhoO t) st.1.1)
    simp only [Functor.map_map, Prod.map_apply, Prod.map_fst, Prod.map_snd, id_eq, pFm,
      projU] at h ⊢
    rw [h]
  · change Prod.map id projU <$> (simulateQ (idealS (Sct := Node) (udPt K cv))
        (first20s <$> liftM ((osSpec (KAddr K) Node).query (.inr (.inl A))))).run st =ᵈ
      Prod.map id pFm <$> (fun z => (z.1.1, (z.2, z.1.2))) <$>
        runO (if st.2 A = none then
          (fun y => (y, Function.update st.2 A (some true))) <$>
            (liftM ($ᵗ Node : ProbComp Node) : OracleComp xSpec Node)
        else pure (junkN, st.2)) (pF st.1.1)
    rw [simulateQ_map, simulateQ_spec_query, StateT.run_map, idealS_run_hid]
    split_ifs with h
    · rw [runO_map, runO_liftM]
      simp only [Functor.map_map, Prod.map_apply, id_eq, pFm, projU, pF_pF]
      have e := first20s_uniform.map fun y : Node =>
        (y, (pF st.1.1, Function.update st.2 A (some true)))
      rw [Functor.map_map] at e
      exact e
    · rw [runO_pure]
      simp only [map_pure, Prod.map_apply, id_eq, pFm, projU, pF_pF]
      exact EvalDistEq.rfl
  · have e := run_prodImpl_pubU (K := K) S q (projU st) hcv'
    change Prod.map id projU <$> (simulateQ (idealS (Sct := Node) (udPt K cv))
        (first20s <$> liftM ((osSpec (KAddr K) Node).query (.inr (.inr q))))).run st =ᵈ
      Prod.map id pFm <$> (fun z => (z.1.1, (z.2, z.1.2))) <$>
        runO ((pubU K S q).run st.2) (pF st.1.1)
    rw [Functor.map_map]
    have e' : (fun z : (Node × Marks (KAddr K)) × OCache => (z.1.1, (pF z.2, z.1.2))) <$>
        runO ((pubU K S q).run st.2) (pF st.1.1) =
      if st.2 q.1 = some true then pure (junkN, (pF (pF st.1.1), st.2))
      else (fun z => (first20s z.1, (pF z.2, Function.update st.2 q.1 (some false)))) <$>
        peekS (udPt K cv q.1 q.2) (pF st.1.1) := e
    refine (EvalDistEq.rfl (mx := _)).trans ?_
    change _ =ᵈ (fun z : (Node × Marks (KAddr K)) × OCache => (z.1.1, (pF z.2, z.1.2))) <$>
        runO ((pubU K S q).run st.2) (pF st.1.1)
    rw [e', simulateQ_map, simulateQ_spec_query, StateT.run_map, idealS_run_pub]
    split_ifs with h
    · simp only [map_pure, Prod.map_apply, id_eq, projU, pF_pF]
      exact EvalDistEq.rfl
    · have e2 := congrArg (fun p => (fun z : Vector UInt32 8 × OCache =>
        (first20s z.1, (z.2, Function.update st.2 q.1 (some false)))) <$> p)
        (peekS_pF (udPt K cv q.1 q.2) st.1.1)
      simp only [Functor.map_map, Prod.map_apply, id_eq, projU] at e2 ⊢
      rw [e2]

theorem idealS_wrapU_hasCv (t : (xuSpec K).Domain) (st : StepState (KAddr K))
    (hcv : st.1.1.cache (.blake2s (seedQuery S)) = some cv)
    (z : (xuSpec K).Range t × StepState (KAddr K))
    (hz : z ∈ support (((idealS (Sct := Node) (udPt K cv) ∘ₛ wrapU K) t).run st)) :
    z.2.1.1.cache (.blake2s (seedQuery S)) = some cv := by
  rcases t with t | A | q
  · change z ∈ support ((simulateQ (idealS (Sct := Node) (udPt K cv))
      (liftM (rhoO t))).run st) at hz
    rw [run_simulateQ_idealS_liftM, support_map] at hz
    obtain ⟨y, hy, rfl⟩ := hz
    exact hasCv_of_ownedRomImpl _ hcv hy
  · change z ∈ support ((simulateQ (idealS (Sct := Node) (udPt K cv))
      (first20s <$> liftM ((osSpec (KAddr K) Node).query (.inr (.inl A))))).run st) at hz
    rw [simulateQ_map, simulateQ_spec_query, StateT.run_map, idealS_run_hid] at hz
    split_ifs at hz with h
    · simp only [Functor.map_map, support_map, Set.mem_image] at hz
      obtain ⟨y, -, rfl⟩ := hz
      exact hcv
    · simp only [map_pure, support_pure, Set.mem_singleton_iff] at hz
      rw [hz]
      exact hcv
  · change z ∈ support ((simulateQ (idealS (Sct := Node) (udPt K cv))
      (first20s <$> liftM ((osSpec (KAddr K) Node).query (.inr (.inr q))))).run st) at hz
    rw [simulateQ_map, simulateQ_spec_query, StateT.run_map, idealS_run_pub] at hz
    split_ifs at hz with h
    · simp only [map_pure, support_pure, Set.mem_singleton_iff] at hz
      rw [hz]
      exact hcv
    · simp only [Functor.map_map, support_map, Set.mem_image] at hz
      obtain ⟨y, hy, rfl⟩ := hz
      exact hasCv_of_peekS hcv hy

/-- **The ideal end over single compressions.** -/
theorem ideal_evalDistEqU {α : Type} (x : OracleComp (xuSpec K) α) (s : OCache)
    (m : Marks (KAddr K)) (hcv : s.cache (.blake2s (seedQuery S)) = some cv) :
    (fun z : α × StepState (KAddr K) => (z.1, projU z.2)) <$>
        (simulateQ (idealS (Sct := Node) (udPt K cv)) (simulateQ (wrapU K) x)).run
          ((s, ∅), m) =ᵈ
      (fun z : (α × Marks (KAddr K)) × OCache => (z.1.1, (pF z.2, z.1.2))) <$>
        runO ((simulateQ (udIdeal K S) x).run m) s := by
  have h₁ := evalDistEq_map_run_simulateQ_of_inv
    (idealS (Sct := Node) (udPt K cv) ∘ₛ wrapU K) (midU (udIdeal K S))
    (fun st => st.1.1.cache (.blake2s (seedQuery S)) = some cv) projU
    (fun t st hst z hz => idealS_wrapU_hasCv S cv t st hst z hz)
    (fun t st hst => ideal_stepU S cv t st hst) x ((s, ∅), m) hcv
  have h₂ := OracleComp.map_run_simulateQ_eq_of_query_map_eq (prodImpl (udIdeal K S))
    (midU (udIdeal K S)) pFm (fun t st => prodImpl_pFm _ t st) x (s, m)
  rw [QueryImpl.simulateQ_compose] at h₁
  rw [run_prodImpl, Functor.map_map] at h₂
  change Prod.map id projU <$> _ =ᵈ _
  refine h₁.trans ?_
  change (simulateQ (midU (udIdeal K S)) x).run (pFm (s, m)) =ᵈ _
  rw [← h₂]
  exact EvalDistEq.rfl

end Ideal

/-! ## The class of the hop -/

variable (K) in
/-- **The class of the hop**: the final compressions of BLAKE2s with the counter 106 whose block
is that of an address of `K` and a node. -/
noncomputable def udShape : Security.Compression.Query → Bool
  | .blake2s x => x.f && decide (x.t = counter 106) &&
      @decide (∃ (A : KAddr K) (X : Node), x.m = block (A.1.encode ++ X.toArray) 0)
        (Classical.propDecidable _)
  | .blake2b _ => false

theorem udShape_udPt (cv : Vector UInt32 8) (A : KAddr K) (x : Node) :
    udShape K (.blake2s (udPt K cv A x)) = true := by
  unfold udShape
  rw [Bool.and_eq_true, Bool.and_eq_true]
  exact ⟨⟨rfl, decide_eq_true rfl⟩, @decide_eq_true _ (Classical.propDecidable _) ⟨A, x, rfl⟩⟩

/-- The point of a challenge determines the address and the hidden input. -/
theorem udPt_inj {cv : Vector UInt32 8} {A A' : KAddr K} {x x' : Node}
    (h : udPt K cv A x = udPt K cv A' x') : A = A' ∧ x = x' := by
  have hm : (block (A.1.encode ++ x.toArray) 0 : Vector UInt32 16) =
      block (A'.1.encode ++ x'.toArray) 0 := congrArg Input.m h
  have hF := F_final_inj (S := zeroNode) hm
  injection hF with _ hA hk
  exact ⟨Subtype.ext hA, hk⟩

/-- One value of a uniform table is uniform. -/
theorem table_apply_uniform (A : Address) :
    (fun T : Address → Node => T A) <$> ($ᵗ (Address → Node) : ProbComp _) =ᵈ
      ($ᵗ Node : ProbComp Node) := by
  have h := update_evalDistEq (R := Node) A fun T : Address → Node => (pure (T A) : ProbComp Node)
  simp only [Function.update_self] at h
  rw [map_eq_bind_pure_comp]
  refine h.symm.trans ?_
  refine (EvalDistEq.bind_right _ fun u => OracleComp.EvalDistEq.bind_const _ _).trans ?_
  rw [bind_pure]

/-- A compression query is the point of a challenge for a uniform table of hidden inputs with
probability at most `2^-160`. -/
theorem prEvent_udPt_le (cv : Vector UInt32 8) (x : Security.Compression.Query) :
    Pr{let sec ← (fun (T : Address → Node) (A : KAddr K) => T A.1) <$>
        ($ᵗ (Address → Node) : ProbComp _)}[∃ A, x = .blake2s (udPt K cv A (sec A))] ≤
      1 / 2 ^ 160 := by
  rw [prEvent_map]
  by_cases hx : ∃ A k₀, x = .blake2s (udPt K cv A k₀)
  · obtain ⟨A₀, k₀, rfl⟩ := hx
    refine (prEvent_mono _ _ (fun T : Address → Node => T A₀.1 = k₀) fun T hT => ?_).trans ?_
    · obtain ⟨A, hA⟩ := hT
      obtain ⟨rfl, hk⟩ := udPt_inj (Security.Compression.Query.blake2s.inj hA)
      exact hk.symm
    · have h := (table_apply_uniform A₀.1).prEvent_eq fun k => k = k₀
      rw [prEvent_map] at h
      rw [h, SampleableType.prEvent_uniformSample_eq_singleton_natCard,
        WotsCAntichain.natCard_node, one_div, Nat.cast_pow, Nat.cast_ofNat]
  · refine le_of_eq_of_le (prEvent_eq_zero_of_forall_mem_support _ _ fun T _ hT => ?_) zero_le
    obtain ⟨A, hA⟩ := hT
    exact hx ⟨A, _, hA⟩

/-! ## The honest compressions outside the class -/

/-- A compression with the honest owner is outside the class. -/
def SafeOS {I Sct : Type} (cls : Security.Compression.Query → Bool) :
    (osSpec I Sct).Domain → Prop :=
  fun t => ∀ x, t = .inl (.inr (true, x)) → cls x = false

/-- In the ideal run of a program whose compressions with the honest owner are outside the
class, the logged points of the class are compression queries of the program. -/
theorem logOutside_idealS {I Sct : Type} [DecidableEq I] {pt : I → Sct → Input UInt32}
    {cls : Security.Compression.Query → Bool} {α : Type} {oa : OracleComp (osSpec I Sct) α}
    (h : AllQueriesSatisfy oa (SafeOS cls)) {st : StepState I} (hs : LogOutside cls st.1.1)
    {z : α × StepState I} (hz : z ∈ support ((simulateQ (idealS pt) oa).run st)) :
    LogOutside cls z.2.1.1 := by
  induction oa using OracleComp.inductionOn generalizing st with
  | pure a =>
    rw [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    rwa [hz]
  | query_bind t k ih =>
    rw [allQueriesSatisfy_query_bind_iff] at h
    rw [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at hz
    obtain ⟨y, hy, hz⟩ := hz
    refine ih y.1 (h.2 y.1) ?_ hz
    rcases idealS_log_cases t st hy with e | ⟨o, x, rfl, e⟩
    · intro e' he' hc
      rw [e] at he'
      exact hs e' he' hc
    · intro e' he' hc
      rw [e] at he'
      rcases List.mem_cons.mp he' with rfl | he'
      · cases o with
        | false => rfl
        | true => exact absurd hc (by rw [h.1 x rfl]; simp)
      · exact hs e' he' hc

variable (K) in
/-- An honest hash of the program is at a safe point. -/
def SafeXU (cls : Security.Compression.Query → Bool) : (xuSpec K).Domain → Prop :=
  fun t => ∀ p, t = .inl (.inr (.inl p)) → SafePt cls p

/-- A program whose honest hashes are at safe points makes, over single compressions, no
compression of the class with the honest owner. -/
theorem allQueriesSatisfy_liftM_osSpec {I Sct : Type} {cls : Security.Compression.Query → Bool}
    {α : Type} {y : OracleComp oSpec α} (h : AllQueriesSatisfy y (SafeO cls)) :
    AllQueriesSatisfy (liftM y : OracleComp (osSpec I Sct) α) (SafeOS cls) := by
  induction y using OracleComp.inductionOn with
  | pure a => exact allQueriesSatisfy_pure _ _
  | query_bind t k ih =>
    rw [allQueriesSatisfy_query_bind_iff] at h
    rw [liftM_bind]
    refine allQueriesSatisfy_bind ?_ fun u => ih u (h.2 u)
    change AllQueriesSatisfy (liftM ((osSpec I Sct).query (.inl t))) _
    exact (allQueriesSatisfy_query_iff _ _).2 fun x hx => h.1 x (Sum.inl.inj hx)

theorem safeOS_wrapU {cls : Security.Compression.Query → Bool} {α : Type}
    {x : OracleComp (xuSpec K) α} (h : AllQueriesSatisfy x (SafeXU K cls)) :
    AllQueriesSatisfy (simulateQ (wrapU K) x) (SafeOS (I := KAddr K) (Sct := Node) cls) := by
  refine h.simulateQ fun t ht => ?_
  rcases t with (n | p | y) | A | q
  · exact allQueriesSatisfy_liftM_osSpec
      ((allQueriesSatisfy_query_iff _ _).2 fun x hx => by cases hx)
  · exact allQueriesSatisfy_liftM_osSpec (ht p rfl)
  · exact allQueriesSatisfy_liftM_osSpec
      ((allQueriesSatisfy_query_iff _ _).2 fun x hx => by cases hx)
  · exact (allQueriesSatisfy_map_iff _ _ _).2
      ((allQueriesSatisfy_query_iff _ _).2 fun x hx => by cases hx)
  · exact (allQueriesSatisfy_map_iff _ _ _).2
      ((allQueriesSatisfy_query_iff _ _).2 fun x hx => by cases hx)

/-! ## The hop -/

attribute [irreducible] udShape

/-- The expectation of a functional of the log, from the ideal run to the ideal end. -/
theorem tsum_ideal_log {α : Type} (c : List (Bool × Security.Compression.Query) → ℝ≥0∞)
    {X : ProbComp (α × StepState (KAddr K))} {Y : ProbComp ((α × Marks (KAddr K)) × OCache)}
    (hW : (fun z : α × StepState (KAddr K) => (z.1, projU z.2)) <$> X =ᵈ
      (fun z : (α × Marks (KAddr K)) × OCache => (z.1.1, (pF z.2, z.1.2))) <$> Y)
    (hc : ∀ z ∈ support X, c z.2.1.1.log = c (pF z.2.1.1).log) :
    ∑' z, Pr{let u ← X}[u = z] * c z.2.1.1.log =
      ∑' z, Pr{let u ← (fun z : (α × Marks (KAddr K)) × OCache => (z.1.1, z.2)) <$> Y}[u = z] *
        c (pF z.2).log := by
  rw [tsum_prEvent_mul_congr_of_support X hc]
  have h := tsum_prEvent_mul_congr_of_evalDistEq hW
    fun y : α × (OCache × Marks (KAddr K)) => c y.2.1.log
  have hr := tsum_prEvent_map_mul Y
    (fun z : (α × Marks (KAddr K)) × OCache => (z.1.1, z.2)) fun y : α × OCache => c (pF y.2).log
  exact h.trans hr.symm

/-- **The hop of SM-UD from a state that holds the chaining value after the seed block**, for a
program whose honest hashes make no compression of the class. With a uniform table of hidden
inputs, an event of the output and the logged compression queries of the program in the real
end is at most the event in the ideal end, plus `2^-160` times the expected number of logged
compression queries of the class in the ideal end. -/
theorem prEvent_udReal_le (S : Node) {α : Type} (x : OracleComp (xuSpec K) α)
    (hx : AllQueriesSatisfy x (SafeXU K (udShape K))) {cv : Vector UInt32 8} {s₁ : OCache}
    (hcv : s₁.cache (.blake2s (seedQuery S)) = some cv) (hcov : s₁.Covered)
    (hout : LogOutside (udShape K) s₁)
    (P : α × List (Bool × Security.Compression.Query) → Prop) :
    Pr{let z ← ($ᵗ (Address → Node) : ProbComp _) >>= fun T =>
        runO ((simulateQ (udReal K S T) x).run' fun _ => none) s₁}[P (z.1, (pF z.2).log)] ≤
      Pr{let z ← runO ((simulateQ (udIdeal K S) x).run' fun _ => none) s₁}[
          P (z.1, (pF z.2).log)] +
        1 / 2 ^ 160 *
          ∑' z, Pr{let u ← runO ((simulateQ (udIdeal K S) x).run' fun _ => none) s₁}[u = z] *
            ((pF z.2).log.countP fun e => udShape K e.2 : ℕ) := by
  set Q := simulateQ (wrapU K) x
  set X := (simulateQ (idealS (Sct := Node) (udPt K cv)) Q).run ((s₁, ∅), fun _ => none) with hX
  have hinj : ∀ (i i' : KAddr K) (s s' : Node), udPt K cv i s = udPt K cv i' s' → i = i' :=
    fun _ _ _ _ h => (udPt_inj h).1
  have hH := prEvent_realS_le_ideal_add (pt := udPt K cv)
    (ms := (fun (T : Address → Node) (A : KAddr K) => T A.1) <$>
      ($ᵗ (Address → Node) : ProbComp _))
    (ε := 1 / 2 ^ 160) (udShape K) hinj (prEvent_udPt_le cv) (udShape_udPt cv) Q s₁ hcov
    (fun y => P (y.1, y.2.filter fun e => !e.1))
  -- The real end.
  have hreal : ∀ T : Address → Node,
      Pr{let z ← runO ((simulateQ (udReal K S T) x).run' fun _ => none) s₁}[
        P (z.1, (pF z.2).log)] =
      Pr{let z ← (simulateQ (realS (udPt K cv) fun A => T A.1) Q).run (s₁, fun _ => none)}[
        P (z.1, z.2.1.log.filter fun e => !e.1)] := fun T => by
    have h := (real_evalDistEqU S T cv x s₁ (fun _ => none) hcv).prEvent_eq
      fun y : α × (OCache × Marks (KAddr K)) => P (y.1, y.2.1.log)
    rw [prEvent_map, prEvent_map] at h
    rw [StateT.run'_eq, runO_map, prEvent_map]
    exact h.symm
  have e1 : Pr{let z ← (($ᵗ (Address → Node) : ProbComp _) >>= fun T =>
        runO ((simulateQ (udReal K S T) x).run' fun _ => none) s₁)}[P (z.1, (pF z.2).log)] =
      Pr{let z ← (((fun (T : Address → Node) (A : KAddr K) => T A.1) <$>
        ($ᵗ (Address → Node) : ProbComp _)) >>= fun sec =>
          (simulateQ (realS (udPt K cv) sec) Q).run (s₁, fun _ => none))}[
        P (z.1, z.2.1.log.filter fun e => !e.1)] := by
    rw [bind_map_left, prEvent_bind_eq_tsum, prEvent_bind_eq_tsum]
    exact tsum_congr fun T => by rw [hreal T]
  -- The ideal end.
  have hW : (fun z : α × StepState (KAddr K) => (z.1, projU z.2)) <$> X =ᵈ
      (fun z : (α × Marks (KAddr K)) × OCache => (z.1.1, (pF z.2, z.1.2))) <$>
        runO ((simulateQ (udIdeal K S) x).run fun _ => none) s₁ :=
    ideal_evalDistEqU S cv x s₁ (fun _ => none) hcv
  have e2 : Pr{let z ← X}[P (z.1, z.2.1.1.log.filter fun e => !e.1)] =
      Pr{let z ← runO ((simulateQ (udIdeal K S) x).run' fun _ => none) s₁}[
        P (z.1, (pF z.2).log)] := by
    have h := hW.prEvent_eq fun y : α × (OCache × Marks (KAddr K)) => P (y.1, y.2.1.log)
    rw [prEvent_map, prEvent_map] at h
    rw [StateT.run'_eq, runO_map, prEvent_map]
    exact h
  have key : ∀ c : List (Bool × Security.Compression.Query) → ℝ≥0∞,
      (∀ z ∈ support X, c z.2.1.1.log = c (pF z.2.1.1).log) →
      ∑' z, Pr{let u ← X}[u = z] * c z.2.1.1.log =
        ∑' z, Pr{let u ← runO ((simulateQ (udIdeal K S) x).run' fun _ => none) s₁}[u = z] *
          c (pF z.2).log := by
    intro c hc
    rw [StateT.run'_eq, runO_map]
    exact tsum_ideal_log c hW hc
  have e3 := key (fun l => ((l.countP fun e => udShape K e.2 : ℕ) : ℝ≥0∞)) fun z hz => by
    have hlo : LogOutside (udShape K) z.2.1.1 :=
      logOutside_idealS (pt := udPt K cv) (st := ((s₁, ∅), fun _ => none))
        (safeOS_wrapU hx) hout hz
    have hcnt : (z.2.1.1.log.countP fun e => udShape K e.2) =
        (z.2.1.1.log.filter fun e => !e.1).countP fun e => udShape K e.2 := by
      rw [List.countP_filter]
      refine List.countP_congr fun e he => ?_
      have h1 := hlo e he
      cases hc : udShape K e.2
      · simp
      · simp [h1 hc]
    exact congrArg (fun n : ℕ => (n : ℝ≥0∞)) hcnt
  rw [e1, ← e2, ← e3]
  simpa only [prEvent_norm] using hH

/-- **The reverse direction of the hop of SM-UD**: an event of the output and the logged
compression queries of the program in the ideal end is at most the event in the real end, plus
`2^-160` times the expected number of logged compression queries of the class in the ideal
end. -/
theorem prEvent_udIdeal_le (S : Node) {α : Type} (x : OracleComp (xuSpec K) α)
    (hx : AllQueriesSatisfy x (SafeXU K (udShape K))) {cv : Vector UInt32 8} {s₁ : OCache}
    (hcv : s₁.cache (.blake2s (seedQuery S)) = some cv) (hcov : s₁.Covered)
    (hout : LogOutside (udShape K) s₁)
    (P : α × List (Bool × Security.Compression.Query) → Prop) :
    Pr{let z ← runO ((simulateQ (udIdeal K S) x).run' fun _ => none) s₁}[
          P (z.1, (pF z.2).log)] ≤
      Pr{let z ← ($ᵗ (Address → Node) : ProbComp _) >>= fun T =>
        runO ((simulateQ (udReal K S T) x).run' fun _ => none) s₁}[P (z.1, (pF z.2).log)] +
        1 / 2 ^ 160 *
          ∑' z, Pr{let u ← runO ((simulateQ (udIdeal K S) x).run' fun _ => none) s₁}[u = z] *
            ((pF z.2).log.countP fun e => udShape K e.2 : ℕ) := by
  set Q := simulateQ (wrapU K) x
  set X := (simulateQ (idealS (Sct := Node) (udPt K cv)) Q).run ((s₁, ∅), fun _ => none) with hX
  have hinj : ∀ (i i' : KAddr K) (s s' : Node), udPt K cv i s = udPt K cv i' s' → i = i' :=
    fun _ _ _ _ h => (udPt_inj h).1
  have hH := prEvent_idealS_le_real_add (pt := udPt K cv)
    (ms := (fun (T : Address → Node) (A : KAddr K) => T A.1) <$>
      ($ᵗ (Address → Node) : ProbComp _))
    (ε := 1 / 2 ^ 160) (udShape K) hinj (prEvent_udPt_le cv) (udShape_udPt cv) Q s₁ hcov
    (fun y => P (y.1, y.2.filter fun e => !e.1))
  -- The real end.
  have hreal : ∀ T : Address → Node,
      Pr{let z ← runO ((simulateQ (udReal K S T) x).run' fun _ => none) s₁}[
        P (z.1, (pF z.2).log)] =
      Pr{let z ← (simulateQ (realS (udPt K cv) fun A => T A.1) Q).run (s₁, fun _ => none)}[
        P (z.1, z.2.1.log.filter fun e => !e.1)] := fun T => by
    have h := (real_evalDistEqU S T cv x s₁ (fun _ => none) hcv).prEvent_eq
      fun y : α × (OCache × Marks (KAddr K)) => P (y.1, y.2.1.log)
    rw [prEvent_map, prEvent_map] at h
    rw [StateT.run'_eq, runO_map, prEvent_map]
    exact h.symm
  have e1 : Pr{let z ← (($ᵗ (Address → Node) : ProbComp _) >>= fun T =>
        runO ((simulateQ (udReal K S T) x).run' fun _ => none) s₁)}[P (z.1, (pF z.2).log)] =
      Pr{let z ← (((fun (T : Address → Node) (A : KAddr K) => T A.1) <$>
        ($ᵗ (Address → Node) : ProbComp _)) >>= fun sec =>
          (simulateQ (realS (udPt K cv) sec) Q).run (s₁, fun _ => none))}[
        P (z.1, z.2.1.log.filter fun e => !e.1)] := by
    rw [bind_map_left, prEvent_bind_eq_tsum, prEvent_bind_eq_tsum]
    exact tsum_congr fun T => by rw [hreal T]
  -- The ideal end.
  have hW : (fun z : α × StepState (KAddr K) => (z.1, projU z.2)) <$> X =ᵈ
      (fun z : (α × Marks (KAddr K)) × OCache => (z.1.1, (pF z.2, z.1.2))) <$>
        runO ((simulateQ (udIdeal K S) x).run fun _ => none) s₁ :=
    ideal_evalDistEqU S cv x s₁ (fun _ => none) hcv
  have e2 : Pr{let z ← X}[P (z.1, z.2.1.1.log.filter fun e => !e.1)] =
      Pr{let z ← runO ((simulateQ (udIdeal K S) x).run' fun _ => none) s₁}[
        P (z.1, (pF z.2).log)] := by
    have h := hW.prEvent_eq fun y : α × (OCache × Marks (KAddr K)) => P (y.1, y.2.1.log)
    rw [prEvent_map, prEvent_map] at h
    rw [StateT.run'_eq, runO_map, prEvent_map]
    exact h
  have key : ∀ c : List (Bool × Security.Compression.Query) → ℝ≥0∞,
      (∀ z ∈ support X, c z.2.1.1.log = c (pF z.2.1.1).log) →
      ∑' z, Pr{let u ← X}[u = z] * c z.2.1.1.log =
        ∑' z, Pr{let u ← runO ((simulateQ (udIdeal K S) x).run' fun _ => none) s₁}[u = z] *
          c (pF z.2).log := by
    intro c hc
    rw [StateT.run'_eq, runO_map]
    exact tsum_ideal_log c hW hc
  have e3 := key (fun l => ((l.countP fun e => udShape K e.2 : ℕ) : ℝ≥0∞)) fun z hz => by
    have hlo : LogOutside (udShape K) z.2.1.1 :=
      logOutside_idealS (pt := udPt K cv) (st := ((s₁, ∅), fun _ => none))
        (safeOS_wrapU hx) hout hz
    have hcnt : (z.2.1.1.log.countP fun e => udShape K e.2) =
        (z.2.1.1.log.filter fun e => !e.1).countP fun e => udShape K e.2 := by
      rw [List.countP_filter]
      refine List.countP_congr fun e he => ?_
      have h1 := hlo e he
      cases hc : udShape K e.2
      · simp
      · simp [h1 hc]
    exact congrArg (fun n : ℕ => (n : ℝ≥0∞)) hcnt
  rw [e1, ← e2, ← e3]
  simpa only [prEvent_norm] using hH

end Ud

end BonsaiProof.Compression
