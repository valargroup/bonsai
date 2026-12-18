import BonsaiProof.Compression.HiddenWalk
import BonsaiProof.Compression.FBlock
import BonsaiProof.Compression.OpenHit

/-!
# The chains of the one-time keys as hidden walks

The oracles of `BonsaiProof/Compression/HiddenWalk.lean` for the chains of the one-time keys of
Bonsai. A chain is a position and one of its 53 chain indices; the step `k` of the chain
`(p, c)` is the final compression of F at the address `p.chainStep c k`, after the chaining
value of the seed block.

- `Chain`, `wkPt cv`, `ptInj_wkPt`, `udShape_wkPt`, `prEvent_wkPt_le`: the point of a step; the
  points of different steps below `chainSteps` are different, they are of the class of the
  chains, and a uniform cell has a fixed point with probability at most `2^-160`.
- `wnSpec`, `xwSpec`, `liftW`: the oracles of a program with walks, with nodes as values.
- `wrapW`: the program over single compressions and the oracles of the walks.
- `NCells`, `WMarks`, `wkReal S`: **the real end**, over the oracles of the proof: the first cell
  of a walk is a uniform node, a later cell is the honest hash F of the cell before it, and a
  public evaluation is an honest hash F.
- `real_evalDistEqW`: the real handler of `HiddenWalk.lean` on the wrapped program is the real
  end with a lazily sampled compression function, on the output, the table, the log entries of
  the compression queries of the program, the cells as nodes and the marks.
- `prEvent_wkReal_le_bad`: **the hop of the chains**, for an event of the real end that implies
  `BadW` on every ideal run: at most `2^-160` times the expected number of logged points of the
  class of the chains in the ideal run.
- `SafeXW`, `safeOW_wrapW`, `prEvent_wkReal_le_bad'`: for a program whose honest hashes make no
  compression of the class, the count is that of the compression queries of the program.
-/

open OracleSpec OracleComp ENNReal

namespace BonsaiProof.Compression

open BonsaiSpec BonsaiSpec.Scheme BonsaiSpec.Concrete.Blake2 BonsaiSpec.Security
  BonsaiSpec.Security.Compression BonsaiSpec.Security.Notions BonsaiProof.Scheme
  BonsaiProof.StandardModel BonsaiProof.ROM

/-! ## The points of the steps -/

/-- A chain of a one-time key: its position and its chain index. -/
abbrev Chain : Type := Position × Fin 53

/-- The point of the step `k` of a chain with the cell `u`: the final compression of F at the
address of the step and the first 20 digest bytes of the cell, after the chaining value `cv`. -/
def wkPt (cv : Vector UInt32 8) (i : Chain) (k : ℕ) (u : Vector UInt32 8) : Input UInt32 :=
  ⟨cv, fBlock (i.1.chainStep i.2 k) (first20s u), counter 106, true⟩

/-- The points of different steps below `chainSteps` are different. -/
theorem ptInj_wkPt (cv : Vector UInt32 8) : PtInj (wkPt cv) chainSteps := by
  intro a a' r r' hlt hlt' h
  have hm : fBlock (a.1.1.chainStep a.1.2 a.2) (first20s r) =
      fBlock (a'.1.1.chainStep a'.1.2 a'.2) (first20s r') := congrArg Input.m h
  obtain ⟨hA, -⟩ := fBlock_inj hm
  have h7 : chainSteps < 2 ^ 32 := by decide
  obtain ⟨hp, hc, hk⟩ := Collection.chainStep_injective (by omega) (by omega)
    (hlt.trans h7) (hlt'.trans h7) hA
  exact Prod.ext (Prod.ext hp (Fin.ext hc)) hk

/-- The point of a step is of the class of the chains. -/
theorem udShape_wkPt (cv : Vector UInt32 8) (a : Chain × ℕ) (u : Vector UInt32 8) :
    udShape chainK (.blake2s (wkPt cv a.1 a.2 u)) = true :=
  udShape_udPt (K := chainK) cv ⟨a.1.1.chainStep a.1.2 a.2, rfl⟩ (first20s u)

/-- A compression query is the point of a step for a uniform cell with probability at most
`2^-160`. -/
theorem prEvent_wkPt_le (cv : Vector UInt32 8) (a : Chain × ℕ)
    (x : Security.Compression.Query) :
    Pr{let u ← ($ᵗ Vector UInt32 8 : ProbComp _)}[x = .blake2s (wkPt cv a.1 a.2 u)] ≤
      1 / 2 ^ 160 := by
  by_cases hx : ∃ u₀, x = .blake2s (wkPt cv a.1 a.2 u₀)
  · obtain ⟨u₀, rfl⟩ := hx
    refine (prEvent_mono _ _ (fun u => first20s u = first20s u₀) fun u hu => ?_).trans
      (prEvent_first20s_le _)
    have hm : fBlock (a.1.1.chainStep a.1.2 a.2) (first20s u₀) =
        fBlock (a.1.1.chainStep a.1.2 a.2) (first20s u) :=
      congrArg Input.m (Security.Compression.Query.blake2s.inj hu)
    exact (fBlock_inj hm).2.symm
  · refine le_of_eq_of_le (prEvent_eq_zero_of_forall_mem_support _ _ fun u _ hu => ?_) zero_le
    exact hx ⟨u, hu⟩

/-! ## The oracles of a program with walks -/

/-- The oracles of the walks with nodes as values: to make a cell, to reveal a cell, and the
public evaluation of F at a step. -/
abbrev wnSpec : OracleSpec ((Chain × ℕ) ⊕ ((Chain × ℕ) ⊕ (Chain × ℕ) × Node)) :=
  ((Chain × ℕ) →ₒ Unit) + (((Chain × ℕ) →ₒ Node) + ((Chain × ℕ) × Node →ₒ Node))

/-- The oracles of the proof and the oracles of the walks. -/
abbrev xwSpec := xSpec + wnSpec

/-- A computation over the oracles of the proof, among the oracles of the walks. -/
def liftW : OracleComp xSpec →ᵐ OracleComp xwSpec := MonadHom.ofLift _ _

/-- The program over single compressions and the oracles of the walks. A revealed cell is read
as a node, and a public evaluation at a node is at a cell with that node. -/
def wrapW : QueryImpl xwSpec (OracleComp (owSpec Chain)) :=
  ⟨fun t => match t with
    | .inl t => liftM (rhoO t)
    | .inr (.inl a) => liftM ((owSpec Chain).query (.inr (.inl a)))
    | .inr (.inr (.inl a)) =>
      first20s <$> liftM ((owSpec Chain).query (.inr (.inr (.inl a))))
    | .inr (.inr (.inr q)) =>
      first20s <$> liftM ((owSpec Chain).query (.inr (.inr (.inr (q.1, stateOfNode q.2)))))⟩

/-- The cells of the real end, as nodes. -/
abbrev NCells : Type := Chain × ℕ → Option Node

/-- The state of the real end: the cells and the marks of the public steps. -/
abbrev WMarks : Type := NCells × (Chain × ℕ → Bool)

/-- Whether a cell of the real end was made. -/
def madeN (nd : NCells) (a : Chain × ℕ) : Bool := (nd a).isSome

/-- The monad of the real end: the cells and the marks, over the oracles of the proof. -/
abbrev MW := StateT WMarks (OracleComp xSpec)

/-- The real step that makes a cell: a uniform node for the first cell of a walk, and the
honest hash F of the cell before it for a later one. -/
def wkMk (S : Node) (m : WMarks) : Chain × ℕ → OracleComp xSpec (Unit × WMarks)
  | (i, 0) => (fun y : Node => ((), (Function.update m.1 (i, 0) (some y), m.2))) <$>
      (liftM ($ᵗ Node : ProbComp Node) : OracleComp xSpec Node)
  | (i, k + 1) =>
    match m.1 (i, k) with
    | some x => (fun y => ((), (Function.update m.1 (i, k + 1) (some y), m.2))) <$>
        hashesX.F S (i.1.chainStep i.2 k) x
    | none => pure ((), m)

/-- **The real end**: the cells of a walk are the chain values of F from a uniform node, by
honest hashes. -/
def wkReal (S : Node) : QueryImpl xwSpec MW :=
  ⟨fun t => match t with
    | .inl t => StateT.mk fun m => (fun a => (a, m)) <$> liftM (xSpec.query t)
    | .inr (.inl a) => StateT.mk fun m =>
        if okMk chainSteps (madeN m.1) m.2 a = true then wkMk S m a else pure ((), m)
    | .inr (.inr (.inl a)) => StateT.mk fun m =>
        if madeN m.1 a = true ∧ madeN m.1 (nx a) = false then
          pure ((m.1 a).getD junkN, (m.1, Function.update m.2 a true))
        else pure (junkN, m)
    | .inr (.inr (.inr q)) => StateT.mk fun m =>
        if okPub chainSteps (madeN m.1) q.1 = true then
          (fun y => (y, (m.1, Function.update m.2 q.1 true))) <$>
            hashesX.F S (q.1.1.1.chainStep q.1.1.2 q.1.2) q.2
        else pure (junkN, m)⟩

/-! ## The real handler on a program without walks -/

theorem run_simulateQ_realW_liftM {I : Type} [DecidableEq I]
    (pt : I → ℕ → Vector UInt32 8 → Input UInt32) (n : ℕ) {α : Type} (x : OracleComp oSpec α)
    (st : WState I) :
    (simulateQ (realW pt n) (liftM x : OracleComp (owSpec I) α)).run st =
      (fun z => (z.1, ((z.2, st.1.2), st.2))) <$>
        (simulateQ (ownedRomImpl Bool compSpec) x).run st.1.1 := by
  have e : simulateQ (realW pt n) (liftM x : OracleComp (owSpec I) α) =
      simulateQ (⟨fun t => realW pt n (.inl t)⟩ :
        QueryImpl oSpec (StateT (WState I) ProbComp)) x :=
    QueryImpl.simulateQ_liftM_eq_of_query _ _ (fun t => simulateQ_spec_query _ (Sum.inl t)) x
  rw [e]
  clear e
  induction x using OracleComp.inductionOn generalizing st with
  | pure a => simp
  | query_bind t k ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
    change (realW pt n (.inl t)).run st >>= _ = _
    rw [realW_run_inl]
    refine (bind_map_left _ _ _).trans ((bind_congr fun z => ?_).trans (map_bind _ _ _).symm)
    exact ih z.1 ((z.2, st.1.2), st.2)

/-! ## The real end over single compressions -/

/-- The cells as nodes. -/
def projC (d : (cellSpec Chain).QueryCache) : NCells := fun a => (d a).map first20s

/-- The state of the real run as a state of the real end, without the log entries of the honest
compressions. -/
def projW (st : WState Chain) : OCache × WMarks := (pF st.1.1, (projC st.1.2, st.2))

/-- The state of the real end without the log entries of the honest compressions. -/
def pFw (st : OCache × WMarks) : OCache × WMarks := (pF st.1, st.2)

theorem madeN_projC (d : (cellSpec Chain).QueryCache) : madeN (projC d) = madeC d := by
  funext a
  unfold madeN madeC projC
  cases d a <;> rfl

theorem projC_cacheQuery (d : (cellSpec Chain).QueryCache) (a : Chain × ℕ)
    (u : Vector UInt32 8) :
    projC (d.cacheQuery a u) = Function.update (projC d) a (some (first20s u)) := by
  funext b
  unfold projC
  by_cases e : b = a
  · subst e
    rw [QueryCache.cacheQuery_self, Function.update_self]
    rfl
  · rw [QueryCache.cacheQuery_of_ne _ _ e, Function.update_of_ne e]

/-- A step of the real end reads the log of the honest compressions only to extend it. -/
theorem prodImpl_pFw (inner : QueryImpl xwSpec MW) (t : xwSpec.Domain)
    (st : OCache × WMarks) :
    Prod.map id pFw <$> (prodImpl inner t).run st =
      Prod.map id pFw <$> (prodImpl inner t).run (pFw st) := by
  change Prod.map id pFw <$> (fun z => (z.1.1, (z.2, z.1.2))) <$> runO ((inner t).run st.2) st.1 =
    Prod.map id pFw <$> (fun z => (z.1.1, (z.2, z.1.2))) <$> runO ((inner t).run st.2) (pF st.1)
  have h := congrArg (fun p => (fun z : (_ × WMarks) × OCache =>
    (z.1.1, (z.2, z.1.2))) <$> p) (runO_pF ((inner t).run st.2) st.1)
  simp only [Functor.map_map, Prod.map_apply, Prod.map_fst, Prod.map_snd, id_eq, pFw] at h ⊢
  exact h

/-- The handler of the real end with the log entries of the compression queries of the program
only. -/
noncomputable def midW (inner : QueryImpl xwSpec MW) :
    QueryImpl xwSpec (StateT (OCache × WMarks) ProbComp) :=
  ⟨fun t => StateT.mk fun st => Prod.map id pFw <$> (prodImpl inner t).run st⟩

theorem first20s_getD (o : Option (Vector UInt32 8)) :
    first20s (o.getD junkS) = (o.map first20s).getD junkN := by
  cases o <;> rfl

/-- **An honest hash F as a lookup**, from a table that holds the chaining value after the seed
block, on the output and the table without the log entries of the honest compressions. -/
theorem runO_F_peek (S : Node) (A : Address) (x : Node) {cv : Vector UInt32 8} {s : OCache}
    (hcv : s.cache (.blake2s (seedQuery S)) = some cv) {β : Type} (G : Node → OCache → β) :
    (fun z : Node × OCache => G z.1 (pF z.2)) <$> runO (hashesX.F S A x) (pF s) =
      (fun z : Vector UInt32 8 × OCache => G (first20s z.1) (pF z.2)) <$>
        peekS ⟨cv, fBlock A x, counter 106, true⟩ s := by
  have hcv' : (pF s).cache (.blake2s (seedQuery S)) = some cv := hcv
  have h1 := congrArg (fun p => (fun w : Node × OCache => G w.1 w.2) <$> p)
    (runO_F_pF S A x hcv')
  have h2 := congrArg (fun p => (fun w : Vector UInt32 8 × OCache => G (first20s w.1) w.2) <$> p)
    (peekS_pF ⟨cv, fBlock A x, counter 106, true⟩ s)
  simp only [Functor.map_map] at h1 h2
  exact h1.trans h2.symm

section Real

variable (S : Node) (cv : Vector UInt32 8)

theorem real_stepW (t : xwSpec.Domain) (st : WState Chain)
    (hcv : st.1.1.cache (.blake2s (seedQuery S)) = some cv) :
    Prod.map id projW <$> ((realW (wkPt cv) chainSteps ∘ₛ wrapW) t).run st =ᵈ
      (midW (wkReal S) t).run (projW st) := by
  change _ =ᵈ Prod.map id pFw <$> (prodImpl (wkReal S) t).run (projW st)
  rcases t with t | a | a | q
  · change Prod.map id projW <$> (simulateQ (realW (wkPt cv) chainSteps)
        (liftM (rhoO t))).run st =ᵈ
      Prod.map id pFw <$> (fun z => (z.1.1, (z.2, z.1.2))) <$>
        runO ((fun a => (a, (projC st.1.2, st.2))) <$> liftM (xSpec.query t)) (pF st.1.1)
    rw [run_simulateQ_realW_liftM, runO_map, runO_query]
    have h := congrArg (fun p => (fun z : _ × OCache => (z.1, (z.2, (projC st.1.2, st.2)))) <$> p)
      (run_ownedRomImpl_pF (rhoO t) st.1.1)
    simp only [Functor.map_map, Prod.map_apply, Prod.map_fst, Prod.map_snd, id_eq, pFw,
      projW] at h ⊢
    rw [h]
  · change Prod.map id projW <$> (simulateQ (realW (wkPt cv) chainSteps)
        (liftM ((owSpec Chain).query (.inr (.inl a))))).run st =ᵈ
      Prod.map id pFw <$> (fun z => (z.1.1, (z.2, z.1.2))) <$>
        runO (if okMk chainSteps (madeN (projC st.1.2)) st.2 a = true then
          wkMk S (projC st.1.2, st.2) a else pure ((), (projC st.1.2, st.2))) (pF st.1.1)
    rw [simulateQ_spec_query, realW_run_mk, madeN_projC]
    by_cases hok : okMk chainSteps (madeC st.1.2) st.2 a = true
    · simp only [hok, ↓reduceIte]
      obtain ⟨i, _ | k⟩ := a
      · simp only [realMk, wkMk, runO_map, runO_liftM, Functor.map_map, Prod.map_apply, id_eq,
          projW, pFw, projC_cacheQuery, pF_pF]
        have e := first20s_uniform.map fun y : Node =>
          ((), (pF st.1.1, (Function.update (projC st.1.2) (i, 0) (some y), st.2)))
        rw [Functor.map_map] at e
        exact e
      · cases hr : st.1.2 (i, k) with
        | none =>
          have hn : projC st.1.2 (i, k) = none := by simp [projC, hr]
          simp only [realMk, wkMk, hr, hn, runO_pure, map_pure, Prod.map_apply, id_eq, projW,
            pFw, pF_pF]
          exact EvalDistEq.rfl
        | some r =>
          have hn : projC st.1.2 (i, k) = some (first20s r) := by simp [projC, hr]
          have key := runO_F_peek S (i.1.chainStep i.2 k) (first20s r) hcv
            (G := fun y c => ((), (c, (Function.update (projC st.1.2) (i, k + 1) (some y), st.2))))
          simp only [realMk, wkMk, hr, hn, runO_map, Functor.map_map, Prod.map_apply, id_eq,
            projW, pFw, projC_cacheQuery]
          rw [key]
          exact EvalDistEq.rfl
    · simp only [hok, Bool.false_eq_true, ↓reduceIte, runO_pure, map_pure, Prod.map_apply,
        id_eq, projW, pFw, pF_pF]
      exact EvalDistEq.rfl
  · change Prod.map id projW <$> (simulateQ (realW (wkPt cv) chainSteps)
        (first20s <$> liftM ((owSpec Chain).query (.inr (.inr (.inl a)))))).run st =ᵈ
      Prod.map id pFw <$> (fun z => (z.1.1, (z.2, z.1.2))) <$>
        runO (if madeN (projC st.1.2) a = true ∧ madeN (projC st.1.2) (nx a) = false then
          pure (((projC st.1.2) a).getD junkN, (projC st.1.2, Function.update st.2 a true))
          else pure (junkN, (projC st.1.2, st.2))) (pF st.1.1)
    rw [simulateQ_map, simulateQ_spec_query, StateT.run_map, realW_run_get, madeN_projC]
    by_cases hg : madeC st.1.2 a = true ∧ madeC st.1.2 (nx a) = false
    · simp only [hg.1, hg.2, and_self, ↓reduceIte, runO_pure, map_pure, Prod.map_apply, id_eq,
        projW, pFw, pF_pF, first20s_getD]
      exact EvalDistEq.rfl
    · simp only [hg, ↓reduceIte, runO_pure, map_pure, Prod.map_apply, id_eq, projW, pFw, pF_pF]
      exact EvalDistEq.rfl
  · change Prod.map id projW <$> (simulateQ (realW (wkPt cv) chainSteps)
        (first20s <$> liftM ((owSpec Chain).query
          (.inr (.inr (.inr (q.1, stateOfNode q.2))))))).run st =ᵈ
      Prod.map id pFw <$> (fun z => (z.1.1, (z.2, z.1.2))) <$>
        runO (if okPub chainSteps (madeN (projC st.1.2)) q.1 = true then
          (fun y => (y, (projC st.1.2, Function.update st.2 q.1 true))) <$>
            hashesX.F S (q.1.1.1.chainStep q.1.1.2 q.1.2) q.2
          else pure (junkN, (projC st.1.2, st.2))) (pF st.1.1)
    rw [simulateQ_map, simulateQ_spec_query, StateT.run_map, realW_run_pub, madeN_projC]
    unfold pubW
    by_cases hg : okPub chainSteps (madeC st.1.2) q.1 = true
    · have key := runO_F_peek S (q.1.1.1.chainStep q.1.1.2 q.1.2) q.2 hcv
        (G := fun y c => (y, (c, (projC st.1.2, Function.update st.2 q.1 true))))
      simp only [hg, ↓reduceIte, runO_map, Functor.map_map, Prod.map_apply, id_eq, projW, pFw,
        wkPt, first20s_stateOfNode]
      rw [key]
    · simp only [hg, Bool.false_eq_true, ↓reduceIte, runO_pure, map_pure, Prod.map_apply, id_eq,
        projW, pFw, pF_pF]
      exact EvalDistEq.rfl

theorem realW_wrapW_hasCv (t : xwSpec.Domain) (st : WState Chain)
    (hcv : st.1.1.cache (.blake2s (seedQuery S)) = some cv)
    (z : xwSpec.Range t × WState Chain)
    (hz : z ∈ support (((realW (wkPt cv) chainSteps ∘ₛ wrapW) t).run st)) :
    z.2.1.1.cache (.blake2s (seedQuery S)) = some cv := by
  rcases t with t | a | a | q
  · change z ∈ support ((simulateQ (realW (wkPt cv) chainSteps) (liftM (rhoO t))).run st) at hz
    rw [run_simulateQ_realW_liftM, support_map] at hz
    obtain ⟨y, hy, rfl⟩ := hz
    exact hasCv_of_ownedRomImpl _ hcv hy
  · change z ∈ support ((simulateQ (realW (wkPt cv) chainSteps)
      (liftM ((owSpec Chain).query (.inr (.inl a))))).run st) at hz
    rw [simulateQ_spec_query, realW_run_mk] at hz
    by_cases hok : okMk chainSteps (madeC st.1.2) st.2 a = true
    · simp only [hok, ↓reduceIte] at hz
      obtain ⟨i, _ | k⟩ := a
      · simp only [realMk, support_map, Set.mem_image] at hz
        obtain ⟨u, -, rfl⟩ := hz
        exact hcv
      · cases hr : st.1.2 (i, k) with
        | none =>
          simp only [realMk, hr, support_pure, Set.mem_singleton_iff] at hz
          rw [hz]
          exact hcv
        | some r =>
          simp only [realMk, hr, support_map, Set.mem_image] at hz
          obtain ⟨y, hy, rfl⟩ := hz
          exact hasCv_of_peekS hcv hy
    · simp only [hok, Bool.false_eq_true, ↓reduceIte, support_pure,
        Set.mem_singleton_iff] at hz
      rw [hz]
      exact hcv
  · change z ∈ support ((simulateQ (realW (wkPt cv) chainSteps)
      (first20s <$> liftM ((owSpec Chain).query (.inr (.inr (.inl a)))))).run st) at hz
    rw [simulateQ_map, simulateQ_spec_query, StateT.run_map, realW_run_get] at hz
    split_ifs at hz <;>
      simp only [map_pure, support_pure, Set.mem_singleton_iff] at hz <;> rw [hz] <;> exact hcv
  · change z ∈ support ((simulateQ (realW (wkPt cv) chainSteps)
      (first20s <$> liftM ((owSpec Chain).query
        (.inr (.inr (.inr (q.1, stateOfNode q.2))))))).run st) at hz
    rw [simulateQ_map, simulateQ_spec_query, StateT.run_map, realW_run_pub] at hz
    unfold pubW at hz
    split_ifs at hz with h
    · simp only [Functor.map_map, support_map, Set.mem_image] at hz
      obtain ⟨y, hy, rfl⟩ := hz
      exact hasCv_of_peekS hcv hy
    · simp only [map_pure, support_pure, Set.mem_singleton_iff] at hz
      rw [hz]
      exact hcv

/-- **The real end over single compressions.** The real handler of the walks on the wrapped
program is the real end with a lazily sampled compression function. -/
theorem real_evalDistEqW {α : Type} (x : OracleComp xwSpec α) (s : OCache)
    (hcv : s.cache (.blake2s (seedQuery S)) = some cv) :
    (fun z : α × WState Chain => (z.1, projW z.2)) <$>
        (simulateQ (realW (wkPt cv) chainSteps) (simulateQ wrapW x)).run (initW s) =ᵈ
      (fun z : (α × WMarks) × OCache => (z.1.1, (pF z.2, z.1.2))) <$>
        runO ((simulateQ (wkReal S) x).run (fun _ => none, fun _ => false)) s := by
  have h₁ := evalDistEq_map_run_simulateQ_of_inv
    (realW (wkPt cv) chainSteps ∘ₛ wrapW) (midW (wkReal S))
    (fun st => st.1.1.cache (.blake2s (seedQuery S)) = some cv) projW
    (fun t st hst z hz => realW_wrapW_hasCv S cv t st hst z hz)
    (fun t st hst => real_stepW S cv t st hst) x (initW s) hcv
  have h₂ := OracleComp.map_run_simulateQ_eq_of_query_map_eq (prodImpl (wkReal S))
    (midW (wkReal S)) pFw (fun t st => prodImpl_pFw _ t st) x
    (s, ((fun _ => none, fun _ => false) : WMarks))
  rw [QueryImpl.simulateQ_compose] at h₁
  rw [run_prodImpl, Functor.map_map] at h₂
  change Prod.map id projW <$> _ =ᵈ _
  refine h₁.trans ?_
  change (simulateQ (midW (wkReal S)) x).run (pFw (s, ((fun _ => none, fun _ => false) : WMarks)))
    =ᵈ _
  rw [← h₂]
  exact EvalDistEq.rfl

end Real

/-! ## The hop of the chains -/

/-- **The hop of the chains, for an event that is bad in the ideal run.** From a table that
holds the chaining value after the seed block and whose points are logged: an event of the
output, the logged compression queries of the program, the cells and the marks of the real end
that implies `BadW` on every ideal run has, in the real end, at most the probability `2^-160`
times the expected number of logged points of the class of the chains in the ideal run. -/
theorem prEvent_wkReal_le_bad (S : Node) {cv : Vector UInt32 8} {s : OCache}
    (hcv : s.cache (.blake2s (seedQuery S)) = some cv) (hcov : s.Covered) {α : Type}
    (X : OracleComp xwSpec α)
    (P : α × List (Bool × Security.Compression.Query) × WMarks → Prop)
    (hP : ∀ z ∈ support ((simulateQ (idealW (wkPt cv) chainSteps) (simulateQ wrapW X)).run
        (initW s)),
      P (z.1, (pF z.2.1.1).log, (projC z.2.1.2, z.2.2)) → BadW (wkPt cv) chainSteps z.2) :
    Pr{let z ← runO ((simulateQ (wkReal S) X).run (fun _ => none, fun _ => false)) s}[
        P (z.1.1, (pF z.2).log, z.1.2)] ≤
      1 / 2 ^ 160 * ∑' z, Pr{let u ← (simulateQ (idealW (wkPt cv) chainSteps)
          (simulateQ wrapW X)).run (initW s)}[u = z] *
        (z.2.1.1.log.countP fun e => udShape chainK e.2 : ℕ) := by
  have h := (real_evalDistEqW S cv X s hcv).prEvent_eq
    fun w : α × (OCache × WMarks) => P (w.1, w.2.1.log, w.2.2)
  rw [prEvent_map, prEvent_map] at h
  rw [← h]
  exact prEvent_realW_le_badM (ptInj_wkPt cv) (prEvent_wkPt_le cv) (udShape chainK)
    (udShape_wkPt cv) (simulateQ wrapW X) s hcov
    (fun w => P (w.1, w.2.1.filter (fun e => !e.1), (projC w.2.2.1, w.2.2.2))) hP

/-! ## The logged points of the class are the program's -/

/-- An honest hash of the program is at a safe point. -/
def SafeXW (cls : Security.Compression.Query → Bool) : xwSpec.Domain → Prop :=
  fun t => ∀ p, t = .inl (.inr (.inl p)) → SafePt cls p

/-- A program whose honest hashes are at safe points makes, over single compressions, no
compression of the class with the honest owner. -/
theorem allQueriesSatisfy_liftM_owSpec {I : Type} {cls : Security.Compression.Query → Bool}
    {α : Type} {y : OracleComp oSpec α} (h : AllQueriesSatisfy y (SafeO cls)) :
    AllQueriesSatisfy (liftM y : OracleComp (owSpec I) α) (SafeOW cls) := by
  induction y using OracleComp.inductionOn with
  | pure a => exact allQueriesSatisfy_pure _ _
  | query_bind t k ih =>
    rw [allQueriesSatisfy_query_bind_iff] at h
    rw [liftM_bind]
    refine allQueriesSatisfy_bind ?_ fun u => ih u (h.2 u)
    change AllQueriesSatisfy (liftM ((owSpec I).query (.inl t))) _
    exact (allQueriesSatisfy_query_iff _ _).2 fun x hx => h.1 x (Sum.inl.inj hx)

theorem safeOW_wrapW {cls : Security.Compression.Query → Bool} {α : Type}
    {x : OracleComp xwSpec α} (h : AllQueriesSatisfy x (SafeXW cls)) :
    AllQueriesSatisfy (simulateQ wrapW x) (SafeOW (I := Chain) cls) := by
  refine h.simulateQ fun t ht => ?_
  rcases t with (n | p | y) | a | a | q
  · exact allQueriesSatisfy_liftM_owSpec
      ((allQueriesSatisfy_query_iff _ _).2 fun x hx => by cases hx)
  · exact allQueriesSatisfy_liftM_owSpec (ht p rfl)
  · exact allQueriesSatisfy_liftM_owSpec
      ((allQueriesSatisfy_query_iff _ _).2 fun x hx => by cases hx)
  · exact (allQueriesSatisfy_query_iff _ _).2 fun x hx => by cases hx
  · exact (allQueriesSatisfy_map_iff _ _ _).2
      ((allQueriesSatisfy_query_iff _ _).2 fun x hx => by cases hx)
  · exact (allQueriesSatisfy_map_iff _ _ _).2
      ((allQueriesSatisfy_query_iff _ _).2 fun x hx => by cases hx)

/-- **The hop of the chains, counted on the compression queries of the program**: as
`prEvent_wkReal_le_bad`, for a program whose honest hashes make no compression of the class of
the chains, from a table whose logged points of the class are the program's. -/
theorem prEvent_wkReal_le_bad' (S : Node) {cv : Vector UInt32 8} {s : OCache}
    (hcv : s.cache (.blake2s (seedQuery S)) = some cv) (hcov : s.Covered)
    (hout : LogOutside (udShape chainK) s) {α : Type} (X : OracleComp xwSpec α)
    (hX : AllQueriesSatisfy X (SafeXW (udShape chainK)))
    (P : α × List (Bool × Security.Compression.Query) × WMarks → Prop)
    (hP : ∀ z ∈ support ((simulateQ (idealW (wkPt cv) chainSteps) (simulateQ wrapW X)).run
        (initW s)),
      P (z.1, (pF z.2.1.1).log, (projC z.2.1.2, z.2.2)) → BadW (wkPt cv) chainSteps z.2) :
    Pr{let z ← runO ((simulateQ (wkReal S) X).run (fun _ => none, fun _ => false)) s}[
        P (z.1.1, (pF z.2).log, z.1.2)] ≤
      1 / 2 ^ 160 * ∑' z, Pr{let u ← (simulateQ (idealW (wkPt cv) chainSteps)
          (simulateQ wrapW X)).run (initW s)}[u = z] *
        (z.2.1.1.log.countP fun e => !e.1 && udShape chainK e.2 : ℕ) := by
  refine (prEvent_wkReal_le_bad S hcv hcov X P hP).trans (le_of_eq ?_)
  congr 1
  refine tsum_prEvent_mul_congr_of_support _ fun z hz => ?_
  rw [countP_of_logOutside (logOutside_idealW (safeOW_wrapW hX) hout hz)]

end BonsaiProof.Compression
