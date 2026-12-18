import BonsaiProof.Compression.WalkChain
import BonsaiProof.Compression.WotsTwin

/-!
# The twin of `game3` with walks for the chains

The first stage of `redWots` (`Wots.body` under `Wots.memoImpl`) with the signing oracle answered
by walks (`BonsaiProof/Compression/WalkChain.lean`), and the second stage of `redWots` over the
stored answers with its recorded compression queries.

- `evalQX`, `findCtrX`: a collection query and the counter search of a signing query, by honest
  hashes.
- `mkQ`, `getQ`, `pubQ`, `mkUpTo`, `pubFrom`, `walkW`: the walk of a chain: its cells up to the
  digit, the cell at the digit revealed, and the public evaluations from the digit to the end.
- `sigW S`: **the signing oracle by walks**, and the collection oracle by honest hashes.
- `WalkOut`, `walkBody`, `gameWR`: **the twin**, and its real end after an honest hash under the
  public seed.
- `wkRealG`, `evalAt_run_wkReal`, `wkRealG_liftW`: the real end under a table.
- `chF`, `mkCells`, `pubMarks`, `run_mkUpTo`, `run_pubFrom`, `run_walkW`: under a table a walk of
  a chain that is not made is a uniform start and the honest chain of F from it.
- `run_ofFnM_sample`, `cellsP`, `run_sigW_sign`: **a signing query at a new position under a
  table**: 53 uniform starts, the planted pairs of the game, and the cells of the chains up to
  the digits.
-/

open OracleSpec OracleComp ENNReal

namespace BonsaiProof.Compression

open BonsaiSpec BonsaiSpec.Scheme BonsaiSpec.Security BonsaiSpec.Security.Notions
  BonsaiProof.Scheme BonsaiProof.Generic BonsaiProof.Generic.Wots BonsaiProof.StandardModel
  BonsaiProof.StandardModel.Collection BonsaiProof.StandardModel.Wots

/-! ## The twin -/

/-- A collection query by honest hashes. -/
def evalQX (S : Node) : Notions.Query → OracleComp xSpec Node
  | .F a x => hashesX.F S a x
  | .G a V c => hashesX.G S a V c
  | .H a L R => hashesX.H S a L R
  | .T a X => hashesX.T S a X

/-- The counter search of a signing query along a list of counters, by honest hashes of G: the
first counter whose digit hash qualifies, with the digit hash. -/
def findCtrX (S : Node) (p : Position) (V : Node) :
    List UInt32 → OracleComp xSpec (Option (UInt32 × Node))
  | [] => pure none
  | r :: rs => hashesX.G S p.digitHash V r >>= fun y =>
      if qualifies y = true then pure (some (r, y)) else findCtrX S p V rs

/-- To make a cell. -/
def mkQ (a : Chain × ℕ) : OracleComp xwSpec Unit := liftM (xwSpec.query (.inr (.inl a)))

/-- To reveal a cell. -/
def getQ (a : Chain × ℕ) : OracleComp xwSpec Node := liftM (xwSpec.query (.inr (.inr (.inl a))))

/-- The public evaluation of F at a step. -/
def pubQ (a : Chain × ℕ) (x : Node) : OracleComp xwSpec Node :=
  liftM (xwSpec.query (.inr (.inr (.inr (a, x)))))

/-- To make the cells of the steps below `n` of a chain. -/
def mkUpTo (i : Chain) : ℕ → OracleComp xwSpec Unit
  | 0 => pure ()
  | n + 1 => mkUpTo i n >>= fun _ => mkQ (i, n)

/-- The public evaluations of `n` steps of a chain from the step `j` and the value `x`. -/
def pubFrom (i : Chain) : ℕ → Node → ℕ → OracleComp xwSpec Node
  | _, x, 0 => pure x
  | j, x, n + 1 => pubQ (i, j) x >>= fun y => pubFrom i (j + 1) y n

/-- **The walk of a chain for the digit `b`**: the cells up to step `b`, the cell at step `b`
revealed, and the public evaluations from step `b` to the end. -/
def walkW (i : Chain) (b : ℕ) : OracleComp xwSpec (Node × Node) :=
  mkUpTo i (b + 1) >>= fun _ => getQ (i, b) >>= fun σ =>
    pubFrom i b σ (chainSteps - b) >>= fun e => pure (σ, e)

/-- **The signing oracle by walks**: a signing query searches its counter by honest hashes of G
and walks each chain to its digit; a collection query is an honest hash. -/
def sigW (S : Node) : QueryImpl Wots.SigSpec (OracleComp xwSpec) :=
  ⟨fun t => match t with
    | .inl q => liftW (findCtrX S q.1 q.2 counters) >>= fun w =>
        match w with
        | none => pure none
        | some ry => (Vector.ofFnM fun c : Fin 53 => walkW (q.1, c) (digits ry.2)[c]) >>= fun ch =>
            pure (some (ry.1, ch.map (·.1), ch.map (·.2)))
    | .inr q => liftW (evalQX S q)⟩

/-- The output of the twin: the public seed, the state of the first stage, and the second stage
with its recorded compression queries. -/
abbrev WalkOut := Node × Wots.State × (Stage2Out × RecL)

/-- **The twin** after the public seed: the tables of `game3`, the first stage of `redWots` with
the signing oracle by walks, and the recorded second stage of `redWots` over the stored
answers. -/
noncomputable def walkBody (mode : Mode) (A : Security.Compression.Adversary) (S : Node) :
    OracleComp xwSpec WalkOut := do
  let sec ← liftW (liftM ($ᵗ (Address → Node) : ProbComp _))
  let sib ← liftW (liftM ($ᵗ (Address → Vector UInt8 64) : ProbComp _))
  let r ← simulateQ (sigW S) ((simulateQ memoImpl (body hash₀ mode sec sib)).run fun _ => none)
  let y ← liftW (recd (stage2 (rootX mode S (sec, sib, r.2)) (sgnX mode S (sec, sib, r.2)) mode A S))
  pure (S, (sec, sib, r.2), y)

/-- **The real end of the twin**: the public seed, an honest hash under it, and the twin under
`wkReal`, with the final cells and marks. -/
noncomputable def gameWR (mode : Mode) (A : Security.Compression.Adversary) :
    OracleComp xSpec (WalkOut × WMarks) := do
  let S ← liftM ($ᵗ Node : ProbComp Node)
  let _ ← probe S
  (simulateQ (wkReal S) (walkBody mode A S)).run (fun _ => none, fun _ => false)

/-! ## The real end under a table -/

section Table

variable (g : Table) (S : Node)

/-- The real end under a table. -/
noncomputable def wkRealG : QueryImpl xwSpec (StateT WMarks ProbComp) :=
  ⟨fun t => evalS g _ (wkReal S t)⟩

theorem evalAt_run_wkReal {α : Type} (x : OracleComp xwSpec α) (m : WMarks) :
    simulateQ (evalAt g) ((simulateQ (wkReal S) x).run m) = (simulateQ (wkRealG g S) x).run m := by
  have h := simulateQ_natural (wkReal S) (evalS g WMarks) x
  rw [← simulateQ'_apply, ← StateT.run_mapHom]
  exact congrArg (fun y : StateT WMarks ProbComp α => y.run m) h

theorem wkRealG_liftW {α : Type} (x : OracleComp xSpec α) :
    simulateQ (wkRealG g S) (liftW x) =
      MonadHom.ofLift ProbComp (StateT WMarks ProbComp) (simulateQ (evalAt g) x) := by
  have e : simulateQ (wkRealG g S) (liftM x : OracleComp xwSpec α) =
      simulateQ (⟨fun t => MonadHom.ofLift ProbComp (StateT WMarks ProbComp)
        (evalAt g t)⟩ : QueryImpl xSpec (StateT WMarks ProbComp)) x := by
    refine QueryImpl.simulateQ_liftM_eq_of_query _ _
      (fun t => (simulateQ_spec_query _ (Sum.inl t)).trans ?_) x
    change evalS g _ (StateT.mk fun m => (fun a => (a, m)) <$>
      (liftM (xSpec.query t) : OracleComp xSpec _)) = _
    have e2 : (StateT.mk fun m => (fun a => (a, m)) <$> (liftM (xSpec.query t) : OracleComp xSpec _) :
        StateT WMarks (OracleComp xSpec) _) =
        liftM (liftM (xSpec.query t) : OracleComp xSpec _) := by
      apply StateT.ext
      intro m
      simp
    rw [e2, evalS_liftM]
    simp
  rw [liftW, show (MonadHom.ofLift (OracleComp xSpec) (OracleComp xwSpec)) x = liftM x from rfl, e,
    simulateQ_natural]

theorem run_wkRealG_liftW {α : Type} (x : OracleComp xSpec α) (m : WMarks) :
    (simulateQ (wkRealG g S) (liftW x)).run m = (fun a => (a, m)) <$> simulateQ (evalAt g) x := by
  rw [wkRealG_liftW]
  change (liftM (simulateQ (evalAt g) x) : StateT WMarks ProbComp α).run m = _
  simp

theorem simulateQ_evalAt_F (A : Address) (X : Node) :
    simulateQ (evalAt g) (hashesX.F S A X) = pure ((hashesAt g).F S A X).run :=
  simulateQ_evalAt_hashesX g (Call.F S A X).point

theorem simulateQ_evalAt_G (A : Address) (V : Node) (c : UInt32) :
    simulateQ (evalAt g) (hashesX.G S A V c) = pure ((hashesAt g).G S A V c).run :=
  simulateQ_evalAt_hashesX g (Call.G S A V c).point

theorem simulateQ_evalAt_evalQX (q : Notions.Query) :
    simulateQ (evalAt g) (evalQX S q) = pure (q.eval (hashesAt g) S) := by
  cases q with
  | F a x => exact simulateQ_evalAt_hashesX g (Call.F S a x).point
  | G a V c => exact simulateQ_evalAt_hashesX g (Call.G S a V c).point
  | H a L R => exact simulateQ_evalAt_hashesX g (Call.H S a L R).point
  | T a X =>
    have h := congrArg (fun Hm : Hashes ProbComp => Hm.T S a X) (map_hashesX g)
    have e1 : simulateQ (evalAt g) (evalQX S (.T a X)) =
        (Hashes.map (simulateQ' (evalAt g)) hashesX).T S a X := by
      simp only [evalQX, Hashes.T, Hashes.map]
      exact simulateQ_map _ _ _
    rw [e1, h]
    rfl

/-- The counter search under a table. -/
theorem simulateQ_evalAt_findCtrX (p : Position) (V : Node) (l : List UInt32) :
    simulateQ (evalAt g) (findCtrX S p V l) =
      pure ((l.find? fun r => qualifies ((hashesAt g).G S p.digitHash V r).run).map
        fun r => (r, ((hashesAt g).G S p.digitHash V r).run)) := by
  induction l with
  | nil => simp [findCtrX]
  | cons r rs ih =>
    rw [findCtrX, simulateQ_bind, simulateQ_evalAt_G, pure_bind, List.find?_cons]
    by_cases h : qualifies ((hashesAt g).G S p.digitHash V r).run = true
    · simp [h]
    · simp only [h, Bool.false_eq_true, ↓reduceIte]
      exact ih

/-- The counter of the game is the counter search under a table. -/
theorem find_counters_eq_ctrOf (p : Position) (V : Node) :
    (counters.find? fun r => qualifies ((hashesAt g).G S p.digitHash V r).run) =
      ctrOf (hashesAt g) S p V := by
  rw [ctrOf_eq, WotsC.counter, WotsC.search]
  have hctrs : (wotsC (hashesAt g)).ctrs = counters := by simp only [wotsC]
  rw [hctrs]
  congr 1

end Table

/-! ## A walk under a table -/

/-- The chain of F of the chain `i` from the start `u`, at the step `j`. -/
def chF (H : Hashes Id) (S : Node) (i : Chain) (u : Node) (j : ℕ) : Node :=
  ChainComposition.chain (fun s x => (H.F S (i.1.chainStep i.2 s) x).run) u 0 j

/-- The cells of the steps below `n` of the chain `i`, written with the values `f`. -/
def mkCells (i : Chain) (f : ℕ → Node) : ℕ → NCells → NCells
  | 0, c => c
  | n + 1, c => Function.update (mkCells i f n c) (i, n) (some (f n))

theorem mkCells_apply (i : Chain) (f : ℕ → Node) (n : ℕ) (c : NCells) (a : Chain × ℕ) :
    mkCells i f n c a = if a.1 = i ∧ a.2 < n then some (f a.2) else c a := by
  induction n with
  | zero => simp [mkCells]
  | succ n ih =>
    rw [mkCells]
    by_cases e : a = (i, n)
    · subst e
      simp
    · rw [Function.update_of_ne e, ih]
      have : ¬ (a.1 = i ∧ a.2 = n) := fun h => e (Prod.ext h.1 h.2)
      by_cases h1 : a.1 = i
      · by_cases h2 : a.2 < n
        · simp [h1, h2, Nat.lt_succ_of_lt h2]
        · have h3 : ¬ a.2 < n + 1 := fun h => this ⟨h1, by omega⟩
          simp [h1, h2, h3]
      · simp [h1]

/-- The marks of `n` public steps of the chain `i` from the step `j`. -/
def pubMarks (i : Chain) : ℕ → ℕ → (Chain × ℕ → Bool) → (Chain × ℕ → Bool)
  | _, 0, mk => mk
  | j, n + 1, mk => pubMarks i (j + 1) n (Function.update mk (i, j) true)

theorem pubMarks_of_ne (i : Chain) (a : Chain × ℕ) (h : a.1 ≠ i) :
    ∀ (j n : ℕ) (mk : Chain × ℕ → Bool), pubMarks i j n mk a = mk a := by
  intro j n
  induction n generalizing j with
  | zero => intro mk; rfl
  | succ n ih =>
    intro mk
    rw [pubMarks, ih, Function.update_of_ne fun e => h (congrArg Prod.fst e)]

section Steps

variable (g : Table) (S : Node)

theorem run_wkRealG (t : xwSpec.Domain) (m : WMarks) :
    (wkRealG g S t).run m = simulateQ (evalAt g) ((wkReal S t).run m) := rfl

theorem run_mkQ_start (i : Chain) (m : WMarks) (h : m.1 (i, 0) = none) :
    (simulateQ (wkRealG g S) (mkQ (i, 0))).run m =
      (fun u => ((), (Function.update m.1 (i, 0) (some u), m.2))) <$>
        ($ᵗ Node : ProbComp Node) := by
  rw [mkQ, simulateQ_spec_query, run_wkRealG]
  have hok : okMk chainSteps (madeN m.1) m.2 (i, 0) = true := by
    simp [okMk, madeN, h]
  change simulateQ (evalAt g) (if okMk chainSteps (madeN m.1) m.2 (i, 0) = true then
    wkMk S m (i, 0) else pure ((), m)) = _
  simp only [hok, ↓reduceIte]
  rw [wkMk, simulateQ_map, simulateQ_evalAt_liftM]

theorem run_mkQ_step (i : Chain) (k : ℕ) (m : WMarks) (x : Node) (hx : m.1 (i, k) = some x)
    (hn : m.1 (i, k + 1) = none) (hr : m.2 (i, k) = false) (hk : k < chainSteps) :
    (simulateQ (wkRealG g S) (mkQ (i, k + 1))).run m =
      pure ((), (Function.update m.1 (i, k + 1)
        (some ((hashesAt g).F S (i.1.chainStep i.2 k) x).run), m.2)) := by
  rw [mkQ, simulateQ_spec_query, run_wkRealG]
  have hok : okMk chainSteps (madeN m.1) m.2 (i, k + 1) = true := by
    simp [okMk, madeN, hx, hn, hr, hk]
  change simulateQ (evalAt g) (if okMk chainSteps (madeN m.1) m.2 (i, k + 1) = true then
    wkMk S m (i, k + 1) else pure ((), m)) = _
  simp only [hok, ↓reduceIte, wkMk, hx]
  rw [simulateQ_map, simulateQ_evalAt_F]
  rfl

theorem run_getQ (a : Chain × ℕ) (m : WMarks) (h1 : m.1 a ≠ none) (h2 : m.1 (nx a) = none) :
    (simulateQ (wkRealG g S) (getQ a)).run m =
      pure ((m.1 a).getD junkN, (m.1, Function.update m.2 a true)) := by
  rw [getQ, simulateQ_spec_query, run_wkRealG]
  have hg : madeN m.1 a = true ∧ madeN m.1 (nx a) = false := by
    simp only [madeN, h2, Option.isSome_none, and_true]
    exact Option.isSome_iff_ne_none.mpr h1
  change simulateQ (evalAt g) (if madeN m.1 a = true ∧ madeN m.1 (nx a) = false then
    pure ((m.1 a).getD junkN, (m.1, Function.update m.2 a true)) else pure (junkN, m)) = _
  simp only [hg, and_self, ↓reduceIte, simulateQ_pure]

theorem run_pubQ (a : Chain × ℕ) (x : Node) (m : WMarks) (h1 : m.1 (a.1, a.2 + 1) = none)
    (h2 : a.2 < chainSteps) :
    (simulateQ (wkRealG g S) (pubQ a x)).run m =
      pure (((hashesAt g).F S (a.1.1.chainStep a.1.2 a.2) x).run,
        (m.1, Function.update m.2 a true)) := by
  rw [pubQ, simulateQ_spec_query, run_wkRealG]
  have hg : okPub chainSteps (madeN m.1) a = true := by
    simp [okPub, madeN, h1, h2]
  change simulateQ (evalAt g) (if okPub chainSteps (madeN m.1) a = true then
    (fun y => (y, (m.1, Function.update m.2 a true))) <$>
      hashesX.F S (a.1.1.chainStep a.1.2 a.2) x else pure (junkN, m)) = _
  simp only [hg, ↓reduceIte]
  rw [simulateQ_map, simulateQ_evalAt_F]
  rfl

/-- **The cells of a chain that is not made**, made up to step `k`, under a table: a uniform
start and the chain of F from it. -/
theorem run_mkUpTo (i : Chain) (m : WMarks) (hc : ∀ j, m.1 (i, j) = none)
    (hr : ∀ j, m.2 (i, j) = false) :
    ∀ k, k ≤ chainSteps → (simulateQ (wkRealG g S) (mkUpTo i (k + 1))).run m =
      (fun u => ((), (mkCells i (chF (hashesAt g) S i u) (k + 1) m.1, m.2))) <$>
        ($ᵗ Node : ProbComp Node) := by
  intro k
  induction k with
  | zero =>
    intro _
    rw [mkUpTo, mkUpTo, pure_bind, run_mkQ_start g S i m (hc 0)]
    rfl
  | succ k ih =>
    intro hk
    rw [mkUpTo, simulateQ_bind, StateT.run_bind, ih (by omega), bind_map_left]
    rw [map_eq_bind_pure_comp]
    refine bind_congr fun u => ?_
    rw [run_mkQ_step g S i k _ (chF (hashesAt g) S i u k)]
    · have e : chF (hashesAt g) S i u (k + 1) =
          ((hashesAt g).F S (i.1.chainStep i.2 k) (chF (hashesAt g) S i u k)).run := by
        rw [chF, chF, ChainComposition.chain_succ _ _ (Nat.zero_le k)]
      rw [← e]
      rfl
    · simp [mkCells_apply]
    · simp [mkCells_apply, hc]
    · exact hr k
    · omega

/-- The public evaluations of a chain whose later cells are not made, under a table. -/
theorem run_pubFrom (i : Chain) (c : NCells) :
    ∀ (n j : ℕ) (x : Node) (mk : Chain × ℕ → Bool), j + n ≤ chainSteps →
      (∀ j', j < j' → c (i, j') = none) →
      (simulateQ (wkRealG g S) (pubFrom i j x n)).run (c, mk) =
        pure (ChainComposition.chain (fun s x => ((hashesAt g).F S (i.1.chainStep i.2 s) x).run)
          x j (j + n), (c, pubMarks i j n mk)) := by
  intro n
  induction n with
  | zero =>
    intro j x mk _ _
    simp [pubFrom, pubMarks]
  | succ n ih =>
    intro j x mk hjn hc
    rw [pubFrom, simulateQ_bind, StateT.run_bind, run_pubQ g S (i, j) x (c, mk)
      (hc (j + 1) (by omega)) (by simp only; omega), pure_bind]
    rw [ih (j + 1) _ _ (by omega) fun j' hj' => hc j' (by omega), pubMarks,
      ChainComposition.chain_succ_left _ _ (by omega : j < j + (n + 1))]
    simp only [Nat.add_assoc, Nat.add_comm 1 n]

/-- **The walk of a chain that is not made, under a table**: a uniform start; the honest
signature value at the digit and the honest chain end; the cells of the chain up to the digit. -/
theorem run_walkW (i : Chain) (b : ℕ) (m : WMarks) (hb : b ≤ chainSteps)
    (hc : ∀ j, m.1 (i, j) = none) (hr : ∀ j, m.2 (i, j) = false) :
    (simulateQ (wkRealG g S) (walkW i b)).run m =
      (fun u => ((chF (hashesAt g) S i u b, chF (hashesAt g) S i u chainSteps),
        (mkCells i (chF (hashesAt g) S i u) (b + 1) m.1,
          pubMarks i b (chainSteps - b) (Function.update m.2 (i, b) true)))) <$>
        ($ᵗ Node : ProbComp Node) := by
  rw [walkW, simulateQ_bind, StateT.run_bind, run_mkUpTo g S i m hc hr b hb, bind_map_left,
    map_eq_bind_pure_comp]
  refine bind_congr fun u => ?_
  rw [simulateQ_bind, StateT.run_bind, run_getQ g S (i, b) _ (by simp [mkCells_apply])
    (by simp [nx, mkCells_apply, hc]), pure_bind, simulateQ_bind, StateT.run_bind]
  rw [run_pubFrom g S i _ (chainSteps - b) b _ _ (by omega) fun j' hj' => by
    simp only [mkCells_apply]
    simp [show ¬ j' < b + 1 by omega, hc]]
  simp only [pure_bind, simulateQ_pure, StateT.run_pure, Function.comp_apply]
  have h1 : (mkCells i (chF (hashesAt g) S i u) (b + 1) m.1 (i, b)).getD junkN =
      chF (hashesAt g) S i u b := by
    simp [mkCells_apply]
  have h2 : ChainComposition.chain (fun s x => ((hashesAt g).F S (i.1.chainStep i.2 s) x).run)
      (chF (hashesAt g) S i u b) b (b + (chainSteps - b)) = chF (hashesAt g) S i u chainSteps := by
    rw [show b + (chainSteps - b) = chainSteps by omega, chF, chF,
      ChainComposition.chain_chain _ _ (Nat.zero_le b) hb]
  rw [h1, h2]

end Steps

/-! ## A vector of walks -/

/-- `simulateQ` of a vector of computations. -/
theorem simulateQ_ofFnM {ι : Type} {spec : OracleSpec ι} {m : Type → Type} [Monad m]
    [LawfulMonad m] (impl : QueryImpl spec m) {α : Type} :
    ∀ {n : ℕ} (f : Fin n → OracleComp spec α),
      simulateQ impl (Vector.ofFnM f) = Vector.ofFnM fun c => simulateQ impl (f c)
  | 0, f => by simp [Vector.ofFnM_zero]
  | n + 1, f => by
    rw [Vector.ofFnM_succ, Vector.ofFnM_succ, simulateQ_bind, simulateQ_ofFnM impl]
    simp only [simulateQ_bind, simulateQ_pure]

/-- A fold that keeps a property. -/
theorem foldl_induct {σ : Type} (Q : σ → Prop) :
    ∀ (n : ℕ) (w : Fin n → σ → σ) (s : σ), (∀ c t, Q t → Q (w c t)) → Q s →
      Q (Fin.foldl n (fun t c => w c t) s)
  | 0, _, _, _, hs => by simpa using hs
  | n + 1, w, s, hw, hs => by
    rw [Fin.foldl_succ_last]
    exact hw _ _ (foldl_induct Q n (fun c => w c.castSucc) s (fun c t => hw _ t) hs)

/-- A fold of a pair of states is the pair of the folds. -/
theorem foldl_prod {α β : Type} :
    ∀ (n : ℕ) (F : Fin n → α → α) (G : Fin n → β → β) (s : α × β),
      Fin.foldl n (fun t c => (F c t.1, G c t.2)) s =
        (Fin.foldl n (fun x c => F c x) s.1, Fin.foldl n (fun x c => G c x) s.2)
  | 0, _, _, s => by simp
  | n + 1, F, G, s => by
    rw [Fin.foldl_succ_last, Fin.foldl_succ_last, Fin.foldl_succ_last,
      foldl_prod n (fun c => F c.castSucc) (fun c => G c.castSucc) s]

/-- A fold of writes that do not touch the point `a`. -/
theorem foldl_apply_out {α β : Type} (a : α) :
    ∀ (n : ℕ) (w : Fin n → (α → β) → (α → β)) (s : α → β), (∀ c t, w c t a = t a) →
      Fin.foldl n (fun t c => w c t) s a = s a
  | 0, _, _, _ => by simp
  | n + 1, w, s, hw => by
    rw [Fin.foldl_succ_last, hw]
    exact foldl_apply_out a n (fun c => w c.castSucc) s fun c t => hw _ t

/-- A fold of writes of which one touches the point `a`, through its value. -/
theorem foldl_apply_in {α β : Type} (a : α) (ψ : β → β) :
    ∀ (n : ℕ) (w : Fin n → (α → β) → (α → β)) (s : α → β) (c₀ : Fin n),
      (∀ c t, c ≠ c₀ → w c t a = t a) → (∀ t, w c₀ t a = ψ (t a)) →
      Fin.foldl n (fun t c => w c t) s a = ψ (s a)
  | 0, _, _, c₀, _, _ => c₀.elim0
  | n + 1, w, s, c₀, hne, h₀ => by
    rw [Fin.foldl_succ_last]
    induction c₀ using Fin.lastCases with
    | last =>
      rw [h₀, foldl_apply_out a n (fun c => w c.castSucc) s fun c t =>
        hne _ t (Fin.castSucc_lt_last c).ne]
    | cast c₁ =>
      rw [hne _ _ (Fin.castSucc_lt_last c₁).ne']
      exact foldl_apply_in a ψ n (fun c => w c.castSucc) s c₁
        (fun c t h => hne _ t fun e => h (Fin.castSucc_injective n e)) h₀

/-- **A vector of steps that each sample a uniform node and write a part of the state**, from a
state in which no step has written its part yet. -/
theorem run_ofFnM_sample {σ β : Type} :
    ∀ (n : ℕ) (f : Fin n → StateT σ ProbComp β) (h : Fin n → Node → β)
      (w : Fin n → Node → σ → σ) (P : Fin n → σ → Prop),
      (∀ c s, P c s → (f c).run s = (fun u => (h c u, w c u s)) <$> ($ᵗ Node : ProbComp Node)) →
      (∀ c c' u s, c ≠ c' → P c' s → P c' (w c u s)) →
      ∀ s, (∀ c, P c s) →
      (Vector.ofFnM f).run s =
        (Vector.ofFnM fun c => (fun u => (h c u, u)) <$> ($ᵗ Node : ProbComp Node)) >>= fun v =>
          pure (v.map Prod.fst, Fin.foldl n (fun t c => w c (v.get c).2 t) s)
  | 0, f, h, w, P, _, _, s, _ => by
    simp [Vector.ofFnM_zero]
  | n + 1, f, h, w, P, hf, hP, s, hs => by
    rw [Vector.ofFnM_succ, StateT.run_bind, run_ofFnM_sample n (fun c => f c.castSucc)
      (fun c => h c.castSucc) (fun c => w c.castSucc) (fun c => P c.castSucc)
      (fun c s hs => hf _ s hs) (fun c c' u s hne => hP _ _ u s fun e =>
        hne (Fin.castSucc_injective n e)) s fun c => hs _, Vector.ofFnM_succ, bind_assoc,
      bind_assoc]
    refine bind_congr fun v => ?_
    rw [pure_bind, StateT.run_bind]
    have hPl : P (Fin.last n) (Fin.foldl n (fun t c => w c.castSucc (v.get c).2 t) s) :=
      foldl_induct (P (Fin.last n)) n (fun c t => w c.castSucc (v.get c).2 t) s
        (fun c t ht => hP _ _ _ t (Fin.castSucc_lt_last c).ne ht) (hs _)
    rw [hf _ _ hPl, bind_map_left, bind_assoc, bind_map_left]
    refine bind_congr fun u => ?_
    simp only [StateT.run_pure, pure_bind, Vector.map_push, Fin.foldl_succ_last,
      Vector.get_push_last]
    simp

/-! ## A signing query under a table -/

/-- The digit of chain `c` for the node `V` and the counter `r` at `p`. -/
noncomputable def digW (H : Hashes Id) (S : Node) (p : Position) (V : Node) (r : UInt32)
    (c : Fin 53) : ℕ :=
  (digits (digitHash H S p V r).run)[c]

theorem digW_le (H : Hashes Id) (S : Node) (p : Position) (V : Node) (r : UInt32) (c : Fin 53) :
    digW H S p V r c ≤ chainSteps := by
  rw [digW, digits_getElem]
  exact digit_le _ _

/-- **The cells of a signed position**: the chain values up to the digits, from the starts
`us`. -/
noncomputable def cellsP (H : Hashes Id) (S : Node) (p : Position) (d : Fin 53 → ℕ)
    (us : Fin 53 → Node) (c₀ : NCells) : NCells :=
  fun a => if a.1.1 = p ∧ a.2 < d a.1.2 + 1 then some (chF H S a.1 (us a.1.2) a.2) else c₀ a

theorem foldl_mkCells (H : Hashes Id) (S : Node) (p : Position) (d : Fin 53 → ℕ)
    (us : Fin 53 → Node) (c₀ : NCells) :
    Fin.foldl 53 (fun x c => mkCells (p, c) (chF H S (p, c) (us c)) (d c + 1) x) c₀ =
      cellsP H S p d us c₀ := by
  funext a
  unfold cellsP
  by_cases hp : a.1.1 = p
  · rw [foldl_apply_in a (fun o => if a.2 < d a.1.2 + 1 then some (chF H S a.1 (us a.1.2) a.2)
      else o) 53 _ c₀ a.1.2]
    · simp [hp]
    · intro c t hc
      have hn : ¬ (a.1 = (p, c) ∧ a.2 < d c + 1) := fun h => hc (congrArg Prod.snd h.1).symm
      simp only [mkCells_apply, hn, ↓reduceIte]
    · intro t
      obtain ⟨⟨q, c⟩, j⟩ := a
      dsimp only at hp ⊢
      subst hp
      rw [mkCells_apply]
      simp only [true_and]
  · rw [foldl_apply_out a 53 _ c₀ fun c t => by
      have hn : ¬ (a.1 = (p, c) ∧ a.2 < d c + 1) := fun h => hp (congrArg Prod.fst h.1)
      simp only [mkCells_apply, hn, ↓reduceIte]]
    simp [hp]

/-- The marks after the walks of a signed position. -/
noncomputable def marksP (p : Position) (d : Fin 53 → ℕ) (mk : Chain × ℕ → Bool) :
    Chain × ℕ → Bool :=
  Fin.foldl 53 (fun x c => pubMarks (p, c) (d c) (chainSteps - d c)
    (Function.update x ((p, c), d c) true)) mk

theorem marksP_of_ne (p : Position) (d : Fin 53 → ℕ) (mk : Chain × ℕ → Bool) (a : Chain × ℕ)
    (h : a.1.1 ≠ p) : marksP p d mk a = mk a := by
  unfold marksP
  refine foldl_apply_out a 53 _ mk fun c t => ?_
  rw [pubMarks_of_ne _ a (fun e => h (by rw [e])), Function.update_of_ne fun e => h (by rw [e])]

/-- The planted pair of the game is the pair of the chain values of F at the digit and at the
end. -/
theorem plantOf_chF (H : Hashes Id) (S : Node) (p : Position) (V : Node) (r : UInt32)
    (c : Fin 53) (u : Node) (hq : qualifies (digitHash H S p V r).run = true) :
    plantOf H S p V r c u =
      (chF H S (p, c) u (digW H S p V r c), chF H S (p, c) u chainSteps) := by
  have h := plantOf_eq H .custody S (fun _ => u) (fun _ => default) p V r c hq
  rw [chainValue_hk, chainValue_hk] at h
  exact h

section Sign

variable (g : Table) (S : Node)

/-- No chain of the position `p` is made or marked. -/
def FreshP (p : Position) (m : WMarks) : Prop :=
  ∀ (c : Fin 53) (j : ℕ), m.1 ((p, c), j) = none ∧ m.2 ((p, c), j) = false

theorem qualifies_of_ctrOf {p : Position} {V : Node} {r : UInt32}
    (h : ctrOf (hashesAt g) S p V = some r) :
    qualifies (digitHash (hashesAt g) S p V r).run = true := by
  have h2 := (find_counters_eq_ctrOf g S p V).trans h
  have h3 := List.find?_some h2
  exact h3

/-- **A signing query at a position that is not made, under a table**: the counter of the game;
53 uniform starts; the planted pairs of the game; the cells of the chains up to the digits. -/
theorem run_sigW_sign (p : Position) (V : Node) (m : WMarks) (hm : FreshP p m) :
    (simulateQ (wkRealG g S) (sigW S (.inl (p, V)))).run m =
      match ctrOf (hashesAt g) S p V with
      | none => pure (none, m)
      | some r => (Vector.ofFnM fun c => (fun u => (plantOf (hashesAt g) S p V r c u, u)) <$>
            ($ᵗ Node : ProbComp Node)) >>= fun v =>
          pure (ansChains r (v.map Prod.fst),
            (cellsP (hashesAt g) S p (digW (hashesAt g) S p V r) (fun c => (v.get c).2) m.1,
              marksP p (digW (hashesAt g) S p V r) m.2)) := by
  change (simulateQ (wkRealG g S) (liftW (findCtrX S p V counters) >>= fun w =>
    match w with
    | none => pure none
    | some ry => (Vector.ofFnM fun c : Fin 53 => walkW (p, c) (digits ry.2)[c]) >>= fun ch =>
        pure (some (ry.1, ch.map (·.1), ch.map (·.2))))).run m = _
  rw [simulateQ_bind, StateT.run_bind, run_wkRealG_liftW, simulateQ_evalAt_findCtrX,
    find_counters_eq_ctrOf, map_pure, pure_bind]
  cases hc : ctrOf (hashesAt g) S p V with
  | none => simp
  | some r =>
    have hq := qualifies_of_ctrOf g S hc
    simp only [Option.map_some]
    rw [simulateQ_bind, StateT.run_bind, simulateQ_ofFnM]
    set d := digW (hashesAt g) S p V r with hd
    have hdig : (fun c : Fin 53 => simulateQ (wkRealG g S)
        (walkW (p, c) (digits ((hashesAt g).G S p.digitHash V r).run)[c])) =
        fun c => simulateQ (wkRealG g S) (walkW (p, c) (d c)) := rfl
    rw [hdig, run_ofFnM_sample 53 _ (fun c u => (chF (hashesAt g) S (p, c) u (d c),
        chF (hashesAt g) S (p, c) u chainSteps))
      (fun c u s => (mkCells (p, c) (chF (hashesAt g) S (p, c) u) (d c + 1) s.1,
        pubMarks (p, c) (d c) (chainSteps - d c) (Function.update s.2 ((p, c), d c) true)))
      (fun c s => ∀ j, s.1 ((p, c), j) = none ∧ s.2 ((p, c), j) = false)
      (fun c s hs => run_walkW g S (p, c) (d c) s (digW_le _ _ _ _ _ _)
        (fun j => (hs j).1) fun j => (hs j).2)
      (fun c c' u s hne hs j => by
        have hne' : ((p, c') : Chain) ≠ (p, c) := fun e => hne (congrArg Prod.snd e).symm
        dsimp only
        refine ⟨?_, ?_⟩
        · simp only [mkCells_apply, hne', false_and, ↓reduceIte]
          exact (hs j).1
        · rw [pubMarks_of_ne _ _ hne', Function.update_of_ne fun e => hne' (congrArg Prod.fst e)]
          exact (hs j).2)
      m fun c j => hm c j, bind_assoc]
    have hpl : (fun c : Fin 53 => (fun u => ((chF (hashesAt g) S (p, c) u (d c),
        chF (hashesAt g) S (p, c) u chainSteps), u)) <$> ($ᵗ Node : ProbComp Node)) =
        fun c => (fun u => (plantOf (hashesAt g) S p V r c u, u)) <$> ($ᵗ Node : ProbComp Node) :=
      funext fun c => by
        simp only [hd, plantOf_chF (hashesAt g) S p V r c _ hq]
    rw [hpl]
    refine bind_congr fun v => ?_
    simp only [pure_bind, simulateQ_pure, StateT.run_pure]
    rw [foldl_prod 53 (fun c x => mkCells (p, c) (chF (hashesAt g) S (p, c) (v.get c).2)
      (d c + 1) x) (fun c x => pubMarks (p, c) (d c) (chainSteps - d c)
        (Function.update x ((p, c), d c) true)) m,
      foldl_mkCells (hashesAt g) S p d (fun c => (v.get c).2) m.1]
    rfl

/-- A collection query under a table. -/
theorem run_sigW_coll (q : Notions.Query) (m : WMarks) :
    (simulateQ (wkRealG g S) (sigW S (.inr q))).run m = pure (q.eval (hashesAt g) S, m) := by
  change (simulateQ (wkRealG g S) (liftW (evalQX S q))).run m = _
  rw [run_wkRealG_liftW, simulateQ_evalAt_evalQX, map_pure]

end Sign

end BonsaiProof.Compression
