import BonsaiProof.ROM.Labels

/-!
# The label games

Three handlers for the owner-tagged queries of the instrumented experiment in which the cells of a
key are lazily drawn labels (`BonsaiProof/ROM/Labels.lean`), and their comparison with the random
oracle.

**Cell operations.** The owner `Owner.post` issues no hash query in the experiment of the direct
finish. In the label games its queries at the points of F are the operations on cells: with the
zero payload, the query at the address `A` *reads* the cell at `A`; with another payload it
*touches* it, and the answer is the zero node.

**Handlers.** `labImpl S ops` routes the queries; `ops` gives the meaning of a read, of a touch
and of a query of another owner at a point of F.

- `faithOps s`, the faithful game: a read and a touch draw the label; a query at a point of F
  whose payload is the honest payload (`Expected`) draws or reads the label of its address, and
  every other query goes to the main cache.
- `maskOps`, the masked game: a touch draws the label but does not *name* the cell; a read names
  it. A query of a non-honest owner at a point of F is answered by the label only if the parent
  of the address is named and its label is the payload; otherwise it goes to the main cache.
  Queries of honest owners at points of F are answered with zeros.
- `deferOps`, the deferred game: a touch only records the cell as pending. Every drawn cell is
  named.

**Statements.**

- `dominated_faith_real`: the faithful game without cell operations, read through the merged
  cache, is the random oracle until a conflict (`LabConflict`).
- `prEvent_logImplQ_le_faith`: an event of a run of the random oracle is at most the event on the
  merged state, or a conflict, in the faithful run.
- `dominated_mask_faith`: the masked game, with the names forgotten, is dominated by the
  faithful game without honest queries at points of F, until a conflict.
- `prEvent_faith_le_mask`: an event of the faithful run is at most the event, or a conflict, in
  the masked run.
-/

open OracleSpec OracleComp ENNReal

namespace BonsaiProof.ROM

open BonsaiSpec.Scheme BonsaiSpec.Security.Oracle BonsaiSpec.Security.Games BonsaiProof.Scheme
  BonsaiProof.StandardModel
open BonsaiProof.Scheme.Encodings (zeroNode)

/-! ## The state and its two primitive steps -/

/-- The base state of a label game: the main cache, the labels, and a component `γ` that the game
chooses (the named cells, or the pending cells). -/
abbrev LBase (γ : Type) := hashSpec.QueryCache × LabCache × γ

/-- The state of a label game: the base state and the log of the points of the hash queries with
a non-honest owner. -/
abbrev LState (γ : Type) := LBase γ × List Point

variable {γ : Type}

/-- A query to the main cache. -/
def pubOp (t : Point) : StateT (LBase γ) ProbComp t.Out :=
  StateT.mk fun b => (fun z => (z.1, (z.2, b.2))) <$> (hashSpec.randomOracle t).run b.1

/-- Draw the label of the address `A`, if it is not drawn, and return it. -/
def drawOp (A : Address) : StateT (LBase γ) ProbComp Node :=
  StateT.mk fun b => (fun z => (z.1, (b.1, z.2, b.2.2))) <$> (labSpec.randomOracle A).run b.2.1

theorem pubOp_run (t : Point) (b : LBase γ) :
    (pubOp t).run b = (fun z => (z.1, (z.2, b.2))) <$> (hashSpec.randomOracle t).run b.1 := rfl

theorem drawOp_run (A : Address) (b : LBase γ) :
    (drawOp A).run b =
      (fun z => (z.1, (b.1, z.2, b.2.2))) <$> (labSpec.randomOracle A).run b.2.1 := rfl

theorem pubOp_run_of_some {t : Point} {b : LBase γ} {u : t.Out} (h : b.1 t = some u) :
    (pubOp t).run b = pure (u, b) := by
  rw [pubOp_run, randomOracle.run_eq, h]
  rfl

theorem pubOp_run_of_none {t : Point} {b : LBase γ} (h : b.1 t = none) :
    (pubOp t).run b = (fun u => (u, (b.1.cacheQuery t u, b.2))) <$> ($ᵗ t.Out) := by
  rw [pubOp_run, randomOracle.run_eq, h]
  simp only [bind_pure_comp, Functor.map_map]

theorem drawOp_run_of_some {A : Address} {b : LBase γ} {v : Node} (h : b.2.1 A = some v) :
    (drawOp A).run b = pure (v, b) := by
  rw [drawOp_run, randomOracle.run_eq, h]
  rfl

theorem drawOp_run_of_none {A : Address} {b : LBase γ} (h : b.2.1 A = none) :
    (drawOp A).run b = (fun u => (u, (b.1, b.2.1.cacheQuery A u, b.2.2))) <$> ($ᵗ Node) := by
  rw [drawOp_run, randomOracle.run_eq, h]
  simp only [bind_pure_comp, Functor.map_map]

/-- The outcomes of a query to the main cache. -/
theorem mem_support_pubOp {t : Point} {b : LBase γ} {z : t.Out × LBase γ}
    (hz : z ∈ support ((pubOp t).run b)) :
    (b.1 t = some z.1 ∧ z.2 = b) ∨ (b.1 t = none ∧ z.2 = (b.1.cacheQuery t z.1, b.2)) := by
  cases h : b.1 t with
  | some u =>
    rw [pubOp_run_of_some h, support_pure, Set.mem_singleton_iff] at hz
    rw [hz]
    exact .inl ⟨rfl, rfl⟩
  | none =>
    rw [pubOp_run_of_none h, support_map] at hz
    obtain ⟨u, -, rfl⟩ := hz
    exact .inr ⟨rfl, rfl⟩

/-- The outcomes of a draw. -/
theorem mem_support_drawOp {A : Address} {b : LBase γ} {z : Node × LBase γ}
    (hz : z ∈ support ((drawOp A).run b)) :
    (b.2.1 A = some z.1 ∧ z.2 = b) ∨
      (b.2.1 A = none ∧ z.2 = (b.1, b.2.1.cacheQuery A z.1, b.2.2)) := by
  cases h : b.2.1 A with
  | some u =>
    rw [drawOp_run_of_some h, support_pure, Set.mem_singleton_iff] at hz
    rw [hz]
    exact .inl ⟨rfl, rfl⟩
  | none =>
    rw [drawOp_run_of_none h, support_map] at hz
    obtain ⟨u, -, rfl⟩ := hz
    exact .inr ⟨rfl, rfl⟩

/-- After a draw the label is drawn at the returned value. -/
theorem lab_of_mem_support_drawOp {A : Address} {b : LBase γ} {z : Node × LBase γ}
    (hz : z ∈ support ((drawOp A).run b)) : z.2.2.1 A = some z.1 := by
  rcases mem_support_drawOp hz with ⟨h, e⟩ | ⟨-, e⟩
  · rw [e]
    exact h
  · rw [e]
    exact QueryCache.cacheQuery_self _ _ _

/-! ## The routing of queries -/

/-- **The meaning of the operations on cells** in a label game with base component `γ`. -/
structure LabOps (γ : Type) where
  /-- A read of the cell at an address. -/
  rd : Address → StateT (LBase γ) ProbComp Node
  /-- A touch of the cell at an address. -/
  tc : Address → StateT (LBase γ) ProbComp Unit
  /-- A query of an owner other than `post` at the point of F with the address `A`, the payload
  `X` and the input bytes `i`. -/
  cls : Owner → Address → Node → (i : Bytes) →
    StateT (LBase γ) ProbComp (Point.blake2s noPersonalization i).Out

/-- One hash query of the owner `o` in a label game. A query of `post` at a point of F is a cell
operation, and at another point it is answered with zeros. A query of another owner at a point of
F is answered by `ops.cls`, and at another point by the main cache. -/
def labStep (S : Node) (ops : LabOps γ) (o : Owner) : (t : Point) → StateT (LBase γ) ProbComp t.Out
  | .blake2s person i =>
    match cellOf S (.blake2s person i) with
    | some (A, X) =>
      if o = .post then
        (if X = zeroNode then toOut i <$> ops.rd A else (fun _ => toOut i zeroNode) <$> ops.tc A)
      else ops.cls o A X i
    | none => if o = .post then pure (zeroOut (.blake2s person i)) else pubOp (.blake2s person i)
  | .blake2b person i =>
    if o = .post then pure (zeroOut (.blake2b person i)) else pubOp (.blake2b person i)
  | .blake2bKey40 k person i =>
    if o = .post then pure (zeroOut (.blake2bKey40 k person i))
    else pubOp (.blake2bKey40 k person i)
  | .blake2bKey20 k person i =>
    if o = .post then pure (zeroOut (.blake2bKey20 k person i))
    else pubOp (.blake2bKey20 k person i)

/-- **A label game.** Uniform sampling passes through; a hash query is answered by `labStep` on
the base state, and its point is logged if its owner is not honest. -/
def labImpl (S : Node) (ops : LabOps γ) : QueryImpl ownedGameSpec (StateT (LState γ) ProbComp) :=
  ⟨fun
    | .inl n => StateT.mk fun st => (fun u => (u, st)) <$> (unifSpec.query n : ProbComp _)
    | .inr (o, t) => StateT.mk fun st =>
      (fun z => (z.1, (z.2, qlogStep o t st.2))) <$> (labStep S ops o t).run st.1⟩

theorem labImpl_run_inl (S : Node) (ops : LabOps γ) (n : ℕ) (st : LState γ) :
    (labImpl S ops (.inl n)).run st = (fun u => (u, st)) <$> (unifSpec.query n : ProbComp _) :=
  rfl

theorem labImpl_run_inr (S : Node) (ops : LabOps γ) (o : Owner) (t : Point) (st : LState γ) :
    (labImpl S ops (.inr (o, t))).run st =
      (fun z => (z.1, (z.2, qlogStep o t st.2))) <$> (labStep S ops o t).run st.1 := rfl

/-- The query log after one step of a label game. -/
theorem log_labImpl_step {γ : Type} (S : Node) (ops : LabOps γ) (t : ownedGameSpec.Domain)
    (st : LState γ) : ∀ z ∈ support ((labImpl S ops t).run st), z.2.2 =
      match t with
      | .inl _ => st.2
      | .inr (o, x) => qlogStep o x st.2 := by
  intro z hz
  rcases t with n | ⟨o, t⟩
  · rw [labImpl_run_inl, support_map] at hz
    obtain ⟨_, -, rfl⟩ := hz
    rfl
  · rw [labImpl_run_inr, support_map] at hz
    obtain ⟨_, -, rfl⟩ := hz
    rfl

theorem labStep_cell_post_read (S : Node) (ops : LabOps γ) (A : Address) :
    labStep S ops .post (.blake2s noPersonalization (fBytes S A zeroNode)) =
      toOut _ <$> ops.rd A := by
  simp only [labStep, cellOf_fBytes, ↓reduceIte]

theorem labStep_cell_post_touch (S : Node) (ops : LabOps γ) (A : Address) {X : Node}
    (hX : X ≠ zeroNode) :
    labStep S ops .post (.blake2s noPersonalization (fBytes S A X)) =
      (fun _ => toOut _ zeroNode) <$> ops.tc A := by
  simp only [labStep, cellOf_fBytes, hX, ↓reduceIte]

theorem labStep_cell (S : Node) (ops : LabOps γ) {o : Owner} (ho : o ≠ .post) (A : Address)
    (X : Node) : labStep S ops o (.blake2s noPersonalization (fBytes S A X)) =
      ops.cls o A X (fBytes S A X) := by
  simp only [labStep, cellOf_fBytes, ho, ↓reduceIte]

theorem labStep_of_not_cell (S : Node) (ops : LabOps γ) {o : Owner} (ho : o ≠ .post) {t : Point}
    (ht : ¬ IsCellPoint S t) : labStep S ops o t = pubOp t := by
  cases t with
  | blake2s person i =>
    cases h : cellOf S (.blake2s person i) with
    | none => simp only [labStep, h, ho, ↓reduceIte]
    | some AX => exact (ht ⟨AX.1, AX.2, eq_of_cellOf h⟩).elim
  | blake2b person i => simp only [labStep, ho, ↓reduceIte]
  | blake2bKey40 k person i => simp only [labStep, ho, ↓reduceIte]
  | blake2bKey20 k person i => simp only [labStep, ho, ↓reduceIte]

theorem labStep_post_of_not_cell (S : Node) (ops : LabOps γ) {t : Point}
    (ht : ¬ IsCellPoint S t) : labStep S ops .post t = pure (zeroOut t) := by
  cases t with
  | blake2s person i =>
    cases h : cellOf S (.blake2s person i) with
    | none => simp only [labStep, h, ↓reduceIte]
    | some AX => exact (ht ⟨AX.1, AX.2, eq_of_cellOf h⟩).elim
  | blake2b person i => simp only [labStep, ↓reduceIte]
  | blake2bKey40 k person i => simp only [labStep, ↓reduceIte]
  | blake2bKey20 k person i => simp only [labStep, ↓reduceIte]

/-! ## The three games -/

/-- **The faithful game.** A read and a touch draw the label. A query at a point of F with the
honest payload draws or reads the label of its address; with another payload it goes to the main
cache. -/
def faithOps (s : Node) : LabOps Unit where
  rd A := drawOp A
  tc A := (fun _ => ()) <$> drawOp A
  cls _ A X i := StateT.mk fun b =>
    if Expected s b.2.1 A X then (toOut i <$> drawOp A).run b
    else (pubOp (.blake2s noPersonalization i)).run b

/-- The parent of `A` is named and drawn with the label `X`. -/
def MaskMatch (b : LBase (Address → Bool)) (A : Address) (X : Node) : Prop :=
  ∃ c, par A = some c ∧ b.2.1 c = some X ∧ b.2.2 c = true

instance (b : LBase (Address → Bool)) (A : Address) (X : Node) : Decidable (MaskMatch b A X) :=
  match h : par A with
  | some c => decidable_of_iff (b.2.1 c = some X ∧ b.2.2 c = true)
      ⟨fun hc => ⟨c, h, hc⟩, fun ⟨c', hc', hl⟩ => by
        rw [h] at hc'
        exact (Option.some.inj hc') ▸ hl⟩
  | none => isFalse fun ⟨c', hc', _⟩ => by rw [h] at hc'; cases hc'

/-- Draw the label of `A` and name the cell. -/
def nameOp (A : Address) : StateT (LBase (Address → Bool)) ProbComp Node :=
  StateT.mk fun b =>
    (fun z => (z.1, (z.2.1, z.2.2.1, Function.update z.2.2.2 A true))) <$> (drawOp A).run b

theorem nameOp_run (A : Address) (b : LBase (Address → Bool)) :
    (nameOp A).run b =
      (fun z => (z.1, (z.2.1, z.2.2.1, Function.update z.2.2.2 A true))) <$> (drawOp A).run b :=
  rfl

/-- **The masked game.** A touch draws the label of a cell without naming the cell, and a read
names it. A query of a non-honest owner at a point of F is answered by the label of its address
only if the parent is named and drawn with the payload, and then the cell is named; otherwise it
goes to the main cache. A query of an honest owner at a point of F is answered with zeros. -/
def maskOps : LabOps (Address → Bool) where
  rd A := nameOp A
  tc A := (fun _ => ()) <$> drawOp A
  cls o A X i := StateT.mk fun b =>
    if o.honest = true then pure (toOut i zeroNode, b)
    else if MaskMatch b A X then (toOut i <$> nameOp A).run b
    else (pubOp (.blake2s noPersonalization i)).run b

/-- **The deferred game.** A touch records the cell as pending and draws nothing, and a read
draws the label. A query of a non-honest owner at a point of F is answered by the label of its
address if the parent is drawn with the payload; otherwise it goes to the main cache. A query of
an honest owner at a point of F is answered with zeros. -/
def deferOps : LabOps (List Address) where
  rd A := drawOp A
  tc A := StateT.mk fun b => pure ((), (b.1, b.2.1, b.2.2 ++ [A]))
  cls o A X i := StateT.mk fun b =>
    if o.honest = true then pure (toOut i zeroNode, b)
    else if Linked b.2.1 A X then (toOut i <$> drawOp A).run b
    else (pubOp (.blake2s noPersonalization i)).run b

/-! ## Rewritings that drop queries -/

/-- The queries of the owner `post` are answered with zeros, without a query. -/
def noPost : QueryImpl ownedGameSpec (OracleComp ownedGameSpec) :=
  ⟨fun
    | .inl n => liftM (ownedGameSpec.query (.inl n))
    | .inr (o, t) =>
      if o = .post then pure (zeroOut t) else liftM (ownedGameSpec.query (.inr (o, t)))⟩

/-- The queries of the honest owners other than `post` at the points of F under `S` are answered
with zeros, without a query. -/
def dropCells (S : Node) : QueryImpl ownedGameSpec (OracleComp ownedGameSpec) :=
  ⟨fun
    | .inl n => liftM (ownedGameSpec.query (.inl n))
    | .inr (o, t) =>
      if o ≠ .post ∧ o.honest = true ∧ IsCellPoint S t then pure (zeroOut t)
      else liftM (ownedGameSpec.query (.inr (o, t)))⟩

theorem fixesOthers_noPost : FixesOthers noPost :=
  ⟨fun _ => rfl, fun o t ho => by
    have : o ≠ .post := by rintro rfl; cases ho
    simp [noPost, this]⟩

theorem fixesOthers_dropCells (S : Node) : FixesOthers (dropCells S) :=
  ⟨fun _ => rfl, fun o t ho => by simp [dropCells, ho]⟩

/-! ## The faithful game against the random oracle -/

/-- The state of the random oracle with a query log that a state of the faithful game stands for
under the secret `s`. -/
def faithMerge (S s : Node) (st : LState Unit) : LogState :=
  (labMerge S s st.1.1 st.1.2.1, st.2)

/-- A query to the main cache at a point that is not a call of F with its honest payload, read
through the merge, is the query of the random oracle on the merged cache. -/
theorem map_pubOp_merge (S s : Node) {t : Point} (b : LBase Unit)
    (h : ∀ A X, t = .blake2s noPersonalization (fBytes S A X) → ¬ Expected s b.2.1 A X) :
    (fun z : t.Out × LBase Unit => (z.1, labMerge S s z.2.1 z.2.2.1)) <$> (pubOp t).run b =
      (hashSpec.randomOracle t).run (labMerge S s b.1 b.2.1) := by
  have hm : labMerge S s b.1 b.2.1 t = b.1 t := labMerge_apply_of_not S s _ _ h
  rw [randomOracle.run_eq, hm]
  cases hb : b.1 t with
  | some u =>
    rw [pubOp_run_of_some hb, map_pure]
  | none =>
    rw [pubOp_run_of_none hb, Functor.map_map]
    simp only [bind_pure_comp]
    refine congrArg (· <$> _) (funext fun u => ?_)
    simp only [labMerge_main S s b.1 b.2.1 h u]

/-- A step of the faithful game with an owner other than `post` leaves the state, or fills the
main cache at a point that is not a call of F with its honest payload, or draws the label of an
address whose honest payload is the payload of the query. -/
theorem faith_step_cases (S s : Node) {o : Owner} (ho : o ≠ .post) (t : Point) (b : LBase Unit)
    {z : t.Out × LBase Unit} (hz : z ∈ support ((labStep S (faithOps s) o t).run b)) :
    z.2 = b ∨
    (b.1 t = none ∧
      (∀ A X, t = .blake2s noPersonalization (fBytes S A X) → ¬ Expected s b.2.1 A X) ∧
      z.2 = (b.1.cacheQuery t z.1, b.2)) ∨
    (∃ A X u, t = .blake2s noPersonalization (fBytes S A X) ∧ Expected s b.2.1 A X ∧
      b.2.1 A = none ∧
      z.2 = (b.1, b.2.1.cacheQuery A u, b.2.2)) := by
  by_cases hc : IsCellPoint S t
  · obtain ⟨A, X, rfl⟩ : ∃ A X, t = .blake2s noPersonalization (fBytes S A X) := hc
    rw [labStep_cell S _ ho] at hz
    by_cases hE : Expected s b.2.1 A X
    · have hz' : z ∈ support ((toOut (fBytes S A X) <$> drawOp A).run b) := by
        simpa only [faithOps, StateT.run_mk, hE, ↓reduceIte] using hz
      rw [StateT.run_map, support_map] at hz'
      obtain ⟨w, hw, rfl⟩ := hz'
      rcases mem_support_drawOp hw with ⟨-, e⟩ | ⟨hn, e⟩
      · exact .inl e
      · exact .inr (.inr ⟨A, X, w.1, rfl, hE, hn, e⟩)
    · have hz' : z ∈ support ((pubOp (.blake2s noPersonalization (fBytes S A X))).run b) := by
        simpa only [faithOps, StateT.run_mk, hE, ↓reduceIte] using hz
      rcases mem_support_pubOp hz' with ⟨-, e⟩ | ⟨hn, e⟩
      · exact .inl e
      · refine .inr (.inl ⟨hn, fun A' X' hA' hE' => ?_, e⟩)
        obtain ⟨rfl, rfl⟩ := fBytes_inj (Point.blake2s.inj hA').2
        exact hE hE'
  · rw [labStep_of_not_cell S _ ho hc] at hz
    rcases mem_support_pubOp hz with ⟨-, e⟩ | ⟨hn, e⟩
    · exact .inl e
    · exact .inr (.inl ⟨hn, fun A X hA _ => hc ⟨A, X, hA⟩, e⟩)

/-- A step of the composition with `noPost` of a handler: a query of `post` returns zeros. -/
theorem compose_noPost_run_post {σ : Type} (impl : QueryImpl ownedGameSpec (StateT σ ProbComp))
    (t : Point) (st : σ) :
    ((impl ∘ₛ noPost) (.inr (Owner.post, t))).run st = pure (zeroOut t, st) := by
  simp [noPost]

/-- A step of the composition with `noPost` of a handler: other queries are unchanged. -/
theorem compose_noPost_of_ne {σ : Type} (impl : QueryImpl ownedGameSpec (StateT σ ProbComp))
    {o : Owner} (ho : o ≠ .post) (t : Point) :
    (impl ∘ₛ noPost) (.inr (o, t)) = impl (.inr (o, t)) := by
  simp [noPost, ho]

theorem compose_noPost_inl {σ : Type} (impl : QueryImpl ownedGameSpec (StateT σ ProbComp))
    (n : ℕ) : (impl ∘ₛ noPost) (.inl n) = impl (.inl n) := by
  simp [noPost]

/-- The faithful game without cell operations keeps the labels closed. -/
theorem preservesInv_faith_closed (S s : Node) :
    QueryImpl.PreservesInv (labImpl S (faithOps s) ∘ₛ noPost)
      fun st : LState Unit => Closed st.1.2.1 := by
  intro t st hst z hz
  rcases t with n | ⟨o, t⟩
  · rw [compose_noPost_inl, labImpl_run_inl, support_map] at hz
    obtain ⟨_, -, rfl⟩ := hz
    exact hst
  · by_cases ho : o = .post
    · subst ho
      rw [compose_noPost_run_post, support_pure, Set.mem_singleton_iff] at hz
      rw [hz]
      exact hst
    · rw [compose_noPost_of_ne _ ho, labImpl_run_inr, support_map] at hz
      obtain ⟨w, hw, rfl⟩ := hz
      rcases faith_step_cases S s ho t st.1 hw with e | ⟨-, -, e⟩ | ⟨A, X, u, -, hE, -, e⟩
      · simpa only [e] using hst
      · simpa only [e] using hst
      · simp only [e]
        refine hst.cacheQuery u fun c hc => ?_
        have h := hE
        unfold Expected at h
        rw [expPayload_of_par hc] at h
        rw [h]
        exact Option.some_ne_none X

/-- The faithful game without cell operations keeps a conflict. -/
theorem preservesInv_faith_conflict (S s : Node) :
    QueryImpl.PreservesInv (labImpl S (faithOps s) ∘ₛ noPost)
      fun st : LState Unit => LabConflict S s st.1.1 st.1.2.1 := by
  intro t st hst z hz
  rcases t with n | ⟨o, t⟩
  · rw [compose_noPost_inl, labImpl_run_inl, support_map] at hz
    obtain ⟨_, -, rfl⟩ := hz
    exact hst
  · by_cases ho : o = .post
    · subst ho
      rw [compose_noPost_run_post, support_pure, Set.mem_singleton_iff] at hz
      rw [hz]
      exact hst
    · rw [compose_noPost_of_ne _ ho, labImpl_run_inr, support_map] at hz
      obtain ⟨w, hw, rfl⟩ := hz
      rcases faith_step_cases S s ho t st.1 hw with e | ⟨hn, -, e⟩ | ⟨A, X, u, -, -, hn, e⟩
      · simpa only [e] using hst
      · simp only [e]
        exact hst.mono (QueryCache.le_cacheQuery _ hn) le_rfl
      · simp only [e]
        exact hst.mono le_rfl (QueryCache.le_cacheQuery _ hn)

/-- **The faithful game is the random oracle until a conflict.** Without cell operations, from a
state with closed labels and no conflict, each step of the faithful game, read through the merge
and restricted to the outcomes without a conflict, is dominated by the step of the random
oracle. -/
theorem dominated_faith_real (S s : Node) :
    QueryImpl.DominatedUntilBad (labImpl S (faithOps s) ∘ₛ noPost) (logImplQ ∘ₛ noPost)
      (faithMerge S s) (fun st => Closed st.1.2.1)
      (fun st => LabConflict S s st.1.1 st.1.2.1) := by
  -- a step whose merged outcome is the outcome of the random oracle
  have heq : ∀ {β : Type} (m₁ : ProbComp (β × LState Unit)) (m₂ : ProbComp (β × LogState)),
      (fun z => (z.1, faithMerge S s z.2)) <$> m₁ = m₂ → ∀ Q : β × LogState → Prop,
      Pr{let z ← m₁}[Q (z.1, faithMerge S s z.2) ∧ ¬ LabConflict S s z.2.1.1 z.2.1.2.1] ≤
        Pr{let z ← m₂}[Q z] := by
    intro β m₁ m₂ h Q
    rw [← h, prEvent_map]
    exact prEvent_mono _ _ _ fun z hz => hz.1
  intro t st hcl hbad Q
  rcases t with n | ⟨o, t⟩
  · rw [compose_noPost_inl, compose_noPost_inl]
    refine heq _ _ ?_ Q
    rw [labImpl_run_inl, logImplQ_run_inl, Functor.map_map]
  · by_cases ho : o = .post
    · subst ho
      rw [compose_noPost_run_post, compose_noPost_run_post]
      exact heq _ _ (by rw [map_pure]) Q
    · obtain ⟨⟨main, lab, u₀⟩, ql⟩ := st
      have hfm : faithMerge S s ((main, lab, u₀), ql) = (labMerge S s main lab, ql) := rfl
      rw [compose_noPost_of_ne _ ho, compose_noPost_of_ne _ ho, labImpl_run_inr,
        logImplQ_run_inr, hfm]
      -- a query that goes to the main cache
      have hpub : (∀ A X, t = .blake2s noPersonalization (fBytes S A X) → ¬ Expected s lab A X) →
          (fun z : t.Out × LState Unit => (z.1, faithMerge S s z.2)) <$>
            ((fun z : t.Out × LBase Unit => (z.1, (z.2, qlogStep o t ql))) <$>
              (pubOp t).run (main, lab, u₀)) =
          (fun z => (z.1, (z.2, qlogStep o t ql))) <$>
            (hashSpec.randomOracle t).run (labMerge S s main lab) := by
        intro h
        rw [← map_pubOp_merge S s (main, lab, u₀) h, Functor.map_map, Functor.map_map]
        rfl
      by_cases hc : IsCellPoint S t
      · obtain ⟨A, X, rfl⟩ : ∃ A X, t = .blake2s noPersonalization (fBytes S A X) := hc
        rw [labStep_cell S _ ho]
        by_cases hE : Expected s lab A X
        · have hrun : ((faithOps s).cls o A X (fBytes S A X)).run (main, lab, u₀) =
              (toOut (fBytes S A X) <$> drawOp A).run (main, lab, u₀) := by
            simp only [faithOps, StateT.run_mk, hE, ↓reduceIte]
          rw [hrun, StateT.run_map]
          have hm : labMerge S s main lab (.blake2s noPersonalization (fBytes S A X)) =
              (lab A).map (toOut _) := labMerge_apply_expected main hE
          cases hA : lab A with
          | some v =>
            refine heq _ _ ?_ Q
            rw [drawOp_run_of_some (b := (main, lab, u₀)) hA, randomOracle.run_eq, hm, hA]
            simp only [map_pure, Option.map_some]
            rfl
          | none =>
            rw [drawOp_run_of_none (b := (main, lab, u₀)) hA, randomOracle.run_eq, hm, hA]
            simp only [Option.map_none, bind_pure_comp, Functor.map_map]
            refine prEvent_mono _ _ _ fun u hu => ?_
            have hd := labMerge_draw (S := S) hE hA hcl u hu.2
            have hst : faithMerge S s ((main, lab.cacheQuery A u, u₀),
                qlogStep o (.blake2s noPersonalization (fBytes S A X)) ql) =
                ((labMerge S s main lab).cacheQuery (.blake2s noPersonalization (fBytes S A X))
                    (toOut (fBytes S A X) u),
                  qlogStep o (.blake2s noPersonalization (fBytes S A X)) ql) := by
              simp only [faithMerge, hd]
            have h1 := hu.1
            simp only [hst] at h1
            exact h1
        · have hrun : ((faithOps s).cls o A X (fBytes S A X)).run (main, lab, u₀) =
              (pubOp (.blake2s noPersonalization (fBytes S A X))).run (main, lab, u₀) := by
            simp only [faithOps, StateT.run_mk, hE, ↓reduceIte]
          rw [hrun]
          refine heq _ _ (hpub fun A' X' hA' hE' => ?_) Q
          obtain ⟨rfl, rfl⟩ := fBytes_inj (Point.blake2s.inj hA').2
          exact hE hE'
      · rw [labStep_of_not_cell S _ ho hc]
        exact heq _ _ (hpub fun A X hA _ => hc ⟨A, X, hA⟩) Q

/-- **Real against faithful.** For a computation without queries of the owner `post`, from a
main cache without a point of F with payload `s` at an address without parent: an event of the
run of the random oracle is at most the event on the merged state, or a conflict, in the run of
the faithful game. -/
theorem prEvent_logImplQ_le_faith (S s : Node) {α : Type} (oa : OracleComp ownedGameSpec α)
    {main₀ : hashSpec.QueryCache}
    (h₀ : ∀ A, par A = none → main₀ (.blake2s noPersonalization (fBytes S A s)) = none)
    (P : α × LogState → Prop) :
    Pr{let z ← (simulateQ logImplQ (simulateQ noPost oa)).run (main₀, [])}[P z] ≤
      Pr{let z ← (simulateQ (labImpl S (faithOps s)) (simulateQ noPost oa)).run
          ((main₀, ∅, ()), [])}[
        P (z.1, faithMerge S s z.2) ∨ LabConflict S s z.2.1.1 z.2.1.2.1] := by
  have h := (dominated_faith_real S s).prEvent_simulateQ_run_le_map_or_bad
    (preservesInv_faith_closed S s) (preservesInv_faith_conflict S s) oa
    (((main₀, ∅, ()), []) : LState Unit) closed_empty P
  have hinit : faithMerge S s (((main₀, ∅, ()), []) : LState Unit) = (main₀, []) := by
    simp only [faithMerge, labMerge_empty h₀]
  rw [hinit, QueryImpl.simulateQ_compose, QueryImpl.simulateQ_compose] at h
  exact h

/-! ## Steps only add entries -/

/-- The main cache and the labels of `b'` extend those of `b`. -/
def LLe (b b' : LBase γ) : Prop := b.1 ≤ b'.1 ∧ b.2.1 ≤ b'.2.1

theorem LLe.refl (b : LBase γ) : LLe b b := ⟨le_rfl, le_rfl⟩

theorem LLe.trans {b₁ b₂ b₃ : LBase γ} (h₁ : LLe b₁ b₂) (h₂ : LLe b₂ b₃) : LLe b₁ b₃ :=
  ⟨h₁.1.trans h₂.1, h₁.2.trans h₂.2⟩

theorem lle_of_mem_support_pubOp {t : Point} {b : LBase γ} {z : t.Out × LBase γ}
    (hz : z ∈ support ((pubOp t).run b)) : LLe b z.2 := by
  rcases mem_support_pubOp hz with ⟨-, e⟩ | ⟨hn, e⟩
  · rw [e]
    exact LLe.refl b
  · rw [e]
    exact ⟨QueryCache.le_cacheQuery _ hn, le_rfl⟩

theorem lle_of_mem_support_drawOp {A : Address} {b : LBase γ} {z : Node × LBase γ}
    (hz : z ∈ support ((drawOp A).run b)) : LLe b z.2 := by
  rcases mem_support_drawOp hz with ⟨-, e⟩ | ⟨hn, e⟩
  · rw [e]
    exact LLe.refl b
  · rw [e]
    exact ⟨le_rfl, QueryCache.le_cacheQuery _ hn⟩

/-- The operations of a game only add entries to the main cache and to the labels. -/
structure LabOps.Mono (ops : LabOps γ) : Prop where
  rd : ∀ A b, ∀ z ∈ support ((ops.rd A).run b), LLe b z.2
  tc : ∀ A b, ∀ z ∈ support ((ops.tc A).run b), LLe b z.2
  cls : ∀ o A X i b, ∀ z ∈ support ((ops.cls o A X i).run b), LLe b z.2

/-- A hash query of a game with monotone operations only adds entries. -/
theorem lle_of_mem_support_labStep (S : Node) {ops : LabOps γ} (hops : ops.Mono) (o : Owner)
    (t : Point) (b : LBase γ) {z : t.Out × LBase γ}
    (hz : z ∈ support ((labStep S ops o t).run b)) : LLe b z.2 := by
  by_cases hc : IsCellPoint S t
  · obtain ⟨A, X, rfl⟩ : ∃ A X, t = .blake2s noPersonalization (fBytes S A X) := hc
    by_cases ho : o = .post
    · subst ho
      by_cases hX : X = zeroNode
      · subst hX
        rw [labStep_cell_post_read, StateT.run_map, support_map] at hz
        obtain ⟨w, hw, rfl⟩ := hz
        exact hops.rd A b w hw
      · rw [labStep_cell_post_touch S ops A hX, StateT.run_map, support_map] at hz
        obtain ⟨w, hw, rfl⟩ := hz
        exact hops.tc A b w hw
    · rw [labStep_cell S ops ho] at hz
      exact hops.cls o A X _ b z hz
  · by_cases ho : o = .post
    · subst ho
      rw [labStep_post_of_not_cell S ops hc] at hz
      simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
      rw [hz]
      exact LLe.refl b
    · rw [labStep_of_not_cell S ops ho hc] at hz
      exact lle_of_mem_support_pubOp hz

/-- The main cache, the labels and the query log of `st'` extend those of `st`. -/
def SLe (st st' : LState γ) : Prop := LLe st.1 st'.1 ∧ st.2 ⊆ st'.2

theorem SLe.refl (st : LState γ) : SLe st st := ⟨LLe.refl _, List.Subset.refl _⟩

theorem SLe.trans {s₁ s₂ s₃ : LState γ} (h₁ : SLe s₁ s₂) (h₂ : SLe s₂ s₃) : SLe s₁ s₃ :=
  ⟨h₁.1.trans h₂.1, List.Subset.trans h₁.2 h₂.2⟩

/-- A step of a game with monotone operations only adds entries. -/
theorem sle_of_mem_support_labImpl (S : Node) {ops : LabOps γ} (hops : ops.Mono)
    (t : ownedGameSpec.Domain) (st : LState γ) {z : ownedGameSpec.Range t × LState γ}
    (hz : z ∈ support ((labImpl S ops t).run st)) : SLe st z.2 := by
  rcases t with n | ⟨o, t⟩
  · rw [labImpl_run_inl, support_map] at hz
    obtain ⟨_, -, rfl⟩ := hz
    exact SLe.refl st
  · rw [labImpl_run_inr, support_map] at hz
    obtain ⟨w, hw, rfl⟩ := hz
    exact ⟨lle_of_mem_support_labStep S hops o t st.1 hw, subset_qlogStep o t st.2⟩

/-- A run of a game with monotone operations only adds entries. -/
theorem sle_of_mem_support_run_labImpl (S : Node) {ops : LabOps γ} (hops : ops.Mono) {α : Type}
    (oa : OracleComp ownedGameSpec α) (st : LState γ) {z : α × LState γ}
    (hz : z ∈ support ((simulateQ (labImpl S ops) oa).run st)) : SLe st z.2 :=
  OracleComp.simulateQ_run_preservesInv (labImpl S ops) (fun st' => SLe st st')
    (fun t st' hst' _ hy => hst'.trans (sle_of_mem_support_labImpl S hops t st' hy))
    oa st (SLe.refl st) z hz

/-- The outcomes of naming a cell: the outcome of the draw, with the cell named. -/
theorem mem_support_nameOp {A : Address} {b : LBase (Address → Bool)}
    {z : Node × LBase (Address → Bool)} (hz : z ∈ support ((nameOp A).run b)) :
    ∃ w ∈ support ((drawOp A).run b),
      z = (w.1, (w.2.1, w.2.2.1, Function.update w.2.2.2 A true)) := by
  rw [nameOp_run, support_map] at hz
  obtain ⟨w, hw, rfl⟩ := hz
  exact ⟨w, hw, rfl⟩

theorem lle_of_mem_support_nameOp {A : Address} {b : LBase (Address → Bool)}
    {z : Node × LBase (Address → Bool)} (hz : z ∈ support ((nameOp A).run b)) : LLe b z.2 := by
  obtain ⟨w, hw, rfl⟩ := mem_support_nameOp hz
  have h := lle_of_mem_support_drawOp hw
  exact ⟨h.1, h.2⟩

theorem maskOps_mono : maskOps.Mono where
  rd _ _ _ hz := lle_of_mem_support_nameOp hz
  tc A b z hz := by
    simp only [maskOps, StateT.run_map, support_map] at hz
    obtain ⟨w, hw, rfl⟩ := hz
    exact lle_of_mem_support_drawOp hw
  cls o A X i b z hz := by
    by_cases ho : o.honest = true
    · have hz' : z ∈ support (pure (toOut i zeroNode, b) : ProbComp _) := by
        simpa only [maskOps, StateT.run_mk, ho, ↓reduceIte] using hz
      rw [support_pure, Set.mem_singleton_iff] at hz'
      rw [hz']
      exact LLe.refl b
    · by_cases hm : MaskMatch b A X
      · have hz' : z ∈ support ((toOut i <$> nameOp A).run b) := by
          simpa only [maskOps, StateT.run_mk, ho, hm, Bool.false_eq_true, ↓reduceIte] using hz
        rw [StateT.run_map, support_map] at hz'
        obtain ⟨w, hw, rfl⟩ := hz'
        exact lle_of_mem_support_nameOp hw
      · have hz' : z ∈ support ((pubOp (.blake2s noPersonalization i)).run b) := by
          simpa only [maskOps, StateT.run_mk, ho, hm, Bool.false_eq_true, ↓reduceIte] using hz
        exact lle_of_mem_support_pubOp hz'

theorem deferOps_mono : deferOps.Mono where
  rd _ _ _ hz := lle_of_mem_support_drawOp hz
  tc A b z hz := by
    simp only [deferOps, StateT.run_mk, support_pure, Set.mem_singleton_iff] at hz
    rw [hz]
    exact LLe.refl b
  cls o A X i b z hz := by
    by_cases ho : o.honest = true
    · have hz' : z ∈ support (pure (toOut i zeroNode, b) : ProbComp _) := by
        simpa only [deferOps, StateT.run_mk, ho, ↓reduceIte] using hz
      rw [support_pure, Set.mem_singleton_iff] at hz'
      rw [hz']
      exact LLe.refl b
    · by_cases hm : Linked b.2.1 A X
      · have hz' : z ∈ support ((toOut i <$> drawOp A).run b) := by
          simpa only [deferOps, StateT.run_mk, ho, hm, Bool.false_eq_true, ↓reduceIte] using hz
        rw [StateT.run_map, support_map] at hz'
        obtain ⟨w, hw, rfl⟩ := hz'
        exact lle_of_mem_support_drawOp hw
      · have hz' : z ∈ support ((pubOp (.blake2s noPersonalization i)).run b) := by
          simpa only [deferOps, StateT.run_mk, ho, hm, Bool.false_eq_true, ↓reduceIte] using hz
        exact lle_of_mem_support_pubOp hz'

/-! ## The masked game against the faithful game -/

/-- The state of the faithful game that a state of the masked game stands for: the names are
forgotten. -/
def forgetNames (st : LState (Address → Bool)) : LState Unit := ((st.1.1, st.1.2.1, ()), st.2)

/-- The base state without its third component. -/
def forgetB (b : LBase γ) : LBase Unit := (b.1, b.2.1, ())

theorem map_pubOp_forget (t : Point) (b : LBase γ) :
    (fun z : t.Out × LBase γ => (z.1, forgetB z.2)) <$> (pubOp t).run b =
      (pubOp t).run (forgetB b) := by
  simp only [pubOp_run, Functor.map_map, forgetB]

theorem map_drawOp_forget (A : Address) (b : LBase γ) :
    (fun z : Node × LBase γ => (z.1, forgetB z.2)) <$> (drawOp A).run b =
      (drawOp A).run (forgetB b) := by
  simp only [drawOp_run, Functor.map_map, forgetB]

theorem map_nameOp_forget (A : Address) (b : LBase (Address → Bool)) :
    (fun z : Node × LBase (Address → Bool) => (z.1, forgetB z.2)) <$> (nameOp A).run b =
      (drawOp A).run (forgetB b) := by
  rw [nameOp_run, Functor.map_map, ← map_drawOp_forget]
  rfl

/-- A step of the composition with `dropCells` of a handler: a query of an honest owner other
than `post` at a point of F returns zeros. -/
theorem compose_dropCells_run_drop {σ : Type} (S : Node)
    (impl : QueryImpl ownedGameSpec (StateT σ ProbComp)) {o : Owner} {t : Point}
    (h : o ≠ .post ∧ o.honest = true ∧ IsCellPoint S t) (st : σ) :
    ((impl ∘ₛ dropCells S) (.inr (o, t))).run st = pure (zeroOut t, st) := by
  simp [dropCells, h]

/-- A step of the composition with `dropCells` of a handler: other queries are unchanged. -/
theorem compose_dropCells_of_not {σ : Type} (S : Node)
    (impl : QueryImpl ownedGameSpec (StateT σ ProbComp)) {o : Owner} {t : Point}
    (h : ¬ (o ≠ .post ∧ o.honest = true ∧ IsCellPoint S t)) :
    (impl ∘ₛ dropCells S) (.inr (o, t)) = impl (.inr (o, t)) := by
  simp only [QueryImpl.apply_compose, dropCells, h, ↓reduceIte, simulateQ_spec_query]

theorem compose_dropCells_inl {σ : Type} (S : Node)
    (impl : QueryImpl ownedGameSpec (StateT σ ProbComp)) (n : ℕ) :
    (impl ∘ₛ dropCells S) (.inl n) = impl (.inl n) := by
  simp [dropCells]

/-- The masked game keeps a conflict. -/
theorem preservesInv_mask_conflict (S s : Node) :
    QueryImpl.PreservesInv (labImpl S maskOps)
      fun st : LState (Address → Bool) => LabConflict S s st.1.1 st.1.2.1 :=
  fun t st hst _ hz =>
    let h := sle_of_mem_support_labImpl S maskOps_mono t st hz
    hst.mono h.1.1 h.1.2

/-- **The masked game is dominated by the faithful game until a conflict.** From a state without
a conflict, each step of the masked game, with the names forgotten and restricted to the outcomes
without a conflict, is dominated by the step of the faithful game without honest queries at
points of F. The two games differ at a query of a non-honest owner at a point of F whose payload
is the label of a parent that is not named; the masked game sends it to the main cache, which is
a conflict. -/
theorem dominated_mask_faith (S s : Node) :
    QueryImpl.DominatedUntilBad (labImpl S maskOps) (labImpl S (faithOps s) ∘ₛ dropCells S)
      forgetNames (fun _ => True) (fun st => LabConflict S s st.1.1 st.1.2.1) := by
  have heq : ∀ {β : Type} (m₁ : ProbComp (β × LState (Address → Bool)))
      (m₂ : ProbComp (β × LState Unit)),
      (fun z => (z.1, forgetNames z.2)) <$> m₁ = m₂ → ∀ Q : β × LState Unit → Prop,
      Pr{let z ← m₁}[Q (z.1, forgetNames z.2) ∧ ¬ LabConflict S s z.2.1.1 z.2.1.2.1] ≤
        Pr{let z ← m₂}[Q z] := by
    intro β m₁ m₂ h Q
    rw [← h, prEvent_map]
    exact prEvent_mono _ _ _ fun z hz => hz.1
  intro t st _ hbad Q
  rcases t with n | ⟨o, t⟩
  · rw [compose_dropCells_inl]
    refine heq _ _ ?_ Q
    rw [labImpl_run_inl, labImpl_run_inl, Functor.map_map]
  · obtain ⟨b, ql⟩ := st
    -- steps of the base state that agree after forgetting the names
    have hstep : ∀ (m₁ : ProbComp (t.Out × LBase (Address → Bool)))
        (m₂ : ProbComp (t.Out × LBase Unit)),
        (fun z => (z.1, forgetB z.2)) <$> m₁ = m₂ →
        (fun z : t.Out × LState (Address → Bool) => (z.1, forgetNames z.2)) <$>
          ((fun z : t.Out × LBase (Address → Bool) => (z.1, (z.2, qlogStep o t ql))) <$> m₁) =
          (fun z : t.Out × LBase Unit => (z.1, (z.2, qlogStep o t ql))) <$> m₂ := by
      intro m₁ m₂ h
      rw [← h, Functor.map_map, Functor.map_map]
      rfl
    by_cases hd : o ≠ .post ∧ o.honest = true ∧ IsCellPoint S t
    · obtain ⟨ho, hh, hc⟩ := hd
      obtain ⟨A, X, rfl⟩ : ∃ A X, t = .blake2s noPersonalization (fBytes S A X) := hc
      refine heq _ _ ?_ Q
      rw [compose_dropCells_run_drop S _
        (t := .blake2s noPersonalization (fBytes S A X)) ⟨ho, hh, A, X, rfl⟩, labImpl_run_inr,
        labStep_cell S _ ho]
      have hrun : (maskOps.cls o A X (fBytes S A X)).run b =
          pure (toOut (fBytes S A X) zeroNode, b) := by
        simp only [maskOps, StateT.run_mk, hh, ↓reduceIte]
      rw [hrun, map_pure, map_pure, qlogStep_of_honest hh]
      rfl
    · rw [compose_dropCells_of_not S _ hd, labImpl_run_inr, labImpl_run_inr]
      have hfb : (forgetNames (b, ql)).1 = forgetB b := rfl
      have hfl : (forgetNames (b, ql)).2 = ql := rfl
      rw [hfb, hfl]
      by_cases hc : IsCellPoint S t
      · obtain ⟨A, X, rfl⟩ : ∃ A X, t = .blake2s noPersonalization (fBytes S A X) := hc
        by_cases ho : o = .post
        · subst ho
          by_cases hX : X = zeroNode
          · subst hX
            refine heq _ _ (hstep _ _ ?_) Q
            rw [labStep_cell_post_read, labStep_cell_post_read, StateT.run_map, StateT.run_map,
              Functor.map_map]
            have h := map_nameOp_forget A b
            show (fun z => (toOut _ z.1, forgetB z.2)) <$> (nameOp A).run b =
              (fun z : Node × LBase Unit => (toOut _ z.1, z.2)) <$> (drawOp A).run (forgetB b)
            rw [← h, Functor.map_map]
          · refine heq _ _ (hstep _ _ ?_) Q
            rw [labStep_cell_post_touch S _ A hX, labStep_cell_post_touch S _ A hX]
            simp only [maskOps, faithOps, StateT.run_map, Functor.map_map]
            rw [← map_drawOp_forget A b, Functor.map_map]
        · have hh : ¬ o.honest = true := fun hh => hd ⟨ho, hh, A, X, rfl⟩
          rw [labStep_cell S _ ho, labStep_cell S _ ho]
          by_cases hm : MaskMatch b A X
          · have hE : Expected s (forgetB b).2.1 A X := by
              obtain ⟨c, hc, hl, -⟩ := hm
              exact Linked.expected ⟨c, hc, hl⟩
            refine heq _ _ (hstep _ _ ?_) Q
            have h₁ : (maskOps.cls o A X (fBytes S A X)).run b =
                (toOut (fBytes S A X) <$> nameOp A).run b := by
              simp only [maskOps, StateT.run_mk, hh, hm, Bool.false_eq_true, ↓reduceIte]
            have h₂ : ((faithOps s).cls o A X (fBytes S A X)).run (forgetB b) =
                (toOut (fBytes S A X) <$> drawOp A).run (forgetB b) := by
              simp only [faithOps, StateT.run_mk, hE, ↓reduceIte]
            rw [h₁, h₂, StateT.run_map, StateT.run_map, Functor.map_map,
              ← map_nameOp_forget A b, Functor.map_map]
          · have h₁ : (maskOps.cls o A X (fBytes S A X)).run b =
                (pubOp (.blake2s noPersonalization (fBytes S A X))).run b := by
              simp only [maskOps, StateT.run_mk, hh, hm, Bool.false_eq_true, ↓reduceIte]
            rw [h₁]
            by_cases hE : Expected s b.2.1 A X
            · -- the masked game fills the main cache at a point with its honest payload
              refine le_of_eq_of_le (prEvent_eq_zero_of_forall_mem_support _ _ ?_) zero_le
              intro z hz hQ
              rw [support_map] at hz
              obtain ⟨w, hw, rfl⟩ := hz
              refine hQ.2 ?_
              rcases mem_support_pubOp hw with ⟨hs, e⟩ | ⟨-, e⟩
              · exact (hbad ⟨A, X, hE, by rw [hs]; exact Option.some_ne_none _⟩).elim
              · refine ⟨A, X, ?_, ?_⟩
                · simpa only [e] using hE
                · simp only [e]
                  rw [QueryCache.cacheQuery_self]
                  exact Option.some_ne_none _
            · have h₂ : ((faithOps s).cls o A X (fBytes S A X)).run (forgetB b) =
                  (pubOp (.blake2s noPersonalization (fBytes S A X))).run (forgetB b) := by
                have hE' : ¬ Expected s (forgetB b).2.1 A X := hE
                simp only [faithOps, StateT.run_mk, hE', ↓reduceIte]
              rw [h₂]
              exact heq _ _ (hstep _ _ (map_pubOp_forget _ b)) Q
      · by_cases ho : o = .post
        · subst ho
          refine heq _ _ (hstep _ _ ?_) Q
          rw [labStep_post_of_not_cell S _ hc, labStep_post_of_not_cell S _ hc]
          simp only [StateT.run_pure, map_pure]
        · rw [labStep_of_not_cell S _ ho hc, labStep_of_not_cell S _ ho hc]
          exact heq _ _ (hstep _ _ (map_pubOp_forget _ b)) Q

/-- **Faithful against masked.** An event of the run of the faithful game, on a computation
whose honest queries at points of F are dropped, is at most the event with the names forgotten,
or a conflict, in the run of the masked game. -/
theorem prEvent_faith_le_mask (S s : Node) {α : Type} (oa : OracleComp ownedGameSpec α)
    (st₀ : LState (Address → Bool)) (P : α × LState Unit → Prop) :
    Pr{let z ← (simulateQ (labImpl S (faithOps s)) (simulateQ (dropCells S) oa)).run
        (forgetNames st₀)}[P z] ≤
      Pr{let z ← (simulateQ (labImpl S maskOps) oa).run st₀}[
        P (z.1, forgetNames z.2) ∨ LabConflict S s z.2.1.1 z.2.1.2.1] := by
  have h := (dominated_mask_faith S s).prEvent_simulateQ_run_le_map_or_bad
    (fun _ _ _ _ _ => trivial) (preservesInv_mask_conflict S s) oa st₀ trivial P
  rwa [QueryImpl.simulateQ_compose] at h

end BonsaiProof.ROM
