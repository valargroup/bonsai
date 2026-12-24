import BonsaiProof.Compression.HiddenOpenDefer
import BonsaiProof.Compression.HiddenChain
import BonsaiProof.Compression.HonestShape

/-!
# Hidden walks: chains of compressions from a hidden uniform start

The generic hop of the compression model for the chains of a one-time key. A walk of the index
`i` is a sequence of cells: the cell `(i, 0)` is a fresh uniform value, and the cell
`(i, k + 1)` is the answer of the BLAKE2s compression at `pt i k r`, where `r` is the cell
`(i, k)`. A program makes the cells of a walk one by one without seeing them, reveals a cell, and
evaluates the compression at a point of a walk in public. In the real game the cells are
answers of the one lazily sampled compression function. In the ideal game every cell is a fresh
uniform value. The two games differ only if a logged compression query is made at the point of
a step that was walked hidden, and the input of such a step is never revealed.

**Setting.** A program queries the compression oracles with an owner (`oSpec`) and the oracles
of the walks (`walkSpec I`). A walk has at most `n` steps:

- `mk a`: makes the cell `a`, with no answer. The cell `(i, 0)` can be made once. The cell
  `(i, k + 1)` can be made once, for `k < n`, after `(i, k)`, unless `(i, k)` was revealed or
  the compression at the step `(i, k)` was evaluated in public.
- `get a`: reveals the cell `a`, if it was made and the next cell was not.
- `pub (a, u)`: the compression at `pt a.1 a.2 u`, without a log entry, for a step `a` below
  `n`, unless the next cell of `a` was made.

So the input of a step that was walked hidden is a cell that is never revealed, and no public
evaluation is at a hidden step. There is no secret parameter: the start of a walk is sampled
when its first cell is made. The points of different steps below `n` are different (`PtInj`);
the bound is there because the points of the compression function are finitely many.

- `realW pt n`, `idealW pt n`: the two handlers, on one type of states.
- `mergeW pt n`: the state of the real handler for a state of the ideal one: the cells of the
  hidden steps at their points, over the table of the compression function.
- `BadW pt n`: the ideal table holds the point of a hidden step.
- `dominatedW`: the ideal handler dominates the real one until `BadW`.
- `deferW pt n`, `fillW`, `intertwines_fillW`: the ideal handler with the cells sampled when they
  are revealed, and the other cells after the run.
- `DInvW`, `prEvent_fillW_le`, `prEvent_badW_ideal_le`: after the deferred run and `fillW`,
  `BadW` has probability at most `ε` times the expected number of logged points of the shape.
- `prEvent_realW_le_badM`: **the hop for an event that is bad in the ideal run.** An event of the
  output, the log, the cells and the marks that implies `BadW` on every ideal run is, in the
  real run, at most `ε` times the expected number of logged points of the shape in the ideal
  run.
- `prEvent_idealW_le_realW_add`: the reverse direction, for an event of the output and the log.
- `idealW_log_cases`, `SafeOW`, `logOutside_idealW`: in the ideal run of a program whose
  compressions with the honest owner are outside a class, the logged points of the class are
  compression queries of the program.
-/

open OracleSpec OracleComp ENNReal

namespace BonsaiProof.Compression

open BonsaiSpec BonsaiSpec.Scheme BonsaiSpec.Security BonsaiSpec.Security.Compression
  BonsaiProof.ROM

/-- The cells of the walks: the value at a step of a walk, an answer of a BLAKE2s compression. -/
abbrev cellSpec (I : Type) : OracleSpec (I × ℕ) := fun _ => Vector UInt32 8

/-- The oracles of the walks: to make a cell, to reveal a cell, and the public evaluation of the
compression at a step. -/
abbrev walkSpec (I : Type) :
    OracleSpec ((I × ℕ) ⊕ ((I × ℕ) ⊕ (I × ℕ) × Vector UInt32 8)) :=
  ((I × ℕ) →ₒ Unit) + (((I × ℕ) →ₒ Vector UInt32 8) +
    ((I × ℕ) × Vector UInt32 8 →ₒ Vector UInt32 8))

/-- The compression oracles with an owner, and the oracles of the walks. -/
abbrev owSpec (I : Type) := oSpec + walkSpec I

/-- The state of the two handlers: the lazily sampled compression function with its log, the
cells, and the marks of the steps that are public. -/
abbrev WState (I : Type) := (OCache × (cellSpec I).QueryCache) × (I × ℕ → Bool)

/-- The next cell of a walk. -/
def nx {I : Type} (a : I × ℕ) : I × ℕ := (a.1, a.2 + 1)

theorem nx_ne {I : Type} (a : I × ℕ) : nx a ≠ a := fun h => by
  have := congrArg Prod.snd h
  simp [nx] at this

theorem nx_inj {I : Type} {a b : I × ℕ} (h : nx a = nx b) : a = b := by
  obtain ⟨i, k⟩ := a
  obtain ⟨j, l⟩ := b
  simp only [nx, Prod.mk.injEq, Nat.add_right_cancel_iff] at h
  rw [h.1, h.2]

/-- Whether a cell can be made: it was not made, and it is the first cell of its walk or the
cell before it was made and its step is not public. -/
def okMk {I : Type} (n : ℕ) (made : I × ℕ → Bool) (rev : I × ℕ → Bool) : I × ℕ → Bool
  | (i, 0) => !made (i, 0)
  | (i, k + 1) => !made (i, k + 1) && made (i, k) && !rev (i, k) && decide (k < n)

/-- Whether the compression at a step can be evaluated in public: the next cell was not made,
and the step is below the bound. -/
def okPub {I : Type} (n : ℕ) (made : I × ℕ → Bool) (a : I × ℕ) : Bool :=
  !made (a.1, a.2 + 1) && decide (a.2 < n)

theorem okPub_eq_true {I : Type} {n : ℕ} {made : I × ℕ → Bool} {a : I × ℕ} :
    okPub n made a = true ↔ made (a.1, a.2 + 1) = false ∧ a.2 < n := by
  simp [okPub]

/-- Whether a cell is in the table of the cells. -/
def madeC {I : Type} (d : (cellSpec I).QueryCache) (a : I × ℕ) : Bool := (d a).isSome

theorem okMk_not_made {I : Type} {n : ℕ} {made rev : I × ℕ → Bool} {a : I × ℕ}
    (h : okMk n made rev a = true) : made a = false := by
  obtain ⟨i, _ | k⟩ := a
  · simpa [okMk] using h
  · simp only [okMk, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h
    exact h.1.1.1

theorem okMk_succ {I : Type} {n : ℕ} {made rev : I × ℕ → Bool} {i : I} {k : ℕ}
    (h : okMk n made rev (i, k + 1) = true) :
    made (i, k) = true ∧ rev (i, k) = false ∧ k < n := by
  simp only [okMk, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h
  exact ⟨h.1.1.2, h.1.2, h.2⟩

theorem okMk_congr {I : Type} {n : ℕ} {made made' rev : I × ℕ → Bool}
    (h : ∀ a, made a = made' a) (a : I × ℕ) : okMk n made rev a = okMk n made' rev a := by
  rw [show made = made' from funext h]

theorem okPub_congr {I : Type} {n : ℕ} {made made' : I × ℕ → Bool}
    (h : ∀ a, made a = made' a) (a : I × ℕ) : okPub n made a = okPub n made' a := by
  rw [show made = made' from funext h]

theorem madeC_eq_false {I : Type} {d : (cellSpec I).QueryCache} {a : I × ℕ} :
    madeC d a = false ↔ d a = none := by
  unfold madeC
  cases d a <;> simp

theorem madeC_eq_true {I : Type} {d : (cellSpec I).QueryCache} {a : I × ℕ} :
    madeC d a = true ↔ d a ≠ none := by
  unfold madeC
  cases d a <;> simp

section Walk

variable {I : Type} [DecidableEq I] (pt : I → ℕ → Vector UInt32 8 → Input UInt32) (n : ℕ)

omit n in
/-- The real step that makes a cell: a fresh uniform value for the first cell of a walk, and
the compression at the point of the cell before it for a later one. -/
noncomputable def realMk (st : WState I) : I × ℕ → ProbComp (Unit × WState I)
  | (i, 0) => (fun u : Vector UInt32 8 =>
      ((), ((st.1.1, st.1.2.cacheQuery (i, 0) u), st.2))) <$> ($ᵗ Vector UInt32 8 : ProbComp _)
  | (i, k + 1) =>
    match st.1.2 (i, k) with
    | some r => (fun z => ((), ((z.2, st.1.2.cacheQuery (i, k + 1) z.1), st.2))) <$>
        peekS (pt i k r) st.1.1
    | none => pure ((), st)

/-- The public evaluation of the compression at a step, in both handlers. -/
noncomputable def pubW (q : (I × ℕ) × Vector UInt32 8) (st : WState I) :
    ProbComp (Vector UInt32 8 × WState I) :=
  if okPub n (madeC st.1.2) q.1 = true then
    (fun z => (z.1, ((z.2, st.1.2), Function.update st.2 q.1 true))) <$>
      peekS (pt q.1.1 q.1.2 q.2) st.1.1
  else pure (junkS, st)

/-- **The real handler**: the cells of a walk are answers of the one lazily sampled compression
function. -/
noncomputable def realW : QueryImpl (owSpec I) (StateT (WState I) ProbComp) :=
  ⟨fun t => match t with
    | .inl t => StateT.mk fun st =>
        (fun z => (z.1, ((z.2, st.1.2), st.2))) <$> (ownedRomImpl Bool compSpec t).run st.1.1
    | .inr (.inl a) => StateT.mk fun st =>
        if okMk n (madeC st.1.2) st.2 a = true then realMk pt st a else pure ((), st)
    | .inr (.inr (.inl a)) => StateT.mk fun st =>
        if madeC st.1.2 a = true ∧ madeC st.1.2 (nx a) = false then
          pure ((st.1.2 a).getD junkS, (st.1, Function.update st.2 a true))
        else pure (junkS, st)
    | .inr (.inr (.inr q)) => StateT.mk fun st => pubW pt n q st⟩

/-- **The ideal handler**: every cell is a fresh uniform value. -/
noncomputable def idealW : QueryImpl (owSpec I) (StateT (WState I) ProbComp) :=
  ⟨fun t => match t with
    | .inl t => StateT.mk fun st =>
        (fun z => (z.1, ((z.2, st.1.2), st.2))) <$> (ownedRomImpl Bool compSpec t).run st.1.1
    | .inr (.inl a) => StateT.mk fun st =>
        if okMk n (madeC st.1.2) st.2 a = true then
          (fun z => ((), ((st.1.1, z.2), st.2))) <$> ((cellSpec I).randomOracle a).run st.1.2
        else pure ((), st)
    | .inr (.inr (.inl a)) => StateT.mk fun st =>
        if madeC st.1.2 a = true ∧ madeC st.1.2 (nx a) = false then
          (fun z => (z.1, ((st.1.1, z.2), Function.update st.2 a true))) <$>
            ((cellSpec I).randomOracle a).run st.1.2
        else pure (junkS, st)
    | .inr (.inr (.inr q)) => StateT.mk fun st => pubW pt n q st⟩

open Classical in
/-- The cell whose point is `y`, if there is one. -/
noncomputable def walkIdx (d : (cellSpec I).QueryCache) (y : Input UInt32) : Option (I × ℕ) :=
  if h : ∃ a r, a.2 < n ∧ d a = some r ∧ pt a.1 a.2 r = y then some (Classical.choose h)
  else none

/-- The table of the real handler for a state of the ideal one: the next cell of a cell at the
point of the cell, over the table of the compression function. -/
noncomputable def mergeCacheW (c : compSpec.QueryCache) (d : (cellSpec I).QueryCache) :
    compSpec.QueryCache := QueryCache.ofFn fun x =>
  match x with
  | .blake2s y =>
    match walkIdx pt n d y with
    | some a => (d (nx a)).orElse fun _ => c (.blake2s y)
    | none => c (.blake2s y)
  | .blake2b y => c (.blake2b y)

/-- The state of the real handler for a state of the ideal one. -/
noncomputable def mergeW (st : WState I) : WState I :=
  ((⟨mergeCacheW pt n st.1.1.cache st.1.2, st.1.1.log⟩, st.1.2), st.2)

/-- **The bad event**: the table of the compression function holds the point of a hidden step,
a cell whose next cell was made. -/
def BadW (st : WState I) : Prop :=
  ∃ a r, a.2 < n ∧ st.1.2 a = some r ∧ st.1.2 (nx a) ≠ none ∧
    st.1.1.cache (.blake2s (pt a.1 a.2 r)) ≠ none

omit [DecidableEq I] in
/-- The cells of a walk are made in order. -/
def InvW (st : WState I) : Prop := ∀ a, st.1.2 a = none → st.1.2 (nx a) = none

omit [DecidableEq I] in
/-- The points of different steps below the bound are different. -/
def PtInj : Prop :=
  ∀ (a a' : I × ℕ) (r r' : Vector UInt32 8), a.2 < n → a'.2 < n →
    pt a.1 a.2 r = pt a'.1 a'.2 r' → a = a'

variable {pt n}

/-! ## The merged table -/

omit [DecidableEq I] in
theorem walkIdx_pt (hinj : PtInj pt n) {d : (cellSpec I).QueryCache} {a : I × ℕ}
    {r : Vector UInt32 8} (hlt : a.2 < n) (h : d a = some r) :
    walkIdx pt n d (pt a.1 a.2 r) = some a := by
  unfold walkIdx
  split_ifs with hex
  · obtain ⟨r', hlt', -, h'⟩ := Classical.choose_spec hex
    exact congrArg some (hinj _ _ _ _ hlt' hlt h')
  · exact absurd ⟨a, r, hlt, h, rfl⟩ hex

omit [DecidableEq I] in
theorem walkIdx_eq_none {d : (cellSpec I).QueryCache} {y : Input UInt32}
    (h : ∀ a r, a.2 < n → d a = some r → pt a.1 a.2 r ≠ y) : walkIdx pt n d y = none := by
  unfold walkIdx
  split_ifs with hex
  · obtain ⟨r', h0, h1, h2⟩ := Classical.choose_spec hex
    exact absurd h2 (h _ _ h0 h1)
  · rfl

omit [DecidableEq I] in
/-- The merged table at the point of a cell. -/
theorem mergeCacheW_pt (hinj : PtInj pt n) (c : compSpec.QueryCache)
    {d : (cellSpec I).QueryCache} {a : I × ℕ} {r : Vector UInt32 8} (hlt : a.2 < n)
    (h : d a = some r) :
    mergeCacheW pt n c d (.blake2s (pt a.1 a.2 r)) =
      (d (nx a)).orElse fun _ => c (.blake2s (pt a.1 a.2 r)) := by
  change (match walkIdx pt n d (pt a.1 a.2 r) with
    | some a' => (d (nx a')).orElse fun _ => c (.blake2s (pt a.1 a.2 r))
    | none => c (.blake2s (pt a.1 a.2 r)) : Option (Vector UInt32 8)) = _
  rw [walkIdx_pt hinj hlt h]

omit [DecidableEq I] in
/-- The merged table at a point that is not the point of a cell. -/
theorem mergeCacheW_not_pt (c : compSpec.QueryCache) {d : (cellSpec I).QueryCache}
    {x : Security.Compression.Query}
    (h : ∀ a r, a.2 < n → d a = some r → x ≠ .blake2s (pt a.1 a.2 r)) :
    mergeCacheW pt n c d x = c x := by
  cases x with
  | blake2s y =>
    change (match walkIdx pt n d y with
      | some a' => (d (nx a')).orElse fun _ => c (.blake2s y)
      | none => c (.blake2s y) : Option (Vector UInt32 8)) = _
    rw [walkIdx_eq_none fun a r hlt ha e => h a r hlt ha (by rw [e])]
  | blake2b y => rfl

omit [DecidableEq I] in
/-- The merged table at a point that is not the point of a hidden step. -/
theorem mergeCacheW_of_not (hinj : PtInj pt n) (c : compSpec.QueryCache)
    {d : (cellSpec I).QueryCache} {x : Security.Compression.Query}
    (h : ∀ a r, a.2 < n → d a = some r → d (nx a) ≠ none → x ≠ .blake2s (pt a.1 a.2 r)) :
    mergeCacheW pt n c d x = c x := by
  by_cases hex : ∃ a r, a.2 < n ∧ d a = some r ∧ x = .blake2s (pt a.1 a.2 r)
  · obtain ⟨a, r, hlt, ha, rfl⟩ := hex
    rw [mergeCacheW_pt hinj c hlt ha]
    cases hn : d (nx a) with
    | none => rfl
    | some v => exact absurd rfl (h a r hlt ha (by rw [hn]; simp))
  · exact mergeCacheW_not_pt c fun a r hlt ha e => hex ⟨a, r, hlt, ha, e⟩

omit [DecidableEq I] in
/-- A fresh answer of the compression function, outside the points of the hidden steps. -/
theorem mergeCacheW_cacheQuery (hinj : PtInj pt n) (c : compSpec.QueryCache)
    {d : (cellSpec I).QueryCache} {x : Security.Compression.Query}
    (h : ∀ a r, a.2 < n → d a = some r → d (nx a) ≠ none → x ≠ .blake2s (pt a.1 a.2 r))
    (u : x.Out) :
    mergeCacheW pt n (c.cacheQuery x u) d = (mergeCacheW pt n c d).cacheQuery x u := by
  ext y : 1
  by_cases hy : y = x
  · subst hy
    rw [mergeCacheW_of_not hinj _ h, QueryCache.cacheQuery_self, QueryCache.cacheQuery_self]
  · rw [QueryCache.cacheQuery_of_ne _ _ hy]
    cases y with
    | blake2s y =>
      change (match walkIdx pt n d y with
        | some a' => (d (nx a')).orElse fun _ => (c.cacheQuery x u) (.blake2s y)
        | none => (c.cacheQuery x u) (.blake2s y) : Option (Vector UInt32 8)) =
        (match walkIdx pt n d y with
        | some a' => (d (nx a')).orElse fun _ => c (.blake2s y)
        | none => c (.blake2s y) : Option (Vector UInt32 8))
      rw [QueryCache.cacheQuery_of_ne _ _ hy]
    | blake2b y => exact QueryCache.cacheQuery_of_ne _ _ hy

omit [DecidableEq I] in
/-- A fresh answer of a BLAKE2s compression, outside the points of the hidden steps. -/
theorem mergeCacheW_cacheQuery_blake2s (hinj : PtInj pt n) (c : compSpec.QueryCache)
    {d : (cellSpec I).QueryCache} {y : Input UInt32}
    (h : ∀ a r, a.2 < n → d a = some r → d (nx a) ≠ none →
      Security.Compression.Query.blake2s y ≠ .blake2s (pt a.1 a.2 r)) (u : Vector UInt32 8) :
    mergeCacheW pt n (c.cacheQuery (.blake2s y) u) d =
      (mergeCacheW pt n c d).cacheQuery (.blake2s y) u :=
  mergeCacheW_cacheQuery hinj c h u

/-- **A new cell, at the point of the cell before it.** The merged table after a cell is made
has the new cell at the point of the cell before it. -/
theorem mergeCacheW_cell_pos (hinj : PtInj pt n) (c : compSpec.QueryCache)
    {d : (cellSpec I).QueryCache} {a : I × ℕ} {r : Vector UInt32 8} (hlt : a.2 < n)
    (ha : d a = some r) (u : Vector UInt32 8) :
    mergeCacheW pt n c (d.cacheQuery (nx a) u) (.blake2s (pt a.1 a.2 r)) = some u := by
  have ha' : (d.cacheQuery (nx a) u) a = some r :=
    (QueryCache.cacheQuery_of_ne _ _ (nx_ne a).symm).trans ha
  refine (mergeCacheW_pt hinj c hlt ha').trans ?_
  have e : (d.cacheQuery (nx a) u) (nx a) = some u := QueryCache.cacheQuery_self _ _ _
  rw [e]
  rfl

/-- **A new cell, elsewhere.** The merged table after a cell `b` is made, whose next cell was
not, is the merged table before, outside the point of the cell before `b`. -/
theorem mergeCacheW_cell_neg (hinj : PtInj pt n) (c : compSpec.QueryCache)
    {d : (cellSpec I).QueryCache} {b : I × ℕ} (hb : d b = none) (hn : d (nx b) = none)
    (u : Vector UInt32 8) {y : Input UInt32}
    (hy : ¬ ∃ a r, a.2 < n ∧ d a = some r ∧ nx a = b ∧ pt a.1 a.2 r = y) :
    mergeCacheW pt n c (d.cacheQuery b u) (.blake2s y) = mergeCacheW pt n c d (.blake2s y) := by
  have hd' : ∀ a, a ≠ b → (d.cacheQuery b u) a = d a := fun a ha =>
    QueryCache.cacheQuery_of_ne _ _ ha
  by_cases hex : ∃ a r, a.2 < n ∧ (d.cacheQuery b u) a = some r ∧ pt a.1 a.2 r = y
  · obtain ⟨a, r, hlt, ha, rfl⟩ := hex
    refine (mergeCacheW_pt hinj c hlt ha).trans ?_
    by_cases hab : a = b
    · subst hab
      have e : (d.cacheQuery a u) (nx a) = none := (hd' _ (nx_ne a)).trans hn
      rw [e]
      refine Eq.symm (mergeCacheW_not_pt c fun a' r' hlt' ha' e => ?_)
      have := hinj _ _ _ _ hlt hlt' (Security.Compression.Query.blake2s.inj e)
      subst this
      rw [hb] at ha'
      cases ha'
    · have ha0 : d a = some r := (hd' a hab).symm.trans ha
      have hnb : nx a ≠ b := fun e => hy ⟨a, r, hlt, ha0, e, rfl⟩
      have e : (d.cacheQuery b u) (nx a) = d (nx a) := hd' _ hnb
      rw [e]
      exact (mergeCacheW_pt hinj c hlt ha0).symm
  · rw [mergeCacheW_not_pt c fun a r hlt ha e =>
        hex ⟨a, r, hlt, ha, (Security.Compression.Query.blake2s.inj e).symm⟩,
      mergeCacheW_not_pt c fun a r hlt ha e => hex ⟨a, r, hlt, by
        rw [hd' a fun e' => by rw [e', hb] at ha; cases ha]
        exact ha, (Security.Compression.Query.blake2s.inj e).symm⟩]

/-- The merged table after the first cell of a walk is made. -/
theorem mergeCacheW_start (hinj : PtInj pt n) (c : compSpec.QueryCache)
    {d : (cellSpec I).QueryCache} {i : I} (hb : d (i, 0) = none) (hn : d (i, 1) = none)
    (u : Vector UInt32 8) :
    mergeCacheW pt n c (d.cacheQuery (i, 0) u) = mergeCacheW pt n c d := by
  ext x : 1
  cases x with
  | blake2s y =>
    refine mergeCacheW_cell_neg hinj c hb hn u ?_
    rintro ⟨a, r, -, -, h2, -⟩
    have := congrArg Prod.snd h2
    simp [nx] at this
  | blake2b y => rfl

/-- The merged table after a later cell of a walk is made. -/
theorem mergeCacheW_step (hinj : PtInj pt n) (c : compSpec.QueryCache)
    {d : (cellSpec I).QueryCache} {a : I × ℕ} {r : Vector UInt32 8} (hlt : a.2 < n)
    (ha : d a = some r) (hb : d (nx a) = none) (hn : d (nx (nx a)) = none)
    (u : Vector UInt32 8) :
    mergeCacheW pt n c (d.cacheQuery (nx a) u) =
      (mergeCacheW pt n c d).cacheQuery (.blake2s (pt a.1 a.2 r)) u := by
  ext x : 1
  cases x with
  | blake2s y =>
    by_cases hy : y = pt a.1 a.2 r
    · subst hy
      exact (mergeCacheW_cell_pos hinj c hlt ha u).trans
        (QueryCache.cacheQuery_self (spec := compSpec) (mergeCacheW pt n c d)
          (.blake2s (pt a.1 a.2 r)) u).symm
    · refine Eq.trans ?_ (QueryCache.cacheQuery_of_ne (spec := compSpec) _
        (t := .blake2s (pt a.1 a.2 r)) u fun e =>
          hy (Security.Compression.Query.blake2s.inj e)).symm
      refine mergeCacheW_cell_neg hinj c hb hn u ?_
      rintro ⟨a', r', -, h1, h2, h3⟩
      have := nx_inj h2
      subst this
      rw [ha] at h1
      cases h1
      exact hy h3.symm
  | blake2b y =>
    refine Eq.trans ?_ (QueryCache.cacheQuery_of_ne (spec := compSpec) _
      (t := .blake2s (pt a.1 a.2 r)) u (by simp)).symm
    rfl

omit [DecidableEq I] in
theorem mergeCacheW_empty (c : compSpec.QueryCache) :
    mergeCacheW pt n c (∅ : (cellSpec I).QueryCache) = c := by
  ext x : 1
  exact mergeCacheW_not_pt c fun a r _ ha => by cases ha

/-! ## The steps of the two handlers -/

theorem realW_run_inl (t : oSpec.Domain) (st : WState I) :
    (realW pt n (.inl t)).run st =
      (fun z => (z.1, ((z.2, st.1.2), st.2))) <$> (ownedRomImpl Bool compSpec t).run st.1.1 :=
  rfl

theorem realW_run_mk (a : I × ℕ) (st : WState I) :
    (realW pt n (.inr (.inl a))).run st =
      if okMk n (madeC st.1.2) st.2 a = true then realMk pt st a else pure ((), st) := rfl

theorem realW_run_get (a : I × ℕ) (st : WState I) :
    (realW pt n (.inr (.inr (.inl a)))).run st =
      if madeC st.1.2 a = true ∧ madeC st.1.2 (nx a) = false then
        pure ((st.1.2 a).getD junkS, (st.1, Function.update st.2 a true))
      else pure (junkS, st) := rfl

theorem realW_run_pub (q : (I × ℕ) × Vector UInt32 8) (st : WState I) :
    (realW pt n (.inr (.inr (.inr q)))).run st = pubW pt n q st := rfl

theorem idealW_run_inl (t : oSpec.Domain) (st : WState I) :
    (idealW pt n (.inl t)).run st =
      (fun z => (z.1, ((z.2, st.1.2), st.2))) <$> (ownedRomImpl Bool compSpec t).run st.1.1 :=
  rfl

theorem idealW_run_mk (a : I × ℕ) (st : WState I) :
    (idealW pt n (.inr (.inl a))).run st =
      if okMk n (madeC st.1.2) st.2 a = true then
        (fun z => ((), ((st.1.1, z.2), st.2))) <$> ((cellSpec I).randomOracle a).run st.1.2
      else pure ((), st) := rfl

theorem idealW_run_get (a : I × ℕ) (st : WState I) :
    (idealW pt n (.inr (.inr (.inl a)))).run st =
      if madeC st.1.2 a = true ∧ madeC st.1.2 (nx a) = false then
        (fun z => (z.1, ((st.1.1, z.2), Function.update st.2 a true))) <$>
          ((cellSpec I).randomOracle a).run st.1.2
      else pure (junkS, st) := rfl

theorem idealW_run_pub (q : (I × ℕ) × Vector UInt32 8) (st : WState I) :
    (idealW pt n (.inr (.inr (.inr q)))).run st = pubW pt n q st := rfl

/-- A query of the lazily sampled cells: the table has the cell, or it gets it. -/
theorem cellOracle_support {a : I × ℕ} {d : (cellSpec I).QueryCache}
    {y : Vector UInt32 8 × (cellSpec I).QueryCache}
    (hy : y ∈ support (((cellSpec I).randomOracle a).run d)) :
    (y = (y.1, d) ∧ d a = some y.1) ∨ (d a = none ∧ y = (y.1, d.cacheQuery a y.1)) := by
  cases hd : d a with
  | some v =>
    rw [OracleSpec.randomOracle, QueryImpl.withCaching_run_some _ hd, support_pure,
      Set.mem_singleton_iff] at hy
    subst hy
    exact .inl ⟨rfl, rfl⟩
  | none =>
    rw [OracleSpec.randomOracle, QueryImpl.withCaching_run_none _ hd, support_map] at hy
    obtain ⟨u, -, rfl⟩ := hy
    exact .inr ⟨rfl, rfl⟩

/-! ## Domination -/

/-- **The ideal handler dominates the real one until a compression query at the point of a
hidden step.** The points of different steps are different. -/
theorem dominatedW (hinj : PtInj pt n) :
    QueryImpl.DominatedUntilBad (idealW pt n) (realW pt n) (mergeW pt n) InvW (BadW pt n) := by
  refine QueryImpl.DominatedUntilBad.of_evalDistEq_or_bad fun t st hinv hb => ?_
  have hnb : ∀ a r, a.2 < n → st.1.2 a = some r → st.1.2 (nx a) ≠ none →
      st.1.1.cache (.blake2s (pt a.1 a.2 r)) = none := fun a r hlt ha hn => by
    by_contra h
    exact hb ⟨a, r, hlt, ha, hn, h⟩
  rcases t with (n | ⟨o, x⟩) | a | a | q
  · left
    rw [idealW_run_inl, ownedRomImpl_run_inl, realW_run_inl, ownedRomImpl_run_inl]
    simp only [Functor.map_map, mergeW]
    exact EvalDistEq.rfl
  · rw [idealW_run_inl, realW_run_inl]
    simp only [mergeW]
    cases hx : st.1.1.cache x with
    | some u =>
      left
      have hm : (⟨mergeCacheW pt n st.1.1.cache st.1.2, st.1.1.log⟩ : OCache).cache x = some u := by
        refine (mergeCacheW_of_not hinj _ fun a r hlt ha hn e => ?_).trans hx
        subst e
        exact absurd ((hnb a r hlt ha hn).symm.trans hx) (by simp)
      rw [ownedRomImpl_run_of_some o hx, ownedRomImpl_run_of_some o hm]
      simp only [map_pure]
      exact EvalDistEq.rfl
    | none =>
      by_cases hh : ∃ a r, a.2 < n ∧ st.1.2 a = some r ∧ st.1.2 (nx a) ≠ none ∧
          x = .blake2s (pt a.1 a.2 r)
      · right
        intro z hz
        obtain ⟨a, r, hlt, ha, hn, rfl⟩ := hh
        rw [ownedRomImpl_run_of_none o hx, Functor.map_map, support_map] at hz
        obtain ⟨u, -, rfl⟩ := hz
        exact ⟨a, r, hlt, ha, hn, by simp [OwnedCache.record]⟩
      · left
        have hn' : ∀ a r, a.2 < n → st.1.2 a = some r → st.1.2 (nx a) ≠ none →
            x ≠ .blake2s (pt a.1 a.2 r) := fun a r hlt ha hn e => hh ⟨a, r, hlt, ha, hn, e⟩
        have hm : (⟨mergeCacheW pt n st.1.1.cache st.1.2, st.1.1.log⟩ : OCache).cache x = none :=
          (mergeCacheW_of_not hinj _ hn').trans hx
        rw [ownedRomImpl_run_of_none o hx, ownedRomImpl_run_of_none o hm]
        simp only [Functor.map_map, OwnedCache.record, mergeCacheW_cacheQuery hinj _ hn']
        exact EvalDistEq.rfl
  · rw [idealW_run_mk, realW_run_mk]
    simp only [mergeW]
    by_cases hok : okMk n (madeC st.1.2) st.2 a = true
    · simp only [hok, ↓reduceIte]
      have hda : st.1.2 a = none := madeC_eq_false.mp (okMk_not_made hok)
      rw [OracleSpec.randomOracle, QueryImpl.withCaching_run_none _ hda]
      obtain ⟨i, _ | k⟩ := a
      · left
        simp only [realMk, Functor.map_map, mergeCacheW_start hinj _ hda (hinv _ hda)]
        exact EvalDistEq.rfl
      · obtain ⟨hmade, -, hlt⟩ := okMk_succ hok
        obtain ⟨r, hr⟩ := Option.ne_none_iff_exists'.mp (madeC_eq_true.mp hmade)
        cases hc : st.1.1.cache (.blake2s (pt i k r)) with
        | some v =>
          right
          intro z hz
          simp only [Functor.map_map, support_map, Set.mem_image] at hz
          obtain ⟨u, -, rfl⟩ := hz
          refine ⟨(i, k), r, hlt, ?_, ?_, ?_⟩
          · exact (QueryCache.cacheQuery_of_ne _ _ (nx_ne (i, k)).symm).trans hr
          · change (st.1.2.cacheQuery (i, k + 1) u) (i, k + 1) ≠ none
            rw [QueryCache.cacheQuery_self]
            exact Option.some_ne_none _
          · change st.1.1.cache (.blake2s (pt i k r)) ≠ none
            rw [hc]
            exact Option.some_ne_none _
        | none =>
          left
          have hm : (⟨mergeCacheW pt n st.1.1.cache st.1.2, st.1.1.log⟩ : OCache).cache
              (.blake2s (pt i k r)) = none := by
            refine (mergeCacheW_pt hinj _ (a := (i, k)) hlt hr).trans ?_
            have e : st.1.2 (nx (i, k)) = none := hda
            rw [e]
            exact hc
          have hstep := fun u => mergeCacheW_step hinj st.1.1.cache (a := (i, k)) hlt hr hda
            (hinv _ hda) u
          simp only [realMk, hr, peekS_of_none hm, Functor.map_map]
          simp only [nx] at hstep
          simp only [hstep]
          exact EvalDistEq.rfl
    · left
      simp only [hok]
      exact EvalDistEq.rfl
  · rw [idealW_run_get, realW_run_get]
    simp only [mergeW]
    left
    by_cases hg : madeC st.1.2 a = true ∧ madeC st.1.2 (nx a) = false
    · obtain ⟨r, hr⟩ := Option.ne_none_iff_exists'.mp (madeC_eq_true.mp hg.1)
      simp only [hg.1, hg.2, and_self, ↓reduceIte]
      rw [OracleSpec.randomOracle, QueryImpl.withCaching_run_some _ hr]
      simp only [map_pure, hr, Option.getD_some]
      exact EvalDistEq.rfl
    · simp only [hg, ↓reduceIte, map_pure]
      exact EvalDistEq.rfl
  · rw [idealW_run_pub, realW_run_pub]
    left
    unfold pubW
    simp only [mergeW]
    by_cases hg : okPub n (madeC st.1.2) q.1 = true
    · have hn : st.1.2 (nx q.1) = none := madeC_eq_false.mp (okPub_eq_true.mp hg).1
      have hnot : ∀ a r, a.2 < n → st.1.2 a = some r → st.1.2 (nx a) ≠ none →
          Security.Compression.Query.blake2s (pt q.1.1 q.1.2 q.2) ≠
            .blake2s (pt a.1 a.2 r) := fun a r hlt _ hna e => by
        have := hinj _ _ _ _ (okPub_eq_true.mp hg).2 hlt
          (Security.Compression.Query.blake2s.inj e)
        subst this
        exact hna hn
      have hmc : (⟨mergeCacheW pt n st.1.1.cache st.1.2, st.1.1.log⟩ : OCache).cache
          (.blake2s (pt q.1.1 q.1.2 q.2)) = st.1.1.cache (.blake2s (pt q.1.1 q.1.2 q.2)) :=
        mergeCacheW_of_not hinj _ hnot
      simp only [hg, ↓reduceIte]
      cases hc : st.1.1.cache (.blake2s (pt q.1.1 q.1.2 q.2)) with
      | some v =>
        rw [peekS_of_some hc, peekS_of_some (hmc.trans hc)]
        simp only [map_pure]
        exact EvalDistEq.rfl
      | none =>
        rw [peekS_of_none hc, peekS_of_none (hmc.trans hc)]
        simp only [Functor.map_map, mergeCacheW_cacheQuery_blake2s hinj _ hnot]
        exact EvalDistEq.rfl
    · simp only [hg]
      exact EvalDistEq.rfl

/-! ## The invariants of the ideal run -/

/-- A step of the ideal handler keeps the points of the table and the cells, and the order in
which the cells of a walk are made. -/
theorem idealW_step (t : (owSpec I).Domain) (st : WState I)
    {z : (owSpec I).Range t × WState I} (hz : z ∈ support ((idealW pt n t).run st)) :
    (∀ x, st.1.1.cache x ≠ none → z.2.1.1.cache x ≠ none) ∧
    (∀ a r, st.1.2 a = some r → z.2.1.2 a = some r) ∧ (InvW st → InvW z.2) := by
  rcases t with t | a | a | q
  · rw [idealW_run_inl, support_map] at hz
    obtain ⟨y, hy, rfl⟩ := hz
    refine ⟨fun x hx => ?_, fun _ _ h => h, fun h => h⟩
    change y.2.cache x ≠ none
    rcases step_cases t st.1.1 hy with h | ⟨o, x', u, -, -, h⟩ <;> rw [h]
    · exact hx
    · exact cacheQueryC_ne_none u hx
  · rw [idealW_run_mk] at hz
    by_cases hok : okMk n (madeC st.1.2) st.2 a = true
    · simp only [hok, ↓reduceIte, support_map] at hz
      obtain ⟨y, hy, rfl⟩ := hz
      have hda : st.1.2 a = none := madeC_eq_false.mp (okMk_not_made hok)
      rcases cellOracle_support hy with ⟨-, h⟩ | ⟨-, e⟩
      · rw [hda] at h
        cases h
      · have e2 : y.2 = st.1.2.cacheQuery a y.1 := congrArg Prod.snd e
        refine ⟨fun _ h => h, fun b r hb => ?_, fun hinv b hb => ?_⟩
        · change y.2 b = some r
          rw [e2]
          exact (QueryCache.cacheQuery_of_ne _ _ fun e' => by
            rw [e', hda] at hb
            cases hb).trans hb
        · change y.2 b = none at hb
          change y.2 (nx b) = none
          rw [e2] at hb ⊢
          have hba : b ≠ a := fun e' => by
            rw [e', QueryCache.cacheQuery_self] at hb
            cases hb
          have hb0 : st.1.2 b = none := (QueryCache.cacheQuery_of_ne _ _ hba).symm.trans hb
          have hna : nx b ≠ a := fun e' => by
            subst e'
            exact madeC_eq_true.mp (okMk_succ hok).1 hb0
          exact (QueryCache.cacheQuery_of_ne _ _ hna).trans (hinv b hb0)
    · simp only [hok, Bool.false_eq_true, ↓reduceIte, support_pure,
        Set.mem_singleton_iff] at hz
      subst hz
      exact ⟨fun _ h => h, fun _ _ h => h, fun h => h⟩
  · rw [idealW_run_get] at hz
    by_cases hg : madeC st.1.2 a = true ∧ madeC st.1.2 (nx a) = false
    · simp only [hg.1, hg.2, and_self, ↓reduceIte, support_map] at hz
      obtain ⟨y, hy, rfl⟩ := hz
      rcases cellOracle_support hy with ⟨e, -⟩ | ⟨h, -⟩
      · have e2 : y.2 = st.1.2 := congrArg Prod.snd e
        refine ⟨fun _ h => h, fun b r hb => ?_, fun hinv b hb => ?_⟩
        · change y.2 b = some r
          rw [e2]
          exact hb
        · change y.2 b = none at hb
          change y.2 (nx b) = none
          rw [e2] at hb ⊢
          exact hinv b hb
      · exact absurd h (madeC_eq_true.mp hg.1)
    · simp only [hg, ↓reduceIte, support_pure, Set.mem_singleton_iff] at hz
      subst hz
      exact ⟨fun _ h => h, fun _ _ h => h, fun h => h⟩
  · rw [idealW_run_pub] at hz
    unfold pubW at hz
    by_cases hg : okPub n (madeC st.1.2) q.1 = true
    · simp only [hg, ↓reduceIte, support_map] at hz
      obtain ⟨y, hy, rfl⟩ := hz
      refine ⟨fun x hx => ?_, fun _ _ h => h, fun h => h⟩
      change y.2.cache x ≠ none
      rcases peekS_cases hy with h | ⟨-, u, h⟩ <;> rw [h]
      · exact hx
      · exact cacheQueryC_ne_none (x := .blake2s (pt q.1.1 q.1.2 q.2)) u hx
    · simp only [hg, Bool.false_eq_true, ↓reduceIte, support_pure,
        Set.mem_singleton_iff] at hz
      subst hz
      exact ⟨fun _ h => h, fun _ _ h => h, fun h => h⟩

/-- A step of the ideal handler leaves the log, or a compression query adds its point with its
owner. -/
theorem idealW_log_cases (t : (owSpec I).Domain) (st : WState I)
    {z : (owSpec I).Range t × WState I} (hz : z ∈ support ((idealW pt n t).run st)) :
    z.2.1.1.log = st.1.1.log ∨
      ∃ o x, t = .inl (.inr (o, x)) ∧ z.2.1.1.log = (o, x) :: st.1.1.log := by
  rcases t with t | a | a | q
  · rw [idealW_run_inl, support_map] at hz
    obtain ⟨y, hy, rfl⟩ := hz
    rcases step_cases t st.1.1 hy with h | ⟨o, x, u, rfl, -, h⟩
    · exact .inl (by simp only [h])
    · exact .inr ⟨o, x, rfl, by simp only [h]; rfl⟩
  · left
    rw [idealW_run_mk] at hz
    split_ifs at hz
    · rw [support_map] at hz
      obtain ⟨y, -, rfl⟩ := hz
      rfl
    · rw [support_pure, Set.mem_singleton_iff] at hz
      rw [hz]
  · left
    rw [idealW_run_get] at hz
    split_ifs at hz
    · rw [support_map] at hz
      obtain ⟨y, -, rfl⟩ := hz
      rfl
    · rw [support_pure, Set.mem_singleton_iff] at hz
      rw [hz]
  · left
    rw [idealW_run_pub] at hz
    unfold pubW at hz
    split_ifs at hz
    · rw [support_map] at hz
      obtain ⟨y, hy, rfl⟩ := hz
      rcases peekS_cases hy with h | ⟨-, u, h⟩ <;> simp only [h]
    · rw [support_pure, Set.mem_singleton_iff] at hz
      rw [hz]

omit [DecidableEq I] in
/-- A compression with the honest owner is outside the class. -/
def SafeOW (cls : Security.Compression.Query → Bool) : (owSpec I).Domain → Prop :=
  fun t => ∀ x, t = .inl (.inr (true, x)) → cls x = false

/-- In the ideal run of a program whose compressions with the honest owner are outside the
class, the logged points of the class are compression queries of the program. -/
theorem logOutside_idealW {cls : Security.Compression.Query → Bool} {α : Type}
    {oa : OracleComp (owSpec I) α} (h : AllQueriesSatisfy oa (SafeOW cls)) {st : WState I}
    (hs : LogOutside cls st.1.1) {z : α × WState I}
    (hz : z ∈ support ((simulateQ (idealW pt n) oa).run st)) : LogOutside cls z.2.1.1 := by
  induction oa using OracleComp.inductionOn generalizing st with
  | pure a =>
    rw [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    rwa [hz]
  | query_bind t k ih =>
    rw [allQueriesSatisfy_query_bind_iff] at h
    rw [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at hz
    obtain ⟨y, hy, hz⟩ := hz
    refine ih y.1 (h.2 y.1) ?_ hz
    rcases idealW_log_cases t st hy with e | ⟨o, x, rfl, e⟩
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

theorem preservesInv_invW : QueryImpl.PreservesInv (idealW pt n) InvW :=
  fun t st hinv _ hz => (idealW_step t st hz).2.2 hinv

theorem preservesInv_badW : QueryImpl.PreservesInv (idealW pt n) (BadW pt n) := by
  rintro t st ⟨a, r, hlt, ha, hn, hc⟩ z hz
  obtain ⟨h1, h2, -⟩ := idealW_step t st hz
  obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.mp hn
  exact ⟨a, r, hlt, h2 a r ha, by rw [h2 _ v hv]; exact Option.some_ne_none _, h1 _ hc⟩

/-- The initial state of the two handlers, from a state of the compression function. -/
abbrev initW (s : OCache) : WState I := ((s, ∅), fun _ => false)

omit [DecidableEq I] in
theorem mergeW_init (s : OCache) : mergeW pt n (initW s) = initW s := by
  simp only [mergeW, mergeCacheW_empty]

omit [DecidableEq I] in
theorem invW_init (s : OCache) : InvW (initW (I := I) s) := fun _ _ => rfl

/-- **Real against ideal.** An event of the real run is at most the event of the ideal run on
the merged state, or `BadW`. -/
theorem prEvent_realW_le_or (hinj : PtInj pt n) {α : Type} (oa : OracleComp (owSpec I) α)
    (s : OCache) (P : α × WState I → Prop) :
    Pr{let z ← (simulateQ (realW pt n) oa).run (initW s)}[P z] ≤
      Pr{let z ← (simulateQ (idealW pt n) oa).run (initW s)}[
        P (z.1, mergeW pt n z.2) ∨ BadW pt n z.2] := by
  have h := (dominatedW hinj).prEvent_simulateQ_run_le_map_or_bad
    (preservesInv_invW (pt := pt) (n := n)) preservesInv_badW oa (initW s) (invW_init s) P
  rwa [mergeW_init] at h

/-- **Ideal against real**, the reverse direction. -/
theorem prEvent_idealW_and_le (hinj : PtInj pt n) {α : Type} (oa : OracleComp (owSpec I) α)
    (s : OCache) (P : α × WState I → Prop) :
    Pr{let z ← (simulateQ (idealW pt n) oa).run (initW s)}[
        P (z.1, mergeW pt n z.2) ∧ ¬ BadW pt n z.2] ≤
      Pr{let z ← (simulateQ (realW pt n) oa).run (initW s)}[P z] := by
  have h := (dominatedW hinj).prEvent_simulateQ_run_map_and_not_bad_le
    (preservesInv_invW (pt := pt) (n := n)) preservesInv_badW oa (initW s) (invW_init s) P
  rwa [mergeW_init] at h

/-! ## The cells sampled when they are revealed, and after the run -/

/-- The state of the deferred handler: the state of the ideal one, and the cells that were made
and are not sampled yet. -/
abbrev DWState (I : Type) := WState I × List (I × ℕ)

/-- Whether a cell was made in the deferred run: it is in the table or it is listed. -/
def madeD (d : (cellSpec I).QueryCache) (pend : List (I × ℕ)) (a : I × ℕ) : Bool :=
  (d a).isSome || decide (a ∈ pend)

variable (pt n) in
/-- **The deferred handler**: the ideal handler, with a cell only listed when it is made, and
sampled when it is revealed. -/
noncomputable def deferW : QueryImpl (owSpec I) (StateT (DWState I) ProbComp) :=
  ⟨fun t => match t with
    | .inl t => StateT.mk fun st =>
        (fun z => (z.1, (((z.2, st.1.1.2), st.1.2), st.2))) <$>
          (ownedRomImpl Bool compSpec t).run st.1.1.1
    | .inr (.inl a) => StateT.mk fun st =>
        if okMk n (madeD st.1.1.2 st.2) st.1.2 a = true then pure ((), (st.1, a :: st.2))
        else pure ((), st)
    | .inr (.inr (.inl a)) => StateT.mk fun st =>
        if madeD st.1.1.2 st.2 a = true ∧ madeD st.1.1.2 st.2 (nx a) = false then
          (fun z => (z.1, (((st.1.1.1, z.2), Function.update st.1.2 a true), st.2))) <$>
            ((cellSpec I).randomOracle a).run st.1.1.2
        else pure (junkS, st)
    | .inr (.inr (.inr q)) => StateT.mk fun st =>
        if okPub n (madeD st.1.1.2 st.2) q.1 = true then
          (fun z => (z.1, (((z.2, st.1.1.2), Function.update st.1.2 q.1 true), st.2))) <$>
            peekS (pt q.1.1 q.1.2 q.2) st.1.1.1
        else pure (junkS, st)⟩

/-- The lazily sampled cells, queried at the cells of a list. -/
noncomputable def fillRunW (l : List (I × ℕ)) (d : (cellSpec I).QueryCache) :
    ProbComp (Unit × (cellSpec I).QueryCache) :=
  (simulateQ (cellSpec I).randomOracle ((cellSpec I).queryAll l)).run d

/-- The sampling of the listed cells. -/
noncomputable def fillW (st : DWState I) : ProbComp (WState I) :=
  (fun z => ((st.1.1.1, z.2), st.1.2)) <$> fillRunW st.2 st.1.1.2

theorem deferW_run_inl (t : oSpec.Domain) (st : DWState I) :
    (deferW pt n (.inl t)).run st =
      (fun z => (z.1, (((z.2, st.1.1.2), st.1.2), st.2))) <$>
        (ownedRomImpl Bool compSpec t).run st.1.1.1 := rfl

theorem deferW_run_mk (a : I × ℕ) (st : DWState I) :
    (deferW pt n (.inr (.inl a))).run st =
      if okMk n (madeD st.1.1.2 st.2) st.1.2 a = true then pure ((), (st.1, a :: st.2))
      else pure ((), st) := rfl

theorem deferW_run_get (a : I × ℕ) (st : DWState I) :
    (deferW pt n (.inr (.inr (.inl a)))).run st =
      if madeD st.1.1.2 st.2 a = true ∧ madeD st.1.1.2 st.2 (nx a) = false then
        (fun z => (z.1, (((st.1.1.1, z.2), Function.update st.1.2 a true), st.2))) <$>
          ((cellSpec I).randomOracle a).run st.1.1.2
      else pure (junkS, st) := rfl

theorem deferW_run_pub (q : (I × ℕ) × Vector UInt32 8) (st : DWState I) :
    (deferW pt n (.inr (.inr (.inr q)))).run st =
      if okPub n (madeD st.1.1.2 st.2) q.1 = true then
        (fun z => (z.1, (((z.2, st.1.1.2), Function.update st.1.2 q.1 true), st.2))) <$>
          peekS (pt q.1.1 q.1.2 q.2) st.1.1.1
      else pure (junkS, st) := rfl

theorem fillRunW_nil (d : (cellSpec I).QueryCache) : fillRunW [] d = pure ((), d) := by
  simp [fillRunW]

theorem fillRunW_cons (t : I × ℕ) (l : List (I × ℕ)) (d : (cellSpec I).QueryCache) :
    fillRunW (t :: l) d =
      ((cellSpec I).randomOracle t).run d >>= fun y => fillRunW l y.2 := by
  simp only [fillRunW, OracleSpec.queryAll_cons, simulateQ_bind, simulateQ_spec_query,
    StateT.run_bind]

/-- The sampling of a list keeps the table, and adds the cells of the list and no other. -/
theorem fillRunW_support {l : List (I × ℕ)} {d : (cellSpec I).QueryCache}
    {z : Unit × (cellSpec I).QueryCache} (hz : z ∈ support (fillRunW l d)) :
    (∀ a v, d a = some v → z.2 a = some v) ∧
      (∀ a, z.2 a ≠ none → d a ≠ none ∨ a ∈ l) ∧ ∀ a ∈ l, z.2 a ≠ none := by
  induction l generalizing d with
  | nil =>
    rw [fillRunW_nil, support_pure, Set.mem_singleton_iff] at hz
    subst hz
    exact ⟨fun _ _ h => h, fun _ h => .inl h, fun _ h => absurd h List.not_mem_nil⟩
  | cons t l ih =>
    rw [fillRunW_cons, mem_support_bind_iff] at hz
    obtain ⟨y, hy, hz⟩ := hz
    obtain ⟨i1, i2, i3⟩ := ih hz
    have hy' : (∀ a v, d a = some v → y.2 a = some v) ∧
        (∀ a, y.2 a ≠ none → d a ≠ none ∨ a = t) ∧ y.2 t ≠ none := by
      rcases cellOracle_support hy with ⟨e, hd⟩ | ⟨hd, e⟩ <;> rw [e]
      · exact ⟨fun _ _ h => h, fun _ h => .inl h, by simp [hd]⟩
      · refine ⟨fun a v h => ?_, fun a h => ?_, by simp⟩
        · rw [QueryCache.cacheQuery_of_ne _ _ (fun e => by rw [e, hd] at h; cases h), h]
        · by_cases e : a = t
          · exact .inr e
          · rw [QueryCache.cacheQuery_of_ne _ _ e] at h
            exact .inl h
    refine ⟨fun a v h => i1 a v (hy'.1 a v h), fun a h => ?_, fun a hm => ?_⟩
    · rcases i2 a h with h' | h'
      · rcases hy'.2.1 a h' with h'' | rfl
        · exact .inl h''
        · exact .inr List.mem_cons_self
      · exact .inr (List.mem_cons_of_mem _ h')
    · rcases List.mem_cons.mp hm with rfl | hm
      · obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.mp hy'.2.2
        rw [i1 _ v hv]
        exact Option.some_ne_none _
      · exact i3 a hm

/-- After the sampling of the listed cells, a cell is in the table if it was there or was
listed. -/
theorem madeC_fill {d : (cellSpec I).QueryCache} {pend : List (I × ℕ)}
    {w : Unit × (cellSpec I).QueryCache} (hw : w ∈ support (fillRunW pend d)) (a : I × ℕ) :
    madeC w.2 a = madeD d pend a := by
  obtain ⟨h1, h2, h3⟩ := fillRunW_support hw
  rw [Bool.eq_iff_iff, madeC_eq_true]
  simp only [madeD, Bool.or_eq_true, decide_eq_true_eq, Option.isSome_iff_ne_none]
  constructor
  · exact h2 a
  · rintro (h | h)
    · obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.mp h
      rw [h1 _ v hv]
      exact Option.some_ne_none _
    · exact h3 _ h

/-- A query of the lazily sampled cells commutes with the sampling of a list. -/
theorem fillRunW_swap {γ : Type} [MeasurableSpace γ] (a : I × ℕ) (l : List (I × ℕ))
    (d : (cellSpec I).QueryCache)
    (g : Vector UInt32 8 → (cellSpec I).QueryCache → ProbComp γ) :
    𝒟[((cellSpec I).randomOracle a).run d >>= fun z =>
        fillRunW l z.2 >>= fun w => g z.1 w.2] =
      𝒟[fillRunW l d >>= fun w =>
        ((cellSpec I).randomOracle a).run w.2 >>= fun z => g z.1 z.2] :=
  randomOracle.evalDist_run_bind_simulateQ_run_swap a ((cellSpec I).queryAll l) d
    fun u _ c' => g u c'

/-- **The sampling of the listed cells intertwines the deferred handler with the ideal one.** -/
theorem intertwines_fillW : QueryImpl.Intertwines fillW (deferW pt n) (idealW pt n) := by
  intro t st γ _ f
  obtain ⟨⟨⟨c, d⟩, rev⟩, pend⟩ := st
  have key : ∀ w ∈ support (fillRunW pend d), ∀ a, madeC w.2 a = madeD d pend a :=
    fun w hw a => madeC_fill hw a
  rcases t with t | a | a | q
  · simp only [deferW_run_inl, idealW_run_inl, fillW, bind_map_left]
    exact OracleComp.evalDist_bind_bind_swap _ _ _
  · by_cases hok : okMk n (madeD d pend) rev a = true
    · have hL : (deferW pt n (.inr (.inl a))).run (((c, d), rev), pend) =
          pure ((), (((c, d), rev), a :: pend)) := by
        rw [deferW_run_mk]
        simp only [hok, ↓reduceIte]
      rw [hL]
      simp only [fillW, bind_map_left, pure_bind, fillRunW_cons, bind_assoc]
      refine (fillRunW_swap a pend d fun _ c' => f () ((c, c'), rev)).trans ?_
      refine evalDist_bind_congr_of_support _ _ _ fun w hw => ?_
      rw [idealW_run_mk]
      simp only [okMk_congr (key w hw), hok, ↓reduceIte, bind_map_left]
    · have hL : (deferW pt n (.inr (.inl a))).run (((c, d), rev), pend) =
          pure ((), (((c, d), rev), pend)) := by
        rw [deferW_run_mk]
        simp only [hok]
        rfl
      rw [hL]
      simp only [fillW, bind_map_left, pure_bind]
      refine evalDist_bind_congr_of_support _ _ _ fun w hw => ?_
      rw [idealW_run_mk]
      simp only [okMk_congr (key w hw), hok]
      rfl
  · by_cases hg : madeD d pend a = true ∧ madeD d pend (nx a) = false
    · have hL : (deferW pt n (.inr (.inr (.inl a)))).run (((c, d), rev), pend) =
          (fun z => (z.1, (((c, z.2), Function.update rev a true), pend))) <$>
            ((cellSpec I).randomOracle a).run d := by
        rw [deferW_run_get]
        simp only [hg.1, hg.2, and_self, ↓reduceIte]
      rw [hL]
      simp only [fillW, bind_map_left]
      refine (fillRunW_swap a pend d fun u c' => f u ((c, c'), Function.update rev a true)).trans ?_
      refine evalDist_bind_congr_of_support _ _ _ fun w hw => ?_
      rw [idealW_run_get]
      simp only [key w hw, hg.1, hg.2, and_self, ↓reduceIte, bind_map_left]
    · have hL : (deferW pt n (.inr (.inr (.inl a)))).run (((c, d), rev), pend) =
          pure (junkS, (((c, d), rev), pend)) := by
        rw [deferW_run_get]
        simp only [hg]
        rfl
      rw [hL]
      simp only [fillW, bind_map_left, pure_bind]
      refine evalDist_bind_congr_of_support _ _ _ fun w hw => ?_
      rw [idealW_run_get]
      simp only [key w hw, hg]
      rfl
  · by_cases hg : okPub n (madeD d pend) q.1 = true
    · have hL : (deferW pt n (.inr (.inr (.inr q)))).run (((c, d), rev), pend) =
          (fun z => (z.1, (((z.2, d), Function.update rev q.1 true), pend))) <$>
            peekS (pt q.1.1 q.1.2 q.2) c := by
        rw [deferW_run_pub]
        simp only [hg, ↓reduceIte]
      rw [hL]
      simp only [fillW, bind_map_left]
      refine (OracleComp.evalDist_bind_bind_swap _ _ _).trans ?_
      refine evalDist_bind_congr_of_support _ _ _ fun w hw => ?_
      rw [idealW_run_pub, pubW]
      simp only [okPub_congr (key w hw), hg, ↓reduceIte, bind_map_left]
    · have hL : (deferW pt n (.inr (.inr (.inr q)))).run (((c, d), rev), pend) =
          pure (junkS, (((c, d), rev), pend)) := by
        rw [deferW_run_pub]
        simp only [hg]
        rfl
      rw [hL]
      simp only [fillW, bind_map_left, pure_bind]
      refine evalDist_bind_congr_of_support _ _ _ fun w hw => ?_
      rw [idealW_run_pub, pubW]
      simp only [okPub_congr (key w hw), hg]
      rfl

theorem fillW_nil (st : WState I) : fillW ((st, []) : DWState I) = pure st := by
  simp only [fillW, fillRunW_nil, map_pure]

/-- **The ideal run is the deferred run followed by the sampling of the listed cells.** -/
theorem prEvent_idealW_eq_deferW {α : Type} (oa : OracleComp (owSpec I) α) (st : WState I)
    (Q : α × WState I → Prop) :
    Pr{let z ← (simulateQ (idealW pt n) oa).run st}[Q z] =
      Pr{let y ← (simulateQ (deferW pt n) oa).run (st, []) >>= fun z =>
        (fun s' => (z.1, s')) <$> fillW z.2}[Q y] := by
  classical
  have h := (intertwines_fillW (pt := pt) (n := n)).evalDist_simulateQ_run oa ((st, []) : DWState I)
    (γ := Bool) fun a s' => (pure (decide (Q (a, s'))) : ProbComp Bool)
  rw [fillW_nil, pure_bind] at h
  rw [prEvent_eq_evalDist_decide, prEvent_eq_evalDist_decide]
  simp only [bind_assoc, bind_map_left]
  exact congrFun (congrArg DFunLike.coe h.symm) {true}

/-- The log of the ideal run is the log of the deferred run. -/
theorem evalDistEq_log_idealW_deferW {α : Type} (oa : OracleComp (owSpec I) α)
    (st : WState I) :
    ((fun z => z.2.1.1.log) <$> (simulateQ (idealW pt n) oa).run st) =ᵈ
      ((fun z => z.2.1.1.1.log) <$> (simulateQ (deferW pt n) oa).run (st, [])) := by
  let : MeasurableSpace (List (Bool × Security.Compression.Query)) := ⊤
  have h := (intertwines_fillW (pt := pt) (n := n)).evalDist_simulateQ_run oa ((st, []) : DWState I)
    (γ := List (Bool × Security.Compression.Query)) fun _ s' => (pure s'.1.1.log : ProbComp _)
  rw [fillW_nil, pure_bind] at h
  refine EvalDistEq.of_evalDist_eq ?_
  rw [map_eq_bind_pure_comp, map_eq_bind_pure_comp]
  simp only [Function.comp_def] at h ⊢
  refine h.symm.trans ?_
  exact (EvalDistEq.bind_right _ fun z : α × DWState I => by
    simp only [fillW, bind_map_left]
    exact OracleComp.EvalDistEq.bind_const _ _).evalDist_eq

/-- The expectation of a functional of the log is the same in the ideal run and in the deferred
run. -/
theorem tsum_idealW_eq_deferW {α : Type} (oa : OracleComp (owSpec I) α) (st : WState I)
    (c : List (Bool × Security.Compression.Query) → ℝ≥0∞) :
    ∑' z, Pr{let u ← (simulateQ (idealW pt n) oa).run st}[u = z] * c z.2.1.1.log =
      ∑' z, Pr{let u ← (simulateQ (deferW pt n) oa).run (st, [])}[u = z] * c z.2.1.1.1.log :=
  tsum_prEvent_mul_congr_of_evalDistEq (f := fun z : α × WState I => z.2.1.1.log)
    (g := fun z : α × DWState I => z.2.1.1.1.log) (evalDistEq_log_idealW_deferW oa st) c

/-! ## The bad event in the deferred run -/

variable (pt n) in
/-- The invariant of the deferred handler: a cached point is logged or is a public evaluation
at a public step; the next cell of a public step is not made; and a sampled cell is at a public
step. -/
def DInvW (st : DWState I) : Prop :=
  (∀ x, st.1.1.1.cache x ≠ none → (∃ o, (o, x) ∈ st.1.1.1.log) ∨
    ∃ (a : I × ℕ) (u : Vector UInt32 8), a.2 < n ∧ x = .blake2s (pt a.1 a.2 u) ∧
      st.1.2 a = true) ∧
  (∀ a, st.1.2 a = true → madeD st.1.1.2 st.2 (nx a) = false) ∧
  (∀ a, st.1.1.2 a ≠ none → st.1.2 a = true)

theorem dInvW_init {s : OCache} (hs : s.Covered) : DInvW pt n ((initW s, []) : DWState I) :=
  ⟨fun x hx => .inl (hs x (Option.isSome_iff_ne_none.mpr hx)), fun _ h => Bool.noConfusion h,
    fun _ h => absurd rfl h⟩

theorem madeD_cons (d : (cellSpec I).QueryCache) (pend : List (I × ℕ)) (a c : I × ℕ)
    (h : c ≠ a) : madeD d (a :: pend) c = madeD d pend c := by
  simp [madeD, h]

theorem preservesInv_dInvW : QueryImpl.PreservesInv (deferW pt n) (DInvW pt n) := by
  rintro t st ⟨h1, h2, h3⟩ z hz
  rcases t with t | a | a | q
  · rw [deferW_run_inl, support_map] at hz
    obtain ⟨y, hy, rfl⟩ := hz
    refine ⟨fun x hx => ?_, h2, h3⟩
    change y.2.cache x ≠ none at hx
    change (∃ o, (o, x) ∈ y.2.log) ∨ _
    rcases step_cases t st.1.1.1 hy with h | ⟨o, x', u, -, -, h⟩ <;> rw [h] at hx ⊢
    · exact h1 x hx
    · by_cases e : x = x'
      · subst e
        exact .inl ⟨o, by simp [OwnedCache.record]⟩
      · rcases h1 x (ne_none_of_cacheQueryC hx e) with ⟨o', ho'⟩ | hr
        · exact .inl ⟨o', List.mem_cons_of_mem _ ho'⟩
        · exact .inr hr
  · rw [deferW_run_mk] at hz
    by_cases hok : okMk n (madeD st.1.1.2 st.2) st.1.2 a = true
    · simp only [hok, ↓reduceIte, support_pure, Set.mem_singleton_iff] at hz
      subst hz
      refine ⟨h1, fun b hb => ?_, h3⟩
      have hne : nx b ≠ a := fun e => by
        subst e
        rw [(okMk_succ hok).2.1] at hb
        cases hb
      exact (madeD_cons _ _ _ _ hne).trans (h2 b hb)
    · simp only [hok, Bool.false_eq_true, ↓reduceIte, support_pure,
        Set.mem_singleton_iff] at hz
      subst hz
      exact ⟨h1, h2, h3⟩
  · rw [deferW_run_get] at hz
    by_cases hg : madeD st.1.1.2 st.2 a = true ∧ madeD st.1.1.2 st.2 (nx a) = false
    · simp only [hg.1, hg.2, and_self, ↓reduceIte, support_map] at hz
      obtain ⟨y, hy, rfl⟩ := hz
      have hup : ∀ b, st.1.2 b = true → Function.update st.1.2 a true b = true := fun b hb => by
        by_cases e : b = a
        · subst e
          simp
        · rw [Function.update_of_ne e]
          exact hb
      have hy2 : ∀ c, c ≠ a → y.2 c = st.1.1.2 c := fun c hc => by
        rcases cellOracle_support hy with ⟨e, -⟩ | ⟨-, e⟩
        · rw [congrArg Prod.snd e]
        · rw [congrArg Prod.snd e]
          exact QueryCache.cacheQuery_of_ne _ _ hc
      have hmd : ∀ c, c ≠ a → madeD y.2 st.2 c = madeD st.1.1.2 st.2 c := fun c hc => by
        unfold madeD
        rw [hy2 c hc]
      refine ⟨fun x hx => ?_, fun b hb => ?_, fun c hc => ?_⟩
      · rcases h1 x hx with h | ⟨a', u, hlt, e, hr⟩
        · exact .inl h
        · exact .inr ⟨a', u, hlt, e, hup a' hr⟩
      · change Function.update st.1.2 a true b = true at hb
        change madeD y.2 st.2 (nx b) = false
        by_cases e : b = a
        · subst e
          exact (hmd _ (nx_ne b)).trans hg.2
        · rw [Function.update_of_ne e] at hb
          have hne : nx b ≠ a := fun e' => by
            have h := h2 b hb
            rw [e', hg.1] at h
            cases h
          exact (hmd _ hne).trans (h2 b hb)
      · change y.2 c ≠ none at hc
        change Function.update st.1.2 a true c = true
        by_cases e : c = a
        · subst e
          simp
        · rw [hy2 c e] at hc
          exact hup c (h3 c hc)
    · simp only [hg, ↓reduceIte, support_pure, Set.mem_singleton_iff] at hz
      subst hz
      exact ⟨h1, h2, h3⟩
  · rw [deferW_run_pub] at hz
    by_cases hg : okPub n (madeD st.1.1.2 st.2) q.1 = true
    · simp only [hg, ↓reduceIte, support_map] at hz
      obtain ⟨y, hy, rfl⟩ := hz
      have hup : ∀ b, st.1.2 b = true → Function.update st.1.2 q.1 true b = true :=
        fun b hb => by
          by_cases e : b = q.1
          · subst e
            simp
          · rw [Function.update_of_ne e]
            exact hb
      refine ⟨fun x hx => ?_, fun b hb => ?_, fun c hc => hup c (h3 c hc)⟩
      · change y.2.cache x ≠ none at hx
        change (∃ o, (o, x) ∈ y.2.log) ∨ _
        have hold : st.1.1.1.cache x ≠ none → (∃ o, (o, x) ∈ st.1.1.1.log) ∨
            ∃ (a : I × ℕ) (u : Vector UInt32 8), a.2 < n ∧ x = .blake2s (pt a.1 a.2 u) ∧
              Function.update st.1.2 q.1 true a = true := fun hx' => by
          rcases h1 x hx' with h | ⟨a', u, hlt, e, hr⟩
          · exact .inl h
          · exact .inr ⟨a', u, hlt, e, hup a' hr⟩
        rcases peekS_cases hy with h | ⟨-, u, h⟩ <;> rw [h] at hx ⊢
        · exact hold hx
        · by_cases e : x = .blake2s (pt q.1.1 q.1.2 q.2)
          · exact .inr ⟨q.1, q.2, (okPub_eq_true.mp hg).2, e, by simp⟩
          · exact hold (ne_none_of_cacheQueryC hx e)
      · change Function.update st.1.2 q.1 true b = true at hb
        by_cases e : b = q.1
        · subst e
          exact (okPub_eq_true.mp hg).1
        · rw [Function.update_of_ne e] at hb
          exact h2 b hb
    · simp only [hg, Bool.false_eq_true, ↓reduceIte, support_pure,
        Set.mem_singleton_iff] at hz
      subst hz
      exact ⟨h1, h2, h3⟩

/-- The sampling of a list gives a cell that is not in the table a value with a property with
the probability of a uniform value. -/
theorem prEvent_fillRunW_le {ε : ℝ≥0∞} (Q : Vector UInt32 8 → Prop)
    (hQ : Pr{let u ← ($ᵗ Vector UInt32 8 : ProbComp _)}[Q u] ≤ ε) (l : List (I × ℕ))
    (d : (cellSpec I).QueryCache) {a : I × ℕ} (hd : d a = none) :
    Pr{let w ← fillRunW l d}[∃ r, w.2 a = some r ∧ Q r] ≤ ε := by
  induction l generalizing d with
  | nil =>
    rw [fillRunW_nil]
    refine le_of_eq_of_le (prEvent_eq_zero_of_forall_mem_support _ _ fun w hw hw' => ?_) zero_le
    rw [support_pure, Set.mem_singleton_iff] at hw
    subst hw
    obtain ⟨r, hr, -⟩ := hw'
    rw [hd] at hr
    cases hr
  | cons t l ih =>
    rw [fillRunW_cons]
    cases ht : d t with
    | some v =>
      rw [OracleSpec.randomOracle, QueryImpl.withCaching_run_some _ ht, pure_bind]
      exact ih d hd
    | none =>
      rw [OracleSpec.randomOracle, QueryImpl.withCaching_run_none _ ht, bind_map_left]
      by_cases e : t = a
      · subst e
        refine (prEvent_bind_le_prefix _ _ _ (fun u => Q u) fun u _ w hw hw' => ?_).trans hQ
        obtain ⟨r, hr, hq⟩ := hw'
        have hu := (fillRunW_support hw).1 t u (QueryCache.cacheQuery_self _ _ _)
        rw [hu] at hr
        rw [Option.some.inj hr]
        exact hq
      · exact prEvent_bind_le_of_forall_le _ _ _ fun u =>
          ih _ ((QueryCache.cacheQuery_of_ne _ _ (Ne.symm e)).trans hd)

variable {ε : ℝ≥0∞}

/-- **The cells after the run.** In a state of the deferred run, after the sampling of the
listed cells the table holds the point of a hidden step with probability at most `ε` times the
number of logged points of the shape. -/
theorem prEvent_fillW_le (hinj : PtInj pt n)
    (hε : ∀ (a : I × ℕ) (x : Security.Compression.Query),
      Pr{let u ← ($ᵗ Vector UInt32 8 : ProbComp _)}[x = .blake2s (pt a.1 a.2 u)] ≤ ε)
    (shape : Security.Compression.Query → Bool)
    (hshape : ∀ (a : I × ℕ) (u : Vector UInt32 8), shape (.blake2s (pt a.1 a.2 u)) = true)
    {st : DWState I} (hst : DInvW pt n st) :
    Pr{let s' ← fillW st}[BadW pt n s'] ≤
      ε * (st.1.1.1.log.countP fun e => shape e.2 : ℕ) := by
  obtain ⟨h1, h2, h3⟩ := hst
  rw [fillW, prEvent_map]
  have h := prEvent_exists_mem_list_le (fillRunW st.2 st.1.1.2)
    (st.1.1.1.log.filter fun e => shape e.2)
    (fun e w => ∃ (a : I × ℕ) (r : Vector UInt32 8), a.2 < n ∧ st.1.1.2 a = none ∧
      w.2 a = some r ∧ e.2 = .blake2s (pt a.1 a.2 r)) (ε := ε) fun e _ => by
      by_cases hex : ∃ (a₀ : I × ℕ) (r₀ : Vector UInt32 8), a₀.2 < n ∧ st.1.1.2 a₀ = none ∧
          e.2 = .blake2s (pt a₀.1 a₀.2 r₀)
      · obtain ⟨a₀, r₀, hlt0, hd0, he0⟩ := hex
        refine (prEvent_mono _ _ (fun w : Unit × (cellSpec I).QueryCache =>
          ∃ r, w.2 a₀ = some r ∧ e.2 = .blake2s (pt a₀.1 a₀.2 r)) fun w hw => ?_).trans
          (prEvent_fillRunW_le _ (hε a₀ e.2) st.2 st.1.1.2 hd0)
        obtain ⟨a, r, hlt, -, hw1, hw2⟩ := hw
        have : a = a₀ := hinj _ _ _ _ hlt hlt0
          (Security.Compression.Query.blake2s.inj (hw2.symm.trans he0))
        subst this
        exact ⟨r, hw1, hw2⟩
      · refine le_of_eq_of_le (prEvent_eq_zero_of_forall_mem_support _ _ fun w _ hw => ?_)
          zero_le
        obtain ⟨a, r, hlt, hd, -, he⟩ := hw
        exact hex ⟨a, r, hlt, hd, he⟩
  rw [← List.countP_eq_length_filter, mul_comm] at h
  refine (prEvent_mono_of_support _ _ _ fun w hw hbad => ?_).trans h
  obtain ⟨a, r, hlt, ha, hn, hc⟩ := hbad
  have hmd : madeD st.1.1.2 st.2 (nx a) = true := by
    rw [← madeC_fill hw]
    exact madeC_eq_true.mpr hn
  have hrev : st.1.2 a ≠ true := fun hr => by
    rw [h2 a hr] at hmd
    cases hmd
  have hda : st.1.1.2 a = none := by
    by_contra hne
    exact hrev (h3 a hne)
  rcases h1 _ hc with ⟨o, ho⟩ | ⟨a', u', hlt', he, hr'⟩
  · exact ⟨(o, _), List.mem_filter.mpr ⟨ho, hshape a r⟩, a, r, hlt, hda, ha, rfl⟩
  · have := hinj _ _ _ _ hlt hlt' (Security.Compression.Query.blake2s.inj he)
    subst this
    exact absurd hr' hrev

/-- **The bad event of the ideal run**: at most `ε` times the expected number of logged points
of the shape. -/
theorem prEvent_badW_ideal_le (hinj : PtInj pt n)
    (hε : ∀ (a : I × ℕ) (x : Security.Compression.Query),
      Pr{let u ← ($ᵗ Vector UInt32 8 : ProbComp _)}[x = .blake2s (pt a.1 a.2 u)] ≤ ε)
    (shape : Security.Compression.Query → Bool)
    (hshape : ∀ (a : I × ℕ) (u : Vector UInt32 8), shape (.blake2s (pt a.1 a.2 u)) = true)
    {α : Type} (oa : OracleComp (owSpec I) α) (s : OCache) (hs : s.Covered) :
    Pr{let z ← (simulateQ (idealW pt n) oa).run (initW s)}[BadW pt n z.2] ≤
      ε * ∑' z, Pr{let u ← (simulateQ (idealW pt n) oa).run (initW s)}[u = z] *
        (z.2.1.1.log.countP fun e => shape e.2 : ℕ) := by
  rw [prEvent_idealW_eq_deferW oa (initW s) fun z => BadW pt n z.2,
    tsum_idealW_eq_deferW oa (initW s) fun l => ((l.countP fun e => shape e.2 : ℕ) : ℝ≥0∞)]
  set X := (simulateQ (deferW pt n) oa).run ((initW s, []) : DWState I) with hX
  have hXinv : ∀ z ∈ support X, DInvW pt n z.2 := fun z hz =>
    OracleComp.simulateQ_run_preservesInv (deferW pt n) (DInvW pt n) preservesInv_dInvW oa _
      (dInvW_init hs) z hz
  rw [prEvent_bind_eq_tsum, ← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun z => ?_
  rw [mul_left_comm]
  by_cases hz : z ∈ support X
  · refine mul_le_mul_right ?_ _
    rw [prEvent_map]
    exact prEvent_fillW_le hinj hε shape hshape (hXinv z hz)
  · simp [prEvent_eq_zero_of_not_mem_support _ hz]

/-! ## The hop -/

/-- **Real against ideal, for an event that is bad in the ideal run.** An event of the output,
the log, the cells and the marks that implies `BadW` on every ideal run is, in the real run, at
most `ε` times the expected number of logged points of the shape of the steps in the ideal
run. No event of the ideal run other than `BadW` is counted. -/
theorem prEvent_realW_le_badM (hinj : PtInj pt n)
    (hε : ∀ (a : I × ℕ) (x : Security.Compression.Query),
      Pr{let u ← ($ᵗ Vector UInt32 8 : ProbComp _)}[x = .blake2s (pt a.1 a.2 u)] ≤ ε)
    (shape : Security.Compression.Query → Bool)
    (hshape : ∀ (a : I × ℕ) (u : Vector UInt32 8), shape (.blake2s (pt a.1 a.2 u)) = true)
    {α : Type} (oa : OracleComp (owSpec I) α) (s : OCache) (hs : s.Covered)
    (P : α × List (Bool × Security.Compression.Query) × (cellSpec I).QueryCache ×
      (I × ℕ → Bool) → Prop)
    (hP : ∀ z ∈ support ((simulateQ (idealW pt n) oa).run (initW s)),
      P (z.1, z.2.1.1.log, z.2.1.2, z.2.2) → BadW pt n z.2) :
    Pr{let z ← (simulateQ (realW pt n) oa).run (initW s)}[
        P (z.1, z.2.1.1.log, z.2.1.2, z.2.2)] ≤
      ε * ∑' z, Pr{let u ← (simulateQ (idealW pt n) oa).run (initW s)}[u = z] *
        (z.2.1.1.log.countP fun e => shape e.2 : ℕ) := by
  refine (prEvent_realW_le_or hinj oa s fun z => P (z.1, z.2.1.1.log, z.2.1.2, z.2.2)).trans ?_
  refine (prEvent_mono_of_support _ _ _ fun z hz hq => ?_).trans
    (prEvent_badW_ideal_le hinj hε shape hshape oa s hs)
  rcases hq with hq | hb
  · exact hP z hz hq
  · exact hb

/-- **Ideal against real**, the reverse direction: an event of the output and the log of the
ideal run is at most the event of the real run, plus `ε` times the expected number of logged
points of the shape of the steps in the ideal run. -/
theorem prEvent_idealW_le_realW_add (hinj : PtInj pt n)
    (hε : ∀ (a : I × ℕ) (x : Security.Compression.Query),
      Pr{let u ← ($ᵗ Vector UInt32 8 : ProbComp _)}[x = .blake2s (pt a.1 a.2 u)] ≤ ε)
    (shape : Security.Compression.Query → Bool)
    (hshape : ∀ (a : I × ℕ) (u : Vector UInt32 8), shape (.blake2s (pt a.1 a.2 u)) = true)
    {α : Type} (oa : OracleComp (owSpec I) α) (s : OCache) (hs : s.Covered)
    (P : α × List (Bool × Security.Compression.Query) → Prop) :
    Pr{let z ← (simulateQ (idealW pt n) oa).run (initW s)}[P (z.1, z.2.1.1.log)] ≤
      Pr{let z ← (simulateQ (realW pt n) oa).run (initW s)}[P (z.1, z.2.1.1.log)] +
      ε * ∑' z, Pr{let u ← (simulateQ (idealW pt n) oa).run (initW s)}[u = z] *
        (z.2.1.1.log.countP fun e => shape e.2 : ℕ) := by
  refine (prEvent_mono _ _ (fun z : α × WState I =>
    (P (z.1, z.2.1.1.log) ∧ ¬ BadW pt n z.2) ∨ BadW pt n z.2) fun z hz => ?_).trans
    ((prEvent_or_le _ _ _).trans (add_le_add
      (prEvent_idealW_and_le hinj oa s fun z => P (z.1, z.2.1.1.log))
      (prEvent_badW_ideal_le hinj hε shape hshape oa s hs)))
  by_cases hb : BadW pt n z.2
  · exact .inr hb
  · exact .inl ⟨hz, hb⟩

end Walk

end BonsaiProof.Compression
