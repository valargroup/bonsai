import BonsaiProof.Scheme.SpecLemmas
import BonsaiSpec.Scheme.Trace

/-!
# Logged runs

The two predicates on a computation with a log, with their rules: `Runs` for the logging hashes
`H.logging`, and `Logs` for a log with entries of any type. Every statement about the evaluations
that a function of the specification makes is proven with one of them. There is no oracle and no
probability.

- `trace x` is the list of evaluations that `x` makes from the empty log, and `Evaluated tr c`
  says that the point of the call `c` is among the evaluations `tr`.
- `Runs x a P` is a lower bound on the evaluations: from every log, `x` returns `a` and appends the
  same evaluations, among them the point of every call of `P`. The rules are `Runs.pure`,
  `Runs.bind`, `Runs.bind_pure`, `Runs.map`, `Runs.mono`, `Runs.val` and `Runs.ofFnM`;
  `Runs.bind_run` and `Runs.bind_option_run` compose beside the same computation over the plain
  hashes; `Runs.evaluated` and `Runs.run_fst` give the trace and the value. `runs_query`, `runs_F`,
  `runs_G`, `runs_H`, `runs_T`, `runs_I`, `runs_D` and `runs_sibling` are the statements for the
  calls, and `runs_chain` the statement for a chain. A lemma `runs_f` states `Runs` for the function
  `f` of the specification, with the value of `f` over the plain hashes.
  `BonsaiProof/Scheme/HonestTrace.lean` uses it for the honest structure.
- `Logs P x Q` is an upper bound: from a log whose entries all satisfy `P`, `x` returns a value that
  satisfies `Q` and a log whose entries all satisfy `P`. The entries of the log are of any type. The
  rules are `Logs.pure`, `Logs.bind`, `Logs.map`, `Logs.mono`, `Logs.ofFnM` and `Logs.forM`. For the
  logging hashes, `Logs.trace` gives the trace and `logs_query` is the statement for one evaluation,
  and a lemma `logs_f` states `Logs` for the function `f`. `BonsaiProof/Scheme/Classify.lean` uses
  it with `P := Classified H k`.
-/

namespace BonsaiProof.Scheme

open BonsaiSpec.Scheme

/-! ## Traces -/

/-- The evaluations that a computation over the logging hashes makes, from the empty log. -/
def trace {α : Type} (x : StateT (Array Query) Id α) : Array Query := (x.run #[]).run.2

/-- Membership in a trace, unfolded. A proof passes through this lemma, and not through the
definitional unfolding of `trace` at a function of the specification: the kernel checks that
unfolding by evaluating the function. -/
theorem mem_trace {α : Type} {x : StateT (Array Query) Id α} {q : Query} :
    q ∈ trace x ↔ q ∈ (x.run #[]).run.2 := Iff.rfl

/-- The point of the call `c` is among the evaluations `tr`. -/
def Evaluated (tr : Array Query) (c : Call) : Prop := ∃ q ∈ tr, q.point = c.point

/-- An evaluation among `ext` is among `ext ++ ext'`. -/
theorem Evaluated.append_left {ext : Array Query} {c : Call} (h : Evaluated ext c)
    (ext' : Array Query) : Evaluated (ext ++ ext') c := by
  obtain ⟨q, hq, hp⟩ := h
  exact ⟨q, Array.mem_append_left _ hq, hp⟩

/-- An evaluation among `ext'` is among `ext ++ ext'`. -/
theorem Evaluated.append_right {ext' : Array Query} {c : Call} (ext : Array Query)
    (h : Evaluated ext' c) : Evaluated (ext ++ ext') c := by
  obtain ⟨q, hq, hp⟩ := h
  exact ⟨q, Array.mem_append_right _ hq, hp⟩

/-! ## A lower bound: the calls that a run evaluates -/

/-- From every log, the computation `x` returns `a` and appends the same evaluations, among them
the point of every call of `P`. -/
def Runs {α : Type} (x : StateT (Array Query) Id α) (a : α) (P : Call → Prop) : Prop :=
  ∃ ext : Array Query, (∀ log, x.run log = pure (a, log ++ ext)) ∧ ∀ c, P c → Evaluated ext c

namespace Runs

variable {α β : Type} {x : StateT (Array Query) Id α} {a : α} {P Q : Call → Prop}

/-- A run evaluates every call of a smaller set. -/
theorem mono (h : Runs x a P) (hQ : ∀ c, Q c → P c) : Runs x a Q := by
  obtain ⟨ext, hrun, hext⟩ := h
  exact ⟨ext, hrun, fun c hc => hext c (hQ c hc)⟩

/-- The returned value, up to equality. -/
theorem val {b : α} (h : Runs x a P) (e : a = b) : Runs x b P := e ▸ h

/-- A computation that returns `a` makes no evaluation. -/
protected theorem pure (a : α) : Runs (pure a) a fun _ => False :=
  ⟨#[], fun log => by simp, fun _ h => h.elim⟩

/-- A computation that returns `a` evaluates every call of an empty set. -/
theorem pure_of_not (a : α) (P : Call → Prop) (hP : ∀ c, ¬ P c) : Runs (pure a) a P :=
  (Runs.pure a).mono hP

/-- A sequence evaluates the calls of its two parts. -/
protected theorem bind {f : α → StateT (Array Query) Id β} {b : β} (hx : Runs x a P)
    (hf : Runs (f a) b Q) : Runs (x >>= f) b fun c => P c ∨ Q c := by
  obtain ⟨ext, hrun, hext⟩ := hx
  obtain ⟨ext', hrun', hext'⟩ := hf
  refine ⟨ext ++ ext', fun log => ?_, ?_⟩
  · rw [StateT.run_bind, hrun, pure_bind, hrun', Array.append_assoc]
  · rintro c (hc | hc)
    · exact (hext c hc).append_left ext'
    · exact (hext' c hc).append_right ext

/-- A function applied to the result makes no evaluation. -/
protected theorem map (f : α → β) (h : Runs x a P) : Runs (f <$> x) (f a) P := by
  obtain ⟨ext, hrun, hext⟩ := h
  exact ⟨ext, fun log => by rw [StateT.run_map, hrun, map_pure], hext⟩

/-- A sequence with a pure continuation evaluates the calls of its first part. -/
protected theorem bind_pure {g : α → β} (hx : Runs x a P) :
    Runs (x >>= fun v => pure (g v)) (g a) P :=
  (Runs.bind (f := fun v => pure (g v)) hx (Runs.pure (g a))).mono fun _ hc => Or.inl hc

/-- The value of a logged run. -/
theorem run_fst (h : Runs x a P) (log : Array Query) : (x.run log).run.1 = a := by
  obtain ⟨ext, hrun, -⟩ := h
  rw [hrun]
  rfl

/-- The calls of a logged run are evaluated in its trace. -/
theorem evaluated (h : Runs x a P) {c : Call} (hc : P c) : Evaluated (trace x) c := by
  obtain ⟨ext, hrun, hext⟩ := h
  have htrace : trace x = ext := by
    rw [trace, hrun]
    exact Array.empty_append
  rw [htrace]
  exact hext c hc

/-- A sequence over the logging hashes beside the same sequence over the plain hashes: the first
part returns the value `a` of the plain first part, and the rest runs from `a` on both sides. -/
theorem bind_run {x₀ : Id α} {f : α → StateT (Array Query) Id β} {f₀ : α → Id β}
    (hx : Runs x a P) (ha : x₀.run = a) (hf : Runs (f a) (f₀ a).run Q) :
    Runs (x >>= f) (x₀ >>= f₀).run fun c => P c ∨ Q c := by
  subst ha
  exact Runs.bind hx hf

/-- A sequence whose rest depends on an optional result, beside the same sequence over the
plain hashes. The rest makes no call of interest after `none`, and the calls `Q a` after
`some a`. -/
theorem bind_option_run {x : StateT (Array Query) Id (Option α)} {x₀ : Id (Option α)}
    {k : Option α → StateT (Array Query) Id β} {k₀ : Option α → Id β} {o : Option α}
    {Q : α → Call → Prop} (hx : Runs x o P) (ho : x₀.run = o)
    (hnone : Runs (k none) (k₀ none).run fun _ => False)
    (hsome : ∀ a, Runs (k (some a)) (k₀ (some a)).run (Q a)) :
    Runs (x >>= k) (x₀ >>= k₀).run fun c => P c ∨ ∃ a, o = some a ∧ Q a c := by
  subst ho
  have hv : (x₀ >>= k₀).run = (k₀ x₀.run).run := rfl
  rw [hv]
  cases ho : x₀.run with
  | none =>
    rw [ho] at hx
    refine Runs.mono (Runs.bind hx hnone) ?_
    rintro c (hc | ⟨a, ha, -⟩)
    · exact Or.inl hc
    · cases ha
  | some a =>
    rw [ho] at hx
    refine Runs.mono (Runs.bind hx (hsome a)) ?_
    rintro c (hc | ⟨a', ha, hc⟩)
    · exact Or.inl hc
    · cases ha
      exact Or.inr hc

/-- `Vector.ofFnM` evaluates the calls of every entry. -/
theorem ofFnM {n : ℕ} {f : Fin n → StateT (Array Query) Id α} {g : Fin n → α}
    {P : Fin n → Call → Prop} (h : ∀ i, Runs (f i) (g i) (P i)) :
    Runs (Vector.ofFnM f) (Vector.ofFn g) fun c => ∃ i, P i c := by
  induction n with
  | zero =>
    rw [Vector.ofFnM_zero]
    exact (Vector.eq_empty (xs := Vector.ofFn g)) ▸ Runs.pure_of_not _ _ fun c ⟨i, _⟩ => i.elim0
  | succ n ih =>
    rw [Vector.ofFnM_succ, Vector.ofFn_succ]
    refine Runs.mono (Runs.bind (ih fun i => h i.castSucc) (h (Fin.last n)).bind_pure) ?_
    rintro c ⟨i, hi⟩
    induction i using Fin.lastCases with
    | last => exact Or.inr hi
    | cast i => exact Or.inl ⟨i, hi⟩

/-- `Vector.ofFnM` beside the same `Vector.ofFnM` over the plain hashes. -/
theorem ofFnM_run {n : ℕ} {fL : Fin n → StateT (Array Query) Id α} {f : Fin n → Id α}
    {P : Fin n → Call → Prop} (h : ∀ i, Runs (fL i) (f i).run (P i)) :
    Runs (Vector.ofFnM fL) (Vector.ofFnM f).run fun c => ∃ i, P i c := by
  rw [Vector.idRun_ofFnM]
  exact Runs.ofFnM h

end Runs

/-! ## The calls under the logging hashes -/

section Calls

variable (H : Hashes Id)

/-- An evaluation of a logging primitive returns the value of the primitive and appends the
evaluation to the log. -/
theorem logging_query_run (point : Point) (log : Array Query) :
    (H.logging.query point).run log =
      pure ((H.query point).run, log.push ⟨point, (H.query point).run⟩) := by
  cases point <;> rfl

/-- An evaluation of a logging primitive is logged. -/
theorem runs_query (point : Point) :
    Runs (H.logging.query point) (H.query point).run fun c => c.point = point := by
  refine ⟨#[⟨point, (H.query point).run⟩], fun log => ?_, fun c hc => ?_⟩
  · rw [logging_query_run, Array.push_eq_append]
  · exact ⟨⟨point, (H.query point).run⟩, by simp, hc.symm⟩

/-- The logging F returns the value of F and logs its call. -/
theorem runs_F (S : Node) (A : Address) (X : Node) :
    Runs (H.logging.F S A X) (H.F S A X).run (· = .F S A X) :=
  (runs_query H _).mono fun _ hc => congrArg Call.point hc

/-- The logging G returns the value of G and logs its call. -/
theorem runs_G (S : Node) (A : Address) (V : Node) (c : UInt32) :
    Runs (H.logging.G S A V c) (H.G S A V c).run (· = .G S A V c) :=
  (runs_query H _).mono fun _ hc => congrArg Call.point hc

/-- The logging H returns the value of H and logs its call. -/
theorem runs_H (S : Node) (A : Address) (L R : Node) :
    Runs (H.logging.H S A L R) (H.H S A L R).run (· = .H S A L R) :=
  (runs_query H _).mono fun _ hc => congrArg Call.point hc

/-- The logging T returns the value of T and logs its call. -/
theorem runs_T (S : Node) (A : Address) (X : Array Node) :
    Runs (H.logging.T S A X) (H.T S A X).run (· = .T S A X) :=
  ((runs_query H _).map first20).mono fun _ hc => congrArg Call.point hc

/-- The logging I returns the value of I and logs its call. -/
theorem runs_I (R : Node) (pk : PublicKey) (M' : Bytes) :
    Runs (H.logging.I R pk M') (H.I R pk M').run (· = .I R pk M') :=
  (runs_query H _).mono fun _ hc => congrArg Call.point hc

/-- The logging D returns the value of D and logs its call. -/
theorem runs_D (R S : Node) (digestI : Vector UInt8 64) :
    Runs (H.logging.D R S digestI) (H.D R S digestI).run (· = .D R S digestI) :=
  (runs_query H _).mono fun _ hc => congrArg Call.point hc

/-- The logging derivation of a sibling returns its value. No call is named. -/
theorem runs_sibling (prf S : Node) (A : Address) :
    Runs (H.logging.sibling prf S A) (H.sibling prf S A).run fun _ => False :=
  ((runs_query H _).map first20).mono fun _ hc => hc.elim

/-- The logging chain returns the value of the chain and logs the F call of each of its steps,
with the chain value at that step as input. -/
theorem runs_chain (S : Node) (p : Position) (i : ℕ) (X : Node) (a b : ℕ) :
    Runs (chain H.logging S p i X a b) (chain H S p i X a b).run fun c =>
      ∃ s, a ≤ s ∧ s < b ∧ c = .F S (p.chainStep i s) (chain H S p i X a s).run := by
  induction b with
  | zero =>
    rw [SpecLemmas.chain_eq_pure H.logging S p i X (Nat.zero_le a),
      SpecLemmas.chain_eq_pure H S p i X (Nat.zero_le a)]
    exact Runs.pure_of_not _ _ fun c ⟨s, _, hs, _⟩ => by omega
  | succ b ih =>
    by_cases hab : a ≤ b
    · rw [SpecLemmas.chain_succ_right H.logging S p i X hab,
        SpecLemmas.chain_succ_right H S p i X hab]
      refine Runs.mono (Runs.bind ih (runs_F H S (p.chainStep i b) _)) ?_
      rintro c ⟨s, has, hsb, rfl⟩
      by_cases hs : s = b
      · subst hs
        exact Or.inr rfl
      · exact Or.inl ⟨s, has, by omega, rfl⟩
    · rw [SpecLemmas.chain_eq_pure H.logging S p i X (by omega : b + 1 ≤ a),
        SpecLemmas.chain_eq_pure H S p i X (by omega : b + 1 ≤ a)]
      exact Runs.pure_of_not _ _ fun c ⟨s, _, _, _⟩ => by omega

end Calls

/-! ## An upper bound: a condition on every evaluation -/

/-- A computation that appends to a log, started from a log whose entries all satisfy `P`,
returns a value that satisfies `Q` and a log whose entries all satisfy `P`. The entries are of
any type `ε`: evaluations (`Query`) for the logging hashes, and reads of cells for a log of the
cells that a computation reads. -/
def Logs {ε α : Type} (P : ε → Prop) (x : StateT (Array ε) Id α) (Q : α → Prop) : Prop :=
  ∀ log : Array ε, (∀ q ∈ log, P q) → Q (x.run log).run.1 ∧ ∀ q ∈ (x.run log).run.2, P q

namespace Logs

variable {ε α β : Type} {P : ε → Prop}

/-- A returned value makes no evaluation. -/
protected theorem pure {a : α} {Q : α → Prop} (h : Q a) : Logs P (pure a) Q :=
  fun _ hlog => ⟨h, hlog⟩

/-- Sequencing: the second computation runs from the log of the first. -/
protected theorem bind {x : StateT (Array ε) Id α} {f : α → StateT (Array ε) Id β}
    {Q : α → Prop} {R : β → Prop} (hx : Logs P x Q) (hf : ∀ a, Q a → Logs P (f a) R) :
    Logs P (x >>= f) R := by
  intro log hlog
  obtain ⟨h1, h2⟩ := hx log hlog
  exact hf _ h1 _ h2

/-- The condition on the value can be weakened. -/
theorem mono {x : StateT (Array ε) Id α} {Q Q' : α → Prop} (hx : Logs P x Q)
    (h : ∀ a, Q a → Q' a) : Logs P x Q' :=
  fun log hlog => ⟨h _ (hx log hlog).1, (hx log hlog).2⟩

/-- Mapping a function over the value makes no evaluation. -/
protected theorem map {x : StateT (Array ε) Id α} {f : α → β} {Q : α → Prop} {R : β → Prop}
    (hx : Logs P x Q) (h : ∀ a, Q a → R (f a)) : Logs P (f <$> x) R :=
  fun log hlog => ⟨h _ (hx log hlog).1, (hx log hlog).2⟩

/-- `Vector.ofFnM` runs the entries in order. -/
theorem ofFnM {n : ℕ} {f : Fin n → StateT (Array ε) Id α} {Q : Fin n → α → Prop}
    (h : ∀ i, Logs P (f i) (Q i)) :
    Logs P (Vector.ofFnM f) (fun v => ∀ i : Fin n, Q i v[i]) := by
  induction n with
  | zero =>
    rw [Vector.ofFnM_zero]
    exact Logs.pure (fun i => i.elim0)
  | succ n ih =>
    rw [Vector.ofFnM_succ]
    refine Logs.bind (ih fun i => h i.castSucc) fun as has => ?_
    refine Logs.bind (h (Fin.last n)) fun a ha => ?_
    refine Logs.pure fun i => ?_
    rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
    · simpa using has j
    · simpa using ha

/-- `List.forM` runs the steps in order. It is stated for an arbitrary step: an induction on the
list at a function of the specification makes the kernel evaluate the function. -/
theorem forM {ι : Type} {f : ι → StateT (Array ε) Id Unit}
    (h : ∀ i, Logs P (f i) fun _ => True) (l : List ι) : Logs P (l.forM f) fun _ => True := by
  induction l with
  | nil => exact Logs.pure trivial
  | cons i rest ih => exact Logs.bind (h i) fun _ _ => ih

/-- The trace of a logged run over the logging hashes, from the empty log. -/
theorem trace {P : Query → Prop} {x : StateT (Array Query) Id α} {Q : α → Prop} (hx : Logs P x Q) :
    ∀ q ∈ BonsaiProof.Scheme.trace x, P q :=
  (hx #[] (by simp)).2

end Logs

/-- One evaluation with the logging primitives returns the value of the primitive and pushes one
entry. -/
theorem logs_query (H : Hashes Id) {P : Query → Prop} (pt : Point)
    (h : P ⟨pt, (H.query pt).run⟩) :
    Logs P (H.logging.query pt) (fun out => out = (H.query pt).run) := by
  intro log hlog
  cases pt <;>
  · refine ⟨rfl, fun q hq => ?_⟩
    rcases Array.mem_push.mp hq with hq | rfl
    exacts [hlog q hq, h]

end BonsaiProof.Scheme
