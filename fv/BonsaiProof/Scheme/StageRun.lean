import BonsaiProof.Scheme.Quiet

/-!
# Natural computations over observing and memoizing hash families

Two statements about a natural computation `g` (`Natural`) run over a hash family in the monad
`StateT σ Id`. There is no oracle and no probability.

- `observing H step` answers every point with `H` and updates its state with `step` on the
  evaluation. `Natural.run_observing`: the run of `g` over it returns the value of `g` over `H`
  and the fold of `step` over the trace of the logged run of `g` (`trace`).
- `Natural.run_eq_of_agree`: two hash families that answer every point alike from the states
  that satisfy an invariant `C`, and keep `C`, give the same run of `g` from those states. A
  family that caches its answers agrees with `observing` while the cache holds the true values.

The proofs transport `g` along monad morphisms: out of the writer monad `Observe.Wr`, whose
values carry the list of evaluations, and out of the monad `Observe.Agree` of pairs of
computations that agree under `C`.
-/

namespace BonsaiProof.Scheme

open BonsaiSpec.Scheme

namespace Observe

/-! ## The writer monad of evaluations -/

/-- A value with the list of evaluations that computed it. -/
structure Wr (α : Type) where
  /-- The value. -/
  val : α
  /-- The evaluations, in order. -/
  log : List Query

instance : Monad Wr where
  pure a := ⟨a, []⟩
  bind x f := ⟨(f x.val).val, x.log ++ (f x.val).log⟩

instance : LawfulMonad Wr := LawfulMonad.mk' _
  (id_map := fun x => by
    show (⟨x.val, x.log ++ []⟩ : Wr _) = x
    rw [List.append_nil])
  (pure_bind := fun a f => by
    show (⟨(f a).val, [] ++ (f a).log⟩ : Wr _) = f a
    rw [List.nil_append])
  (bind_assoc := fun x f g => by
    show (⟨_, (x.log ++ (f x.val).log) ++ _⟩ : Wr _) = ⟨_, x.log ++ ((f x.val).log ++ _)⟩
    rw [List.append_assoc]
    rfl)

/-- The value. -/
def toVal : Wr →ᵐ Id where
  toFun _ x := pure x.val
  toFun_pure' _ := rfl
  toFun_bind' _ _ := rfl

/-- The value, with the evaluations appended to a log. -/
def toLog : Wr →ᵐ StateT (Array Query) Id where
  toFun _ x := fun log => pure (x.val, log ++ x.log.toArray)
  toFun_pure' _ := by
    funext log
    show pure (_, log ++ #[]) = pure (_, log)
    rw [Array.append_empty]
    rfl
  toFun_bind' x f := by
    funext log
    show pure (_, log ++ (x.log ++ (f x.val).log).toArray) =
      pure (_, log ++ x.log.toArray ++ (f x.val).log.toArray)
    rw [← List.append_toArray, Array.append_assoc]
    rfl

/-- The value, with `step` folded over the evaluations from the state. -/
def toObs {σ : Type} (step : σ → Query → σ) : Wr →ᵐ StateT σ Id where
  toFun _ x := fun s => pure (x.val, x.log.foldl step s)
  toFun_pure' _ := rfl
  toFun_bind' x f := by
    funext s
    show pure (_, (x.log ++ (f x.val).log).foldl step s) =
      pure (_, (f x.val).log.foldl step (x.log.foldl step s))
    rw [List.foldl_append]
    rfl

/-- The hash family `H` in the writer monad: each evaluation is its own log. -/
def writing (H : Hashes Id) : Hashes Wr where
  query point := ⟨(H.query point).run, [⟨point, (H.query point).run⟩]⟩

theorem writing_toVal (H : Hashes Id) : (writing H).map toVal = H := rfl

theorem writing_toLog (H : Hashes Id) : (writing H).map toLog = H.logging := rfl

end Observe

/-- The hash family `H` in a state monad that updates its state with `step` on each
evaluation. -/
def observing {σ : Type} (H : Hashes Id) (step : σ → Query → σ) : Hashes (StateT σ Id) :=
  (Observe.writing H).map (Observe.toObs step)

/-- An evaluation of the observing family returns the value of `H` and applies `step`. -/
theorem observing_query_run {σ : Type} (H : Hashes Id) (step : σ → Query → σ) (point : Point)
    (s : σ) :
    ((observing H step).query point).run s =
      pure ((H.query point).run, step s ⟨point, (H.query point).run⟩) := rfl

section Natural

variable {α : Type} {g : (m : Type → Type) → [Monad m] → Hashes m → m α}

/-- **The run of a natural computation over an observing family.** It returns the value of `g`
over `H`, and its final state is `step` folded over the evaluations of the logged run. -/
theorem Natural.run_observing (hg : Natural g) {σ : Type} (H : Hashes Id)
    (step : σ → Query → σ) (s : σ) :
    (g (StateT σ Id) (observing H step)).run s =
      pure ((g Id H).run, (trace (g (StateT (Array Query) Id) H.logging)).toList.foldl step s) := by
  have e1 : g Id H = Observe.toVal (g Observe.Wr (Observe.writing H)) := by
    rw [hg.map_eq, Observe.writing_toVal]
  have e2 : g (StateT (Array Query) Id) H.logging =
      Observe.toLog (g Observe.Wr (Observe.writing H)) := by
    rw [hg.map_eq, Observe.writing_toLog]
  have e3 : g (StateT σ Id) (observing H step) =
      Observe.toObs step (g Observe.Wr (Observe.writing H)) := by
    rw [hg.map_eq]
    rfl
  rw [e1, e2, e3]
  show pure (_, _) = pure (_, (#[] ++ _).toList.foldl step s)
  rw [Array.empty_append, List.toList_toArray]
  rfl

end Natural

/-! ## Families that agree under an invariant -/

namespace Observe

variable {σ : Type} (C : σ → Prop)

/-- Pairs of computations over the state `σ` that, from every state with `C`, return the same
value and the same state, which has `C`. -/
def Agree (α : Type) : Type :=
  { p : StateT σ Id α × StateT σ Id α //
    ∀ s, C s → p.1.run s = p.2.run s ∧ C (p.1.run s).run.2 }

instance : Monad (Agree C) where
  pure a := ⟨(pure a, pure a), fun _ hs => ⟨rfl, hs⟩⟩
  bind x f := ⟨(x.1.1 >>= fun a => (f a).1.1, x.1.2 >>= fun a => (f a).1.2), by
    intro s hs
    obtain ⟨h1, h2⟩ := x.2 s hs
    have e1 : (x.1.1 >>= fun a => (f a).1.1).run s =
        (f (x.1.1.run s).run.1).1.1.run (x.1.1.run s).run.2 := rfl
    have e2 : (x.1.2 >>= fun a => (f a).1.2).run s =
        (f (x.1.2.run s).run.1).1.2.run (x.1.2.run s).run.2 := rfl
    rw [e1, e2, ← h1]
    exact (f _).2 _ h2⟩

instance : LawfulMonad (Agree C) := LawfulMonad.mk' _
  (id_map := fun x => Subtype.ext (Prod.ext (bind_pure x.1.1) (bind_pure x.1.2)))
  (pure_bind := fun a f => Subtype.ext (Prod.ext (pure_bind a fun a => (f a).1.1)
    (pure_bind a fun a => (f a).1.2)))
  (bind_assoc := fun x f g => Subtype.ext (Prod.ext
    (bind_assoc x.1.1 (fun a => (f a).1.1) fun b => (g b).1.1)
    (bind_assoc x.1.2 (fun a => (f a).1.2) fun b => (g b).1.2)))

/-- The first computation. -/
def first : Agree C →ᵐ StateT σ Id where
  toFun _ x := x.1.1
  toFun_pure' _ := rfl
  toFun_bind' _ _ := rfl

/-- The second computation. -/
def second : Agree C →ᵐ StateT σ Id where
  toFun _ x := x.1.2
  toFun_pure' _ := rfl
  toFun_bind' _ _ := rfl

/-- Two hash families that agree under `C`, as one family of pairs. -/
def agreeing (H₁ H₂ : Hashes (StateT σ Id))
    (h : ∀ point s, C s → (H₁.query point).run s = (H₂.query point).run s ∧
      C ((H₁.query point).run s).run.2) : Hashes (Agree C) where
  query point := ⟨(H₁.query point, H₂.query point), fun s hs => h point s hs⟩

end Observe

/-- **Families that agree under an invariant.** If two hash families over the state `σ` answer
every point with the same value and state from the states with `C`, and keep `C`, then a natural
computation runs alike over both from every state with `C`. -/
theorem Natural.run_eq_of_agree {α : Type} {g : (m : Type → Type) → [Monad m] → Hashes m → m α}
    (hg : Natural g) {σ : Type} (C : σ → Prop) (H₁ H₂ : Hashes (StateT σ Id))
    (h : ∀ point s, C s → (H₁.query point).run s = (H₂.query point).run s ∧
      C ((H₁.query point).run s).run.2) (s : σ) (hs : C s) :
    (g (StateT σ Id) H₁).run s = (g (StateT σ Id) H₂).run s := by
  have e1 : g (StateT σ Id) H₁ = Observe.first C (g _ (Observe.agreeing C H₁ H₂ h)) := by
    rw [hg.map_eq]
    rfl
  have e2 : g (StateT σ Id) H₂ = Observe.second C (g _ (Observe.agreeing C H₁ H₂ h)) := by
    rw [hg.map_eq]
    rfl
  rw [e1, e2]
  exact ((g _ (Observe.agreeing C H₁ H₂ h)).2 s hs).1

end BonsaiProof.Scheme
